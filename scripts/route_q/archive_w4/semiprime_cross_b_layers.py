"""Audit right cofactors of the cross-type semiprime graph.

Run with Python 3.10+ and NetworkX alongside semiprime_graph_audit.py and
verify_prime_paths.py. Each deduplicated edge uses its full cross-graph
degrees. 'Requested' rows evaluate the stated inequalities literally,
so they may overlap. 'Partition' rows are disjoint at each scale.
"""

import csv
from collections import Counter, defaultdict
from math import floor, fsum, gcd, isclose, log
from pathlib import Path

from semiprime_graph_audit import label_edges
from verify_prime_paths import SCALES, least_factors


def measure_layers(x, least):
    primes = [p for p in range(2, x + 1) if least[p] == p]
    edges = label_edges(x, primes, least)["cross"]
    degrees = Counter(endpoint for edge in edges for endpoint in edge)
    layers = defaultdict(Counter)
    for p, s in edges:
        b = gcd(p + 2, s + 2)
        assert least[(p + 2) // b] == (p + 2) // b > 1
        assert least[(s + 2) // b] == (s + 2) // b > 1
        layers[b][max(degrees[p], degrees[s])] += 1

    def mass(by_degree):
        return fsum(count / degree for degree, count in by_degree.items())

    total_mass = mass(sum(layers.values(), Counter()))

    def row(kind, label, lower, upper):
        by_degree = sum(
            (counts for b, counts in layers.items()
             if lower <= b and (upper is None or b <= upper)), Counter()
        )
        size = by_degree.total()
        amount = mass(by_degree)
        return dict(
            X=x, kind=kind, bucket=label, minimum_b=lower,
            maximum_b=upper if upper is not None else "", edges=size,
            edge_share=size / len(edges), fraction_matching_mass=amount,
            mass_share=amount / total_mass, prime_coverage=2 * amount / len(primes),
        )

    log_squared = floor(log(x) ** 2)
    sixth_root = max(b for b in range(1, x + 1) if b ** 6 <= x)
    cube_root = max(b for b in range(1, x + 1) if b ** 3 <= x)
    requested = [
        ("b=1", 1, 1), ("1<b<=log^2 X", 2, log_squared),
        ("log^2 X<b<=X^(1/6)", log_squared + 1, sixth_root),
        ("X^(1/6)<b<=X^(1/3)", sixth_root + 1, cube_root),
        ("b>X^(1/3)", cube_root + 1, None),
    ]
    named_cutoffs = {1: "1", sixth_root: "X^(1/6)",
                     cube_root: "X^(1/3)", log_squared: "log^2 X"}
    ordered = sorted(named_cutoffs)
    partition = [("b=1", 1, 1)]
    partition += [
        (f"{named_cutoffs[lower]}<b<={named_cutoffs[upper]}", lower + 1, upper)
        for lower, upper in zip(ordered, ordered[1:])
    ]
    partition.append((f"b>{named_cutoffs[ordered[-1]]}", ordered[-1] + 1, None))
    parts = [row("partition", *bucket) for bucket in partition]
    assert sum(part["edges"] for part in parts) == len(edges)
    assert isclose(fsum(part["fraction_matching_mass"] for part in parts), total_mass)
    return [row("total", "all b", 1, None),
            *[row("requested", *bucket) for bucket in requested], *parts]


def main():
    least = least_factors(max(SCALES) + 2)
    rows = [row for x in SCALES for row in measure_layers(x, least)]
    out = Path(__file__).with_name("semiprime_cross_b_layers.csv")
    with out.open("w", encoding="ascii", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=rows[0])
        writer.writeheader()
        writer.writerows(rows)
    for row in rows:
        print(f"{row['X']:>5} {row['kind']:>9} {row['bucket']:>22}"
              f" {row['edges']:>6} {row['edge_share']:>8.2%}"
              f" {row['mass_share']:>8.2%} {row['prime_coverage']:>8.2%}")


if __name__ == "__main__":
    main()
