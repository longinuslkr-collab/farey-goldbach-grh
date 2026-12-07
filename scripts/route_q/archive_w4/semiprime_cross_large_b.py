"""Audit the large-b cross edges and the equal-v2 subgraph.

Run from this directory with Python 3.10+ and NetworkX. The script reuses
label_edges from semiprime_graph_audit.py. Each bucket has two weights.
Ambient mass uses degrees in the indicated whole graph. Standalone mass
recomputes degrees using only edges inside that bucket.
"""

import csv
from collections import Counter, defaultdict
from itertools import combinations
from math import fsum, gcd, isclose, log
from pathlib import Path
from statistics import median

from semiprime_graph_audit import label_edges
from verify_prime_paths import factors, least_factors


SCALES = (50_000, 100_000)
OUTPUT = Path(__file__).with_suffix(".csv")


def valuation_two(n):
    return (n & -n).bit_length() - 1


def equal_v2_witnesses(x, primes, least):
    """Build the equal-v2 edges directly from the common cofactor h."""
    prime_left = defaultdict(list)
    semiprime_left = defaultdict(list)
    for p in primes:
        if p == 2:
            continue
        odd_factors = [d for d in factors(p + 1, least) if d != 2]
        semiprimes = {u * v for u, v in combinations(odd_factors, 2)}
        for r in set(factors(p + 2, least)):
            if r ** 3 <= x:
                continue
            b = (p + 2) // r
            for u in set(odd_factors):
                if (2 * u) ** 3 > x:
                    prime_left[((p + 1) // u, b)].append(p)
            for v in semiprimes:
                if v ** 3 > x:
                    semiprime_left[((p + 1) // v, b)].append(p)
    witnesses = Counter()
    for cell, left in prime_left.items():
        for p in left:
            for s in semiprime_left.get(cell, ()):
                assert p != s
                witnesses[min(p, s), max(p, s)] += 1
    return witnesses


def degrees_of(edges):
    return Counter(p for edge in edges for p in edge)


def fractional_mass(edges, degrees):
    return fsum(1 / max(degrees[p], degrees[s]) for p, s in edges)


def measure(x, primes, edges):
    log_squared = log(x) ** 2
    rows = []
    valuation = {p: valuation_two(p + 1) for p in primes}
    same_v2 = Counter({(p, s): count for (p, s), count in edges.items()
                       if valuation[p] == valuation[s]})
    assert all(abs(valuation[p] - valuation[s]) in (0, 2) for p, s in edges)
    for graph, graph_edges in (("all_cross", edges), ("equal_v2", same_v2)):
        ambient_degree = degrees_of(graph_edges)
        ambient_total = fractional_mass(graph_edges, ambient_degree)
        cofactors = {edge: gcd(edge[0] + 2, edge[1] + 2) for edge in graph_edges}
        for band in ("all", "b>log^2 X", "b>X^(1/3)"):
            selected = [
                edge for edge, b in cofactors.items()
                if band == "all" or (band == "b>log^2 X" and b > log_squared)
                or (band == "b>X^(1/3)" and b ** 3 > x)
            ]
            degree = degrees_of(selected)
            inherited_mass = fractional_mass(selected, ambient_degree)
            standalone_mass = fractional_mass(selected, degree)
            assert standalone_mass + 1e-10 >= inherited_mass
            assert 2 * standalone_mass <= len(degree) + 1e-10
            # If a label has two eligible right primes, each right cofactor
            # contains the other prime and exceeds the cube-root cutoff.
            if band == "b>X^(1/3)":
                assert all(ambient_degree[p] == d for p, d in degree.items())
            if band == "all":
                assert isclose(inherited_mass, ambient_total)
            rows.append(dict(
                X=x, graph=graph, bucket=band, prime_count=len(primes),
                edges=len(selected), witnesses=sum(graph_edges[e] for e in selected),
                edge_share=len(selected) / len(graph_edges),
                ambient_mass=inherited_mass, ambient_mass_share=inherited_mass / ambient_total,
                ambient_coverage=2 * inherited_mass / len(primes),
                standalone_mass=standalone_mass,
                standalone_coverage=2 * standalone_mass / len(primes),
                vertices=len(degree),
                median_ambient_degree=median(ambient_degree[p] for p in degree),
                median_standalone_degree=median(degree.values()),
            ))
    return rows, same_v2


def main():
    least = least_factors(max(SCALES) + 2)
    rows = []
    for x in SCALES:
        primes = [p for p in range(2, x + 1) if least[p] == p]
        edges = label_edges(x, primes, least)["cross"]
        measured, same_v2 = measure(x, primes, edges)
        assert same_v2 == equal_v2_witnesses(x, primes, least)
        rows.extend(measured)
    with OUTPUT.open("w", encoding="ascii", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=rows[0])
        writer.writeheader()
        writer.writerows(rows)
    for row in rows:
        print(f"{row['X']:>6} {row['graph']:>9} {row['bucket']:>10} {row['edges']:>7}"
              f" {row['edge_share']:>8.3%} {row['ambient_mass_share']:>8.3%}"
              f" {row['ambient_coverage']:>8.3%} {row['standalone_coverage']:>8.3%}")


if __name__ == "__main__":
    main()
