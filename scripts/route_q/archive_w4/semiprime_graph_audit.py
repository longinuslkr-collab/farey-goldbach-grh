"""Measure parity-restricted prime label graphs.

Run with Python 3.10+ and NetworkX, alongside verify_prime_paths.py.
The default scales are 5000, 20000 and 50000. Results use all primes <= X
as the denominator, including isolated vertices. top1 refers to the
ceil(pi(X)/100) highest-degree vertices of the original graph.
"""

import csv
from collections import defaultdict, deque
from itertools import combinations
from math import fsum, gcd
from pathlib import Path

import networkx as nx
from verify_prime_paths import SCALES, factors, least_factors


def label_edges(x, primes, least):
    # Each bin entry is a unique (p, q, r). Its q and r are determined by p,a,b.
    bins = defaultdict(list)
    for p in primes:
        left = factors(p + 1, least)
        semiprimes = {u * v for u, v in combinations(left, 2)}
        right = set(factors(p + 2, least))
        for q in sorted(semiprimes):
            if q**3 > x:
                for r in sorted(right):
                    if r**3 > x:
                        bins[(p + 1) // q, (p + 2) // r].append((p, q % 2))
    counts = {kind: defaultdict(int) for kind in ("even", "odd", "cross")}
    for (a, b), entries in bins.items():
        for p, parity in entries:
            for s, other in bins.get((2*a, b), ()):
                if p == s:
                    continue
                kind = "cross" if parity != other else ("odd" if parity else "even")
                counts[kind][min(p, s), max(p, s)] += 1
    return counts


def matching_cover(graph, left, matching):
    # From unmatched left vertices, alternate an unused edge and a matched edge.
    seen = {p for p in left if p not in matching}
    queue = deque(seen)
    while queue:
        p = queue.popleft()
        neighbors = graph[p] if p in left else (matching[p],)
        for s in neighbors:
            if s not in seen and (p not in left or matching.get(p) != s):
                seen.add(s)
                queue.append(s)
    return (left - seen) | (seen - left)


def measure(x, primes, group, counts):
    edge_set = set().union(*(counter.keys() for counter in counts))
    graph = nx.Graph()
    graph.add_nodes_from(primes)
    graph.add_edges_from(sorted(edge_set))
    # Edge signs always differ. Recover a bipartition from adjacency alone.
    color = nx.bipartite.color(graph)
    left_nodes = {p for p, side in color.items() if side == 0}
    matching = nx.bipartite.hopcroft_karp_matching(graph, top_nodes=left_nodes)
    cover = matching_cover(graph, left_nodes, matching)
    assert all(matching.get(mate) == p and graph.has_edge(p, mate)
               for p, mate in matching.items())
    assert len(matching) == 2 * len(cover)
    assert all(p in cover or s in cover for p, s in edge_set)
    degrees = sorted(graph.degree(), key=lambda pair: (-pair[1], pair[0]))
    edges = len(edge_set)
    second = sum(d*d for _, d in degrees)
    assert 2 * edges == sum(d for _, d in degrees)
    size = len(primes)
    # Each vertex has incident weight at most one. Bipartite matching integrality
    # turns this feasible fractional matching into a lower bound on max_matching.
    fractional = fsum(1 / max(graph.degree[p], graph.degree[s]) for p, s in edge_set)
    assert fractional <= len(matching) / 2 + 1e-7
    # For distinct prime endpoints the shared cofactor must be gcd(p+2,s+2).
    unit_cofactor_edges = sum(gcd(p+2, s+2) == 1 for p, s in edge_set)
    top = degrees[:(size + 99) // 100]
    trimmed = graph.copy()
    trimmed.remove_nodes_from([p for p, _ in top])
    second_trimmed = sum(d*d for _, d in trimmed.degree())
    return dict(
        X=x, prime_count=size, group=group, edges=edges, degree_sq=second,
        witnesses=sum(sum(counter.values()) for counter in counts),
        max_matching=len(matching)//2, coverage=len(matching)/size,
        moment_ratio=edges**2/(2 * second * size) if second else 0,
        fractional_coverage=2*fractional/size, edges_with_b1=unit_cofactor_edges,
        nonisolated=sum(d > 0 for _, d in degrees), max_degree=degrees[0][1],
        top1_degree_sq_share=sum(d*d for _, d in top)/second if second else 0,
        moment_ratio_without_top1=(trimmed.number_of_edges()**2/(2 * second_trimmed * size)
                                   if second_trimmed else 0),
    )


def main():
    least = least_factors(max(SCALES) + 2)
    rows = []
    for x in SCALES:
        primes = [p for p in range(2, x + 1) if least[p] == p]
        counts = label_edges(x, primes, least)
        for group, classes in (("even", ("even",)), ("odd", ("odd",)),
                               ("cross", ("cross",)), ("same", ("even", "odd")),
                               ("all", ("even", "odd", "cross"))):
            row = measure(x, primes, group, [counts[c] for c in classes])
            rows.append(row)
            print(x, group, row["edges"], row["degree_sq"], row["max_matching"],
                  *(f"{row[k]:.4%}" for k in ("coverage", "moment_ratio",
                                                "top1_degree_sq_share",
                                                "moment_ratio_without_top1")),
                  flush=True)
    target = Path(__file__).with_name("semiprime_graph_audit.csv")
    with target.open("w", encoding="ascii", newline="") as output:
        writer = csv.DictWriter(output, fieldnames=rows[0])
        writer.writeheader()
        writer.writerows(rows)


if __name__ == "__main__":
    main()
