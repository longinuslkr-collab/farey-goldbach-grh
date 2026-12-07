"""Verify all finite certificates with Python's standard library.

Run: python verify_prime_paths.py
To regenerate the CSV using maximum-cardinality matching (needs NetworkX):
    python verify_prime_paths.py --generate

Each row describes two distinct primes P, S via
P+1=a*q1, S+1=2*a*q2, P+2=b*r1, S+2=b*r2.
Each q has exactly two prime factors with multiplicity; each r is prime.
The cube of each q and r exceeds the same global X.
"""

import argparse
import csv
import itertools
from collections import defaultdict
from math import isqrt
from pathlib import Path


SCALES = (5000, 20000, 50000)
CSV_FILE = Path(__file__).with_name("prime_path_certificates.csv")
FIELDS = ("X", "p", "s", "a", "b", "q1", "r1", "q2", "r2")


def least_factors(limit):
    least = list(range(limit + 1))
    for prime in range(2, isqrt(limit) + 1):
        if least[prime] == prime:
            for n in range(prime * prime, limit + 1, prime):
                if least[n] == n:
                    least[n] = prime
    return least


def factors(n, least):
    result = []
    while n > 1:
        result.append(least[n])
        n //= least[n]
    return result


def generate(x, primes, least):
    import networkx as nx

    bins = defaultdict(list)
    for p in primes:
        left = factors(p + 1, least)
        products = {u * v for u, v in itertools.combinations(left, 2)}
        right = set(factors(p + 2, least))
        for q in sorted(d for d in products if d ** 3 > x):
            for r in sorted(d for d in right if d ** 3 > x):
                bins[(p + 1) // q, (p + 2) // r].append(p)
    graph = nx.Graph()
    for (a, b), left_labels in bins.items():
        for p, s in itertools.product(left_labels, bins.get((2 * a, b), ())):
            if p != s:
                graph.add_edge(p, s, witness=(p, s, a, b))
    matching = nx.max_weight_matching(graph, maxcardinality=True)
    rows = []
    for u, v in matching:
        p, s, a, b = graph[u][v]["witness"]
        rows.append((x, p, s, a, b, (p+1)//a, (p+2)//b,
                     (s+1)//(2*a), (s+2)//b))
    return sorted(rows)


def verify(rows, x, primes, least):
    used = set()
    for row in rows:
        scale, p, s, a, b, q1, r1, q2, r2 = row
        if not (scale == x and 2 <= p <= x and 2 <= s <= x
                and least[p] == p and least[s] == s and p != s
                and p not in used and s not in used):
            raise ValueError(f"Invalid or reused prime label: {row}")
        if not (a > 0 and b > 0 and p+1 == a*q1 and p+2 == b*r1
                and s+1 == 2*a*q2 and s+2 == b*r2):
            raise ValueError(f"Invalid incidence: {row}")
        if not (min(q1, q2, r1, r2)**3 > x and least[r1] == r1
                and least[r2] == r2 and len(factors(q1, least)) == 2
                and len(factors(q2, least)) == 2):
            raise ValueError(f"Invalid factor type or threshold: {row}")
        used.update((p, s))
    print(f"X={x}  paths={len(rows)}  pi={len(primes)}"
          f"  combined={len(used)/len(primes):.4%}")


def pure_prime_bound(x, primes, least, exponent):
    threshold = x + 2 if exponent == 2 else x
    eligible = [p for p in primes if all(max(factors(p+j, least))**exponent
                                         > threshold for j in (1, 2))]
    # q odd, so v2(a) = v2(p+1) on every represented edge.
    even = sum((((p+1) & -(p+1)).bit_length()-1) % 2 == 0 for p in eligible)
    return len(eligible), min(even, len(eligible)-even)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--generate", action="store_true")
    args = parser.parse_args()
    least = least_factors(max(SCALES) + 2)
    by_scale = {x: [p for p in range(2, x + 1) if least[p] == p]
                for x in SCALES}
    if args.generate:
        rows = [row for x, primes in by_scale.items()
                for row in generate(x, primes, least)]
        with CSV_FILE.open("w", newline="", encoding="ascii") as out:
            writer = csv.writer(out)
            writer.writerow(FIELDS)
            writer.writerows(rows)
    with CSV_FILE.open(newline="", encoding="ascii") as source:
        reader = csv.reader(source)
        if tuple(next(reader)) != FIELDS:
            raise ValueError("Invalid CSV header")
        rows = [tuple(map(int, row)) for row in reader]
    if {row[0] for row in rows} != set(SCALES):
        raise ValueError("Unexpected scales")
    for x, primes in by_scale.items():
        verify([row for row in rows if row[0] == x], x, primes, least)
        for k in (2, 3):
            eligible, cap = pure_prime_bound(x, primes, least, k)
            print(f"  prime-prime 1/{k}: eligible={eligible},"
                  f" any-length path upper bound={cap}")


if __name__ == "__main__":
    main()
