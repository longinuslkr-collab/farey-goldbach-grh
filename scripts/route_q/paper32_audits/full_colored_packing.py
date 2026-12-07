"""Prime-disjoint (1,0) and (0,1) short certificates on the full odd graph.

The graph contains all positive odd vertices that occur on an edge. Use with
colored_packing.py in the same directory. The default packing and both
verification modes use the standard library. The optional --lp mode uses
NumPy and SciPy to construct exact LP certificates for 1024, 2026 and 3000.
"""
import argparse
import json
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import isqrt, log1p
from pathlib import Path
from random import Random

from colored_packing import (
    PAPER_CENTERS, certificate_rows, dual_prices, parse_rational, primes_upto, require,
    verify_cycle,
)

PAPER_INTEGER_COUNTS = dict(zip(PAPER_CENTERS, (16, 26, 25, 57, 101)))
PAPER_LP_OPTIMA = {1024: Fraction(620, 37), 2026: Fraction(265507, 8818), 3000: Fraction(25)}


def make_graph(n):
    primes = primes_upto(n)
    t = min(p for p in primes if p % 2 and n % p)
    adj = defaultdict(dict)
    small = range(1, isqrt(n) + 1, 2)
    for a in small:
        for b in range(a + 2, (n - 2) // a + 1, 2):
            edge = tuple((p, j) for j in (0, 1)
                         if (p := n - t**j * a * b) in primes)
            if edge:
                adj[a][b] = adj[b][a] = edge
    return t, adj, small


def cycles_from_path(adj, path):
    size = len(path)
    arcs = [adj[a][b] for a, b in zip(path, path[1:] + path[:1])]
    for assignment in product(*arcs):
        labels, js = zip(*assignment)
        if sum(js) % 2 == size - 3 and len(set(labels)) == size:
            yield labels, js


def enumerate_candidates(n):
    t, adj, small = make_graph(n)
    # Store one representation per prime-label set. Other representations
    # cannot alter the packing constraints or the certificate type.
    candidates = [{}, {}]
    def add(path):
        family = candidates[len(path) - 3]
        for labels, js in cycles_from_path(adj, path):
            key = tuple(sorted(labels))
            if key not in family:
                family[key] = (path, js, labels)
    for a, c in combinations(small, 2):
        common = sorted(adj[a].keys() & adj[c].keys())
        if c in adj[a]:
            for b in common:
                if b > c:
                    add((a, c, b))
        for b, d in combinations(common, 2):
            # In a 4-cycle, two vertices above sqrt(N) cannot be adjacent.
            # At least one pair of opposite vertices is therefore small.
            if d <= small[-1] and (b, d) < (a, c):
                continue
            add((a, b, c, d))
    return t, candidates


def label_capacity(first, second):
    return min(len(set(first) | set(second)) // 7, len(first) // 3, len(second) // 4)


def pack(families, rounds):
    keys = [list(family) for family in families]
    counts = [Counter(p for c in family for p in c) for family in keys]
    union = set(counts[0]) | set(counts[1])
    cap = label_capacity(*counts)
    rng = Random(731)
    best = [[], []]
    for trial in range(rounds):
        # Give frequently used labels a higher cost, varying both scarcity
        # weights and order to explore different feasible integer packings.
        ratio = 0.1 + rng.random() * 0.8
        costs = {p: (0.3 + rng.random() * 1.4) *
                 (ratio * log1p(counts[0][p]) + (1 - ratio) * log1p(counts[1][p]))
                 for p in union}
        order = [iter(sorted(family, key=lambda c: sum(costs[p] for p in c)
                             * (0.85 + rng.random() * 0.3))) for family in keys]
        used = set()
        chosen = [[], []]
        for step in range(cap * 2):
            typ = (step + trial) % 2
            selected = next((c for c in order[typ] if used.isdisjoint(c)), None)
            if selected is None:
                break
            chosen[typ].append(selected)
            used.update(selected)
        target = min(map(len, chosen))
        if target > len(best[0]):
            best = [family[:target] for family in chosen]
    return best, cap


def verify(n, t, packings):
    primes = primes_upto(n)
    require(type(t) is int and t == min(p for p in primes if p % 2 and n % p),
            f"N={n}: wrong color prime")
    seen = set()
    counts = [0, 0]
    for path, colors, ps in packings:
        typ = verify_cycle(n, t, path, colors, ps, primes)
        require(seen.isdisjoint(ps), f"N={n}: integer packing reuses a prime label")
        seen.update(ps)
        counts[typ] += 1
    require(counts[0] == counts[1], f"N={n}: packing counts are unbalanced")
    return counts[0]


def smoothness(n, ps):
    largest = 1
    for p in ps:
        m = n - p
        q = 2
        while q * q <= m:
            while m % q == 0:
                largest = max(largest, q)
                m //= q
            q = 3 if q == 2 else q + 2
        largest = max(largest, m)
    return largest


def verify_lp(row, families):
    n = row["N"]
    allowed = {p for family in families for key in family for p in key}
    prices = dual_prices(row["prices"], allowed, n)
    raw_type_prices = row["type_prices"]
    require(isinstance(raw_type_prices, list), f"N={n}: dual type weights must be a list")
    type_prices = [parse_rational(value, f"N={n}: dual type weight")
                   for value in raw_type_prices]
    upper = parse_rational(row["upper"], f"N={n}: fractional optimum")
    require(len(type_prices) == 2 and min(type_prices) >= 0 and sum(type_prices) >= 1,
            f"N={n}: infeasible dual type weights")
    require(sum(prices.values()) == upper, f"N={n}: dual objective disagrees")
    for typ, family in enumerate(families):
        for key in family:
            require(sum(prices.get(p, 0) for p in key) >= type_prices[typ],
                    f"N={n}: dual prices do not cover cycle {key}")
    totals = [Fraction(), Fraction()]
    loads = Counter()
    for labels, weight in row["primal"].items():
        key = tuple(map(int, labels.split(",")))
        typ = len(key) - 3
        value = parse_rational(weight, f"N={n}: fractional primal weight")
        require(typ in (0, 1) and key in families[typ] and value > 0
                and labels == ",".join(map(str, key)),
                f"N={n}: invalid fractional primal witness {labels!r}")
        totals[typ] += value
        for p in key:
            loads[p] += value
    require(min(totals) == upper, f"N={n}: fractional primal objective disagrees")
    require(max(loads.values(), default=0) <= 1, f"N={n}: fractional primal exceeds label capacity")


def check_integer_row(row):
    n = row["N"]
    target = row["joint_integer_lower"]
    require(type(target) is int and target == PAPER_INTEGER_COUNTS[n],
            f"N={n}: packing count must match the published table")
    cycles = row["integer"]
    require(isinstance(cycles, list) and len(cycles) == 2 * target,
            f"N={n}: integer list does not contain the reported cycles")
    packings = [(c["vertices"], c["j"], c["primes"]) for c in cycles]
    require(verify(n, row["t"], packings) == target, f"N={n}: packing count disagrees")
    for cycle in cycles:
        cutoff = cycle["smoothness"]
        require(type(cutoff) is int and cutoff == smoothness(n, cycle["primes"]),
                f"N={n}: incorrect smoothness")
    _, families = enumerate_candidates(n)
    reported_counts = row["candidates_3_4"]
    require(isinstance(reported_counts, list) and all(type(x) is int for x in reported_counts)
            and reported_counts == list(map(len, families)),
            f"N={n}: candidate counts disagree")
    label_sets = [{p for key in family for p in key} for family in families]
    upper = row["label_count_upper"]
    require(type(upper) is int and upper == label_capacity(*label_sets),
            f"N={n}: label-count upper bound disagrees")


def check_lp_row(row):
    n = row["N"]
    require(parse_rational(row["upper"], f"N={n}: fractional optimum") == PAPER_LP_OPTIMA[n],
            f"N={n}: LP optimum must match the published table")
    require(bool(row["primal"]), f"N={n}: fractional primal must contain witnesses")
    _, families = enumerate_candidates(n)
    verify_lp(row, families)


def lp_certificate(n, families):
    import numpy as np
    from scipy.optimize import linprog
    from scipy.sparse import coo_matrix
    from colored_packing import exact

    keys = list(families[0]) + list(families[1])
    labels = sorted({p for k in keys for p in k})
    index = {p: i for i, p in enumerate(labels)}
    rows, cols, data = [], [], []
    for c, key in enumerate(keys):
        for p in key:
            rows.append(c)
            cols.append(index[p])
            data.append(-1)
        rows.append(c)
        cols.append(len(labels) + len(key) - 3)
        data.append(1)
    for typ in (0, 1):
        rows.append(len(keys))
        cols.append(len(labels) + typ)
        data.append(-1)
    matrix = coo_matrix((data, (rows, cols)), shape=(len(keys) + 1, len(labels) + 2)).tocsc()
    lp = linprog(np.r_[np.ones(len(labels)), 0, 0], A_ub=matrix,
                 b_ub=np.r_[np.zeros(len(keys)), -1], method="highs")
    require(lp.success, f"N={n}: LP solver failed: {lp.message}")
    prices = list(map(exact, lp.x[:-2]))
    primal = [exact(-v) for v in lp.ineqlin.marginals[:-1]]
    row = {"N": n, "upper": str(sum(prices)),
           "type_prices": [str(exact(v)) for v in lp.x[-2:]],
           "prices": {str(p): str(v) for p, v in zip(labels, prices) if v},
           "primal": {",".join(map(str, k)): str(v) for k, v in zip(keys, primal) if v}}
    verify_lp(row, families)
    return row


def seek_integer_target(families, target, seconds):
    import numpy as np
    from scipy.optimize import Bounds, LinearConstraint, milp
    from scipy.sparse import coo_matrix

    keys = list(families[0]) + list(families[1])
    labels = sorted({p for k in keys for p in k})
    index = {p: i for i, p in enumerate(labels)}
    rows, cols = [], []
    for c, key in enumerate(keys):
        for p in key:
            rows.append(index[p])
            cols.append(c)
        rows.append(len(labels) + len(key) - 3)
        cols.append(c)
    matrix = coo_matrix((np.ones(len(cols)), (rows, cols)),
                        shape=(len(labels) + 2, len(keys))).tocsc()
    restrictions = LinearConstraint(matrix, np.r_[np.zeros(len(labels)), target, target],
                                   np.r_[np.ones(len(labels)), target, target])
    result = milp(np.zeros(len(keys)), integrality=np.ones(len(keys)), bounds=Bounds(0, 1),
                  constraints=restrictions, options={"time_limit": seconds})
    if result.x is None:
        return None
    return [families[len(k) - 3][k] for k, x in zip(keys, result.x) if x > 0.5]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rounds", type=int, default=24)
    parser.add_argument("--values", type=int, nargs="+",
                        default=PAPER_CENTERS, help="centers to use when generating witnesses")
    parser.add_argument("--output", type=Path, default=Path("full_colored_packing.json"))
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--check", type=Path, help="verify the five published integer packings")
    modes.add_argument("--check-lp", type=Path, help="verify the three published fractional optima")
    modes.add_argument("--lp", type=Path, help="solve the first three full-graph LPs and save proofs")
    parser.add_argument("--target", action="append", default=[], metavar="N:K",
                        help="also seek K integer certificates of each type for N with SciPy MILP")
    parser.add_argument("--seconds", type=int, default=30, help="time limit per MILP target")
    args = parser.parse_args()
    if args.lp:
        rows = [lp_certificate(n, enumerate_candidates(n)[1]) for n in PAPER_LP_OPTIMA]
        args.lp.write_text(json.dumps(rows, indent=2) + "\n", encoding="utf-8")
        return
    if args.check or args.check_lp:
        try:
            if args.check_lp:
                rows = certificate_rows(args.check_lp, PAPER_LP_OPTIMA)
                for row in rows:
                    check_lp_row(row)
            else:
                rows = certificate_rows(args.check, PAPER_CENTERS)
                for row in rows:
                    check_integer_row(row)
        except (OSError, ValueError, KeyError, TypeError, AttributeError, ZeroDivisionError) as exc:
            parser.error(f"invalid certificate: {exc}")
        for row in rows:
            if args.check_lp:
                print(row["N"], "full LP optimum", row["upper"])
            else:
                print(row["N"], row["joint_integer_lower"], "per type verified")
        return
    rows = []
    targets = [tuple(map(int, entry.split(":"))) for entry in args.target]
    for n in args.values:
        t, families = enumerate_candidates(n)
        best, cap = pack(families, args.rounds)
        packings = [family[k] for family, chosen in zip(families, best) for k in chosen]
        lower = verify(n, t, packings)
        for target_n, target in targets:
            if target_n == n and target > lower:
                trial = seek_integer_target(families, target, args.seconds)
                if trial is not None and verify(n, t, trial) == target:
                    packings, lower = trial, target
        print(n, t, list(map(len, families)), lower, cap, flush=True)
        rows.append({"N": n, "t": t, "candidates_3_4": list(map(len, families)),
                     "joint_integer_lower": lower, "label_count_upper": cap,
                     "integer": [{"vertices": path, "j": colors, "primes": ps,
                                  "smoothness": smoothness(n, ps)}
                                 for path, colors, ps in packings]})
    args.output.write_text(json.dumps(rows, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
