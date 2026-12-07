"""Reproduce simultaneous prime-disjoint triangle and quadrilateral certificates.

Run with Python 3, NumPy and SciPy, for example:
    python colored_packing.py --output colored_packing.json
Verify the paper's five-center certificate table with the standard library:
    python colored_packing.py --check colored_packing.json
All graph vertices are positive odd integers up to the specified bound. A
column of the packing LP is an undirected vertex-simple cycle with distinct
prime labels. The two designated families have (length mod 2, sum(j) mod 2)
equal to (1,0) and (0,1) respectively. Both families share every capacity.
The JSON includes exact fractional primal/dual and integer certificates.
"""
import argparse
import json
from fractions import Fraction
from itertools import combinations, permutations, product
from math import isqrt, prod
from pathlib import Path

PAPER_CENTERS = (1024, 2026, 3000, 5000, 10000)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def _reject_float(literal):
    raise ValueError(f"float literal forbidden in exact rational JSON: {literal}")


def parse_rational(value, field):
    require(not isinstance(value, bool) and type(value) in (str, int),
            f"{field}: expected an integer or quoted rational")
    return Fraction(value)


def certificate_rows(path, expected_centers):
    def unique_object(pairs):
        obj = {}
        for key, value in pairs:
            require(key not in obj, f"duplicate JSON key {key!r}")
            obj[key] = value
        return obj

    rows = json.loads(path.read_text(encoding="utf-8"),
                      object_pairs_hook=unique_object,
                      parse_float=_reject_float, parse_constant=_reject_float)
    require(isinstance(rows, list) and rows, "certificate table must be a nonempty list")
    centers = set()
    for row in rows:
        require(isinstance(row, dict) and type(row.get("N")) is int,
                "each certificate record must have an integer center N")
        n = row["N"]
        require(n not in centers, f"duplicate center {n}")
        centers.add(n)
    expected = set(expected_centers)
    require(centers == expected,
            f"invalid center set: missing {sorted(expected - centers)}, "
            f"unexpected {sorted(centers - expected)}")
    return rows


def verify_cycle(n, t, path, colors, ps, allowed_primes, vertex_max=None):
    require(all(isinstance(seq, (list, tuple)) for seq in (path, colors, ps)),
            f"N={n}: cycle vertices, colors, and labels must be sequences")
    length = len(path)
    require(length in (3, 4) and len(colors) == len(ps) == length,
            f"N={n}: invalid cycle length")
    require(all(type(v) is int and v > 0 and v % 2 for v in path)
            and len(set(path)) == length,
            f"N={n}: cycle vertices must be distinct positive odd integers")
    if vertex_max is not None:
        require(max(path) <= vertex_max, f"N={n}: vertex exceeds vertex_max")
    require(all(type(j) is int and j in (0, 1) for j in colors)
            and sum(colors) % 2 == length - 3,
            f"N={n}: invalid cycle color signature")
    require(all(type(p) is int for p in ps) and len(set(ps)) == length
            and set(ps) <= allowed_primes,
            f"N={n}: labels must be distinct primes of the graph")
    expected = [n - t**j * a * b for a, b, j in zip(path, path[1:] + path[:1], colors)]
    require(list(ps) == expected, f"N={n}: labels do not match the reflected edges")
    scale = t**(length - 3)
    complement_product = prod(n - p for p in ps)
    require(complement_product % scale == 0
            and isqrt(complement_product // scale)**2 == complement_product // scale,
            f"N={n}: incorrect square class")
    return length - 3


def dual_prices(raw_prices, allowed, n):
    require(isinstance(raw_prices, dict), f"N={n}: dual prices must be an object")
    prices = {}
    for key, value in raw_prices.items():
        p = int(key)
        price = parse_rational(value, f"N={n}: dual price for label {key!r}")
        require(key == str(p) and p in allowed and price >= 0,
                f"N={n}: invalid dual price for label {key!r}")
        prices[p] = price
    return prices


def primes_upto(n):
    sieve = bytearray([1]) * (n + 1)
    sieve[:2] = bytes(2)
    for i in range(2, isqrt(n) + 1):
        if sieve[i]:
            sieve[i * i::i] = bytes((n - i * i) // i + 1)
    return frozenset(i for i in range(2, n + 1) if sieve[i])


def enumerate_cycles(n, bound):
    primes = primes_upto(n)
    t = min(p for p in primes if p % 2 and n % p)
    vertices = range(1, bound + 1, 2)
    edges = {}
    for a, b in combinations(vertices, 2):
        edges[a, b] = [(p, j) for j in (0, 1)
                       if (p := n - t**j * a * b) in primes]
    cycles = {}
    for size, color in [(3, 0), (4, 1)]:
        for first, *others in combinations(vertices, size):
            for tail in permutations(others):
                if tail[0] > tail[-1]:
                    continue
                path = (first,) + tail
                arcs = [edges[tuple(sorted((a, b)))]
                        for a, b in zip(path, path[1:] + path[:1])]
                for assignment in product(*arcs):
                    labels, colors = zip(*assignment)
                    if sum(colors) % 2 != color or len(set(labels)) < size:
                        continue
                    key = tuple(sorted(labels))
                    cycles.setdefault(key, (path, colors, labels))
    return t, list(cycles.values())


def exact(value):
    return Fraction(float(value)).limit_denominator(10**6)


def smoothness(n, ps, small_primes):
    return max((q for q in small_primes if any((n - p) % q == 0 for p in ps)),
               default=1)


def find_packing(n, bound):
    import numpy as np
    from scipy.optimize import Bounds, LinearConstraint, linprog, milp
    from scipy.sparse import coo_matrix

    t, cycles = enumerate_cycles(n, bound)
    labels = sorted({p for _, _, ps in cycles for p in ps})
    indices = {p: i for i, p in enumerate(labels)}
    rows, cols, data = [], [], []
    for c, (path, _, ps) in enumerate(cycles):
        for p in ps:
            rows.append(indices[p])
            cols.append(c)
            data.append(1)
        rows.append(len(labels) + len(path) - 3)
        cols.append(c)
        data.append(-1)
    for row in (len(labels), len(labels) + 1):
        rows.append(row)
        cols.append(len(cycles))
        data.append(1)
    a = coo_matrix((data, (rows, cols)),
                   shape=(len(labels) + 2, len(cycles) + 1)).tocsc()
    upper = np.r_[np.ones(len(labels)), 0, 0]
    objective = np.zeros(len(cycles) + 1)
    objective[-1] = -1
    lp = linprog(objective, A_ub=a, b_ub=upper, method="highs")
    require(lp.success, f"N={n}: LP solver failed: {lp.message}")
    k = exact(lp.x[-1])
    dual = [exact(-v) for v in lp.ineqlin.marginals]
    primal = [exact(v) for v in lp.x[:-1]]
    require(all(v >= 0 for v in dual + primal) and sum(dual[-2:]) >= 1,
            f"N={n}: reconstructed LP weights are infeasible")
    loads = dict.fromkeys(labels, Fraction())
    totals = [Fraction(), Fraction()]
    for c, (path, _, ps) in enumerate(cycles):
        typ = len(path) - 3
        require(sum(dual[indices[p]] for p in ps) >= dual[len(labels) + typ],
                f"N={n}: reconstructed LP dual misses a cycle")
        totals[typ] += primal[c]
        for p in ps:
            loads[p] += primal[c]
    require(max(loads.values(), default=0) <= 1 and min(totals) >= k,
            f"N={n}: reconstructed LP primal is infeasible")
    require(sum(dual[:-2]) == k, f"N={n}: reconstructed LP objectives disagree")
    # Use the exact fractional upper bound to fix the integer target first.
    # Search success at this target proves integer optimality immediately.
    target = int(k)
    base = a[:-2, :-1]
    counts = -a[-2:, :-1]
    constraints = [LinearConstraint(base, 0, 1)]
    while target:
        trial = milp(np.zeros(len(cycles)), integrality=np.ones(len(cycles)),
                     bounds=Bounds(0, 1),
                     constraints=constraints + [LinearConstraint(counts, target, target)])
        if trial.success:
            break
        if trial.status != 2:
            raise RuntimeError(trial.message)
        target -= 1
    if target == 0:
        chosen = []
    else:
        chosen = [c for c, value in enumerate(trial.x) if value > 0.5]
    seen = set()
    selected = [0, 0]
    for c in chosen:
        path, colors, ps = cycles[c]
        typ = len(ps) - 3
        require(seen.isdisjoint(ps), f"N={n}: reconstructed integer packing reuses a label")
        seen.update(ps)
        selected[typ] += 1
        scale = t**typ
        m = prod(n - p for p in ps)
        require(m % scale == 0 and isqrt(m // scale)**2 == m // scale,
                f"N={n}: reconstructed integer packing has incorrect square class")
    require(selected == [target, target], f"N={n}: reconstructed integer counts disagree")
    small_primes = primes_upto(max(t, bound))
    def record(c):
        path, colors, ps = cycles[c]
        return {"vertices": path, "j": colors, "primes": ps,
                "smoothness": smoothness(n, ps, small_primes)}
    return {"N": n, "t": t, "vertex_max": bound,
            "candidates_3_4": [sum(len(c[0]) == s for c in cycles) for s in (3, 4)],
            "prime_labels_used_by_candidates": len(labels),
            "fractional_balanced_optimum": str(k), "integer_per_type": target,
            "integer": [record(c) for c in chosen],
            "fractional_primal": [dict(record(c), weight=str(v))
                                  for c, v in enumerate(primal) if v],
            "fractional_dual_prime_prices": {str(p): str(dual[i])
                                             for p, i in indices.items() if dual[i]},
            "fractional_dual_type_weights": list(map(str, dual[-2:]))}


def verify(result, *, require_positive=False):
    n, bound = result["N"], result["vertex_max"]
    require(type(bound) is int and bound > 0, f"N={n}: invalid vertex_max")
    t, cycles = enumerate_cycles(n, bound)
    small_primes = primes_upto(max(t, bound))
    keys = {tuple(sorted(ps)) for _, _, ps in cycles}
    require(type(result["t"]) is int and result["t"] == t,
            f"N={n}: wrong color prime")
    expected_counts = [sum(len(key) == size for key in keys) for size in (3, 4)]
    reported_counts = result["candidates_3_4"]
    require(isinstance(reported_counts, list) and all(type(x) is int for x in reported_counts)
            and reported_counts == expected_counts, f"N={n}: candidate counts disagree")
    allowed = {p for key in keys for p in key}
    label_count = result["prime_labels_used_by_candidates"]
    require(type(label_count) is int and label_count == len(allowed),
            f"N={n}: candidate label count disagrees")
    prices = dual_prices(result["fractional_dual_prime_prices"], allowed, n)
    raw_type_weights = result["fractional_dual_type_weights"]
    require(isinstance(raw_type_weights, list), f"N={n}: dual type weights must be a list")
    type_weights = [parse_rational(value, f"N={n}: dual type weight")
                    for value in raw_type_weights]
    require(len(type_weights) == 2 and min(type_weights) >= 0 and sum(type_weights) >= 1,
            f"N={n}: infeasible dual type weights")
    for key in keys:
        require(sum(prices.get(p, 0) for p in key) >= type_weights[len(key) - 3],
                f"N={n}: dual prices do not cover cycle {key}")
    k = parse_rational(result["fractional_balanced_optimum"], f"N={n}: fractional optimum")
    require(sum(prices.values()) == k, f"N={n}: dual objective disagrees")
    target = result["integer_per_type"]
    require(type(target) is int and target >= 0, f"N={n}: invalid integer packing count")
    if require_positive:
        require(target > 0, f"N={n}: paper table must report a positive packing count")
    for field in ("fractional_primal", "integer"):
        witnesses = result[field]
        require(isinstance(witnesses, list) and (witnesses or not require_positive),
                f"N={n}: {field} must contain witnesses")
        loads = dict.fromkeys(allowed, Fraction())
        totals = [Fraction(), Fraction()]
        for cycle in witnesses:
            path, colors, ps = [cycle[f] for f in ("vertices", "j", "primes")]
            typ = verify_cycle(n, t, path, colors, ps, allowed, bound)
            require(tuple(sorted(ps)) in keys, f"N={n}: cycle absent from enumerated candidates")
            cutoff = cycle["smoothness"]
            require(type(cutoff) is int and cutoff == smoothness(n, ps, small_primes),
                    f"N={n}: incorrect smoothness")
            weight = (parse_rational(cycle["weight"], f"N={n}: fractional primal weight")
                      if field == "fractional_primal" else 1)
            require(weight > 0, f"N={n}: fractional primal weights must be positive")
            for p in ps:
                loads[p] += weight
            totals[typ] += weight
        require(max(loads.values(), default=0) <= 1, f"N={n}: {field} exceeds label capacity")
        if field == "fractional_primal":
            require(min(totals) == k, f"N={n}: fractional primal objective disagrees")
        else:
            require(totals == [target, target], f"N={n}: integer packing counts disagree")
    return k, target


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--vertex-max", type=int, default=37)
    parser.add_argument("--values", type=int, nargs="+",
                        default=PAPER_CENTERS, help="centers to use when generating witnesses")
    parser.add_argument("--output", type=Path, default=Path("colored_packing.json"))
    parser.add_argument("--check", type=Path,
                        help="verify a five-center paper certificate table exactly")
    args = parser.parse_args()
    if args.check:
        try:
            rows = certificate_rows(args.check, PAPER_CENTERS)
            results = [(row["N"], *verify(row, require_positive=True)) for row in rows]
        except (OSError, ValueError, KeyError, TypeError, AttributeError, ZeroDivisionError) as exc:
            parser.error(f"invalid certificate: {exc}")
        for n, k, target in results:
            print(n, "LP optimum", k, "integer per type", target,
                  "integer optimum certified" if target == int(k) else "integer lower bound")
        return
    results = []
    for n in args.values:
        value = find_packing(n, args.vertex_max)
        verify(value)
        print(n, value["t"], value["candidates_3_4"],
              value["fractional_balanced_optimum"], value["integer_per_type"], flush=True)
        results.append(value)
    args.output.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
