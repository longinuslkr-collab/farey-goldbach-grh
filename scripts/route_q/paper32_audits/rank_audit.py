"""Exact F2 ranks and smooth-column counts. Only the Python standard library is used.

With --json FILE, also save the default reports as UTF-8 JSON. The optional
--centers N... argument accepts positive even centers instead of the six squares.
"""

import argparse
import json
from collections import Counter
from math import isqrt, prod
from pathlib import Path


def sieve(limit):
    least_factor = list(range(limit + 1))
    for p in range(2, isqrt(limit) + 1):
        if least_factor[p] == p:
            for k in range(p * p, limit + 1, p):
                if least_factor[k] == k:
                    least_factor[k] = p
    primes = [p for p in range(2, limit + 1) if least_factor[p] == p]
    return primes, least_factor


def integer_root(n, exponent):
    lo, hi = 0, 1 << ((n.bit_length() + exponent - 1) // exponent)
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if mid ** exponent <= n:
            lo = mid
        else:
            hi = mid - 1
    return lo


def independent_rows(rows):
    pivots = {}
    for row in rows:
        while row:
            index = row.bit_length() - 1
            if index not in pivots:
                pivots[index] = row
                break
            row ^= pivots[index]
    return list(pivots.values())


def minimum_positive_count(basis, count):
    """Exact signed-XOR branch and bound; a positive term charges even parity."""
    # Place frequent bits first in the branching order (highest bit first).
    basis = sorted(basis, key=int.bit_count)
    masks = Counter(sum(1 << i for i, row in enumerate(basis) if (row >> j) & 1)
                    for j in range(count))
    best = count

    def search(fixed, costs):
        nonlocal best
        # Negative weights charge odd parity, so mask zero only pays positive weights.
        fixed += max(costs.pop(0, 0), 0)
        if fixed >= best:
            return
        best = min(best, fixed + sum(weight for weight in costs.values() if weight > 0))
        if not costs or fixed == best:
            return
        bit = 1 << (max(costs).bit_length() - 1)
        unchanged = {mask: weight for mask, weight in costs.items() if not mask & bit}
        with_bit = [(mask ^ bit, weight) for mask, weight in costs.items() if mask & bit]
        children = []
        for sign in (1, -1):
            remainder = unchanged.copy()
            mandatory = fixed
            for mask, weight in with_bit:
                new = sign * weight
                old = unchanged.get(mask, 0)
                if old * new < 0:
                    # Opposite requirements on an identical residual mask:
                    # min(|old|, |new|) is paid in either parity assignment.
                    mandatory += min(abs(old), abs(new))
                if old + new:
                    remainder[mask] = old + new
                else:
                    remainder.pop(mask, None)
            children.append((mandatory, remainder))
        children.sort(key=lambda child: child[0] + max(child[1].get(0, 0), 0))
        for mandatory, remainder in children:
            search(mandatory, remainder)

    search(0, dict(masks))
    return best


def rank_report(n, y):
    primes, factor = sieve(n)
    rows = {q: 0 for q in primes if q <= y}
    count = nonzero = 0
    for p in primes:
        if p >= n:
            break
        value = n - p
        parity = set()
        while value > 1:
            q = factor[value]
            if q > y:
                break
            parity.symmetric_difference_update([q])
            value //= q
        if value != 1:
            continue
        for q in parity:
            rows[q] |= 1 << count
        count += 1
        nonzero += bool(parity)
    basis = independent_rows(rows.values())
    rank = len(basis)
    rank_augmented = len(independent_rows([*basis, (1 << count) - 1]))
    minimum_positive = minimum_positive_count(basis, count)
    assert (minimum_positive > 0) == (rank_augmented > rank)
    if rank <= 17:
        # Independently check small images via exhaustive Gray-code enumeration.
        by_enumeration = count
        pattern = 0
        for step in range(1, 1 << rank):
            pattern ^= basis[(step & -step).bit_length() - 1]
            by_enumeration = min(by_enumeration, count - pattern.bit_count())
        assert minimum_positive == by_enumeration
    return dict(N=n, y=y, columns=count, nonzero_columns=nonzero,
                active_rows=sum(row != 0 for row in rows.values()),
                factor_base_rows=len(rows), rank=rank, odd_relation=rank_augmented > rank,
                minimum_positive=minimum_positive)


def empty_example(y):
    primes, _ = sieve(2 * y)
    base = [p for p in primes if p <= y]
    primorial = prod(base)
    r = next(p for p in primes if p > y)
    forbidden = set()
    for q in base:
        power = q
        while q + power <= primorial * y**4:
            if (q + power) % primorial == 0:
                forbidden.add((q + power) // primorial)
            power *= q
    for k in range(pow(primorial, -1, r), y**4 + 1, r):
        if k not in forbidden and k < primorial:
            n = primorial * k
            assert (n - 1) % r == 0 and n - 1 > r and isqrt(n)**2 != n
            # Each non-unit smooth complement can only be a power of its label q.
            for q in base:
                remaining = n - q
                while remaining % q == 0:
                    remaining //= q
                assert remaining > 1
            return dict(Y=y, L=primorial, k=k, N=n, factor_of_N_minus_1=r,
                        columns=0, nonzero_columns=0, rank=0)
    raise ArithmeticError("No admissible multiplier in this finite search")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--centers", nargs="+", type=int,
                        default=[s*s for s in (32, 40, 50, 64, 100, 128)])
    parser.add_argument("--json", type=Path)
    args = parser.parse_args()
    if any(n < 4 or n % 2 for n in args.centers):
        parser.error("centers must be even integers >= 4")
    ranks = []
    for n in args.centers:
        for denominator in (10, 4, 2):
            result = rank_report(n, integer_root(n, denominator))
            ranks.append(dict(delta=f"1/{denominator}", **result))
    result = dict(ranks=ranks, dependent_nonzero_rows_example=rank_report(16, 7),
                  empty_non_square_examples=[empty_example(y) for y in (11, 19, 31, 47, 71)])
    report = json.dumps(result, ensure_ascii=False, indent=2)
    if args.json:
        args.json.write_text(report + "\n", encoding="utf-8")
    print(report)


if __name__ == "__main__":
    main()
