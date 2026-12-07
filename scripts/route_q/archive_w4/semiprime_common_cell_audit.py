"""Audit equal-v2 common (h,b) cells on the upper half of the prime range.

Run with Python 3.10+ alongside verify_prime_paths.py.  The CSV partitions
neither the c cutoffs nor the modes: the rows are sensitivity comparisons.
For each mixed cell both roles are checked by an independent progression walk.
"""

import csv
from collections import Counter, defaultdict
from dataclasses import dataclass, field
from fractions import Fraction
from itertools import combinations
from math import gcd
from pathlib import Path

from verify_prime_paths import factors, least_factors


SCALES = (50_000, 100_000)
CUTOFFS = tuple(Fraction(s) for s in (".001", ".01", ".05", ".10", ".20"))
EXPONENT_DELTA = Fraction(".001")
UPPER_EXPONENT = Fraction(".495")
RESERVOIR_EXPONENT = Fraction(".505")
MODULUS_EXPONENTS = tuple(Fraction(s) for s in (".50", ".625", ".90"))
OUTPUT = Path(__file__).with_suffix(".csv")


@dataclass
class Cell:
    prime_left: set[int] = field(default_factory=set)
    semiprime_left: set[int] = field(default_factory=set)


def above_power(value, scale, exponent):
    return value ** exponent.denominator > scale ** exponent.numerator


def build_cells(scale, primes, least, large_factor=False):
    min_left_prime = float(scale) ** float(EXPONENT_DELTA)
    reservoir_threshold = float(scale) ** float(RESERVOIR_EXPONENT)
    upper_b = float(scale) ** float(UPPER_EXPONENT)
    cells = defaultdict(Cell)
    for p in primes:
        left = [q for q in factors(p + 1, least) if q % 2]
        prime_left = {q for q in left if (2*q) ** 3 > scale
                      and (not large_factor or q > reservoir_threshold)}
        semiprime_left = {q*s for q, s in combinations(left, 2)
                          if min(q, s) > min_left_prime and (q*s) ** 3 > scale
                          and (not large_factor or max(q, s) > reservoir_threshold)}
        for r in set(factors(p + 2, least)):
            b = (p + 2) // r
            if (r ** 3 <= scale or b >= upper_b
                    or (large_factor and r <= reservoir_threshold)):
                continue
            for u in prime_left:
                cells[((p + 1) // u, b)].prime_left.add(p)
            for u in semiprime_left:
                cells[((p + 1) // u, b)].semiprime_left.add(p)
    return cells


def walk_cell(scale, h, b, least, large_factor):
    assert h % 2 == 0 and b % 2 == 1 and gcd(h, b) == 1
    if b == 1:
        first_residue = 1
    else:
        first_residue = -pow(h, -1, b) % b
        if first_residue % 2 == 0:
            first_residue += b
    lower = (scale // 2 + 2 + h - 1) // h
    upper = (scale + 1) // h
    start = lower + (first_residue - lower) % (2*b)
    found = Cell()
    for u in range(start, upper + 1, 2*b):
        p = h*u - 1
        r = (p + 2) // b
        if least[p] != p or least[r] != r or r ** 3 <= scale:
            continue
        if large_factor and not above_power(r, scale, RESERVOIR_EXPONENT):
            continue
        shape = factors(u, least)
        if len(shape) == 1 and (2*u) ** 3 > scale:
            if not large_factor or above_power(u, scale, RESERVOIR_EXPONENT):
                found.prime_left.add(p)
        if len(shape) == 2 and u ** 3 > scale and above_power(min(shape), scale, EXPONENT_DELTA):
            if not large_factor or above_power(max(shape), scale, RESERVOIR_EXPONENT):
                found.semiprime_left.add(p)
    return found


def measure(scale, prime_count, interval_count, cells, c, mode, modulus_limit=None):
    eligible = {key: cell for key, cell in cells.items()
                if above_power(key[1], scale, c)
                and (modulus_limit is None or not above_power(key[0]*key[1], scale, modulus_limit))}
    capacitated = {key: cell for key, cell in eligible.items() if 4*key[0]*key[1] <= scale}
    mixed = [cell for cell in capacitated.values() if cell.prime_left and cell.semiprime_left]
    min_sum = sum(min(len(cell.prime_left), len(cell.semiprime_left)) for cell in mixed)
    gap_sum = sum(len(cell.prime_left) + len(cell.semiprime_left)
                  - abs(len(cell.semiprime_left) - len(cell.prime_left))
                  for cell in capacitated.values())
    assert gap_sum == 2*min_sum
    assert sum(min(len(cell.prime_left), len(cell.semiprime_left))
               for cell in eligible.values()) == min_sum
    incidence = Counter(p for cell in mixed for p in (cell.prime_left | cell.semiprime_left))
    max_incidence = max(incidence.values(), default=0)
    return dict(
        X=scale, mode=mode, c=float(c),
        modulus_exponent=float(modulus_limit) if modulus_limit is not None else "",
        prime_count=prime_count,
        interval_prime_count=interval_count, eligible_cells=len(eligible),
        capacitated_cells=len(capacitated), mixed_cells=len(mixed),
        A_incidences=sum(len(cell.prime_left) for cell in capacitated.values()),
        B_incidences=sum(len(cell.semiprime_left) for cell in capacitated.values()),
        min_sum=min_sum, gap_sum=gap_sum, min_over_pi=min_sum/prime_count,
        gap_over_pi=gap_sum/prime_count, max_mixed_cell_incidence=max_incidence,
        path_coverage_lower=gap_sum/(prime_count*max_incidence) if max_incidence else 0,
    )


def main():
    least = least_factors(max(SCALES) + 2)
    rows = []
    for scale in SCALES:
        primes = [n for n in range(2, scale + 1) if least[n] == n]
        sample = [p for p in primes if 2*p > scale]
        for mode, large_factor in (("base", False), ("large_factor", True)):
            cells = build_cells(scale, sample, least, large_factor)
            for (h, b), cell in cells.items():
                assert cell == walk_cell(scale, h, b, least, large_factor)
                assert not (cell.prime_left & cell.semiprime_left)
            rows.extend(measure(scale, len(primes), len(sample), cells, c, mode) for c in CUTOFFS)
            rows.extend(measure(scale, len(primes), len(sample), cells, Fraction(".05"), mode, limit)
                        for limit in MODULUS_EXPONENTS)
    with OUTPUT.open("w", encoding="ascii", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=rows[0])
        writer.writeheader()
        writer.writerows(rows)
    for row in rows:
        print(f"{row['X']:>6} {row['mode']:>12} {row['c']:>5g} {row['modulus_exponent']:>5} "
              f"{row['mixed_cells']:>5} {row['min_sum']:>5} {row['gap_sum']:>5} "
              f"{row['min_over_pi']:>8.3%} {row['gap_over_pi']:>8.3%} "
              f"{row['max_mixed_cell_incidence']:>3}")


if __name__ == "__main__":
    main()
