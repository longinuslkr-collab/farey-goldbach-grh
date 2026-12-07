"""Exact coefficient, admissibility and squareclass checks for the seven shifts.

Run `python seven_template.py --degree 12 --primes 3 5 7`.
Local tests cover every prime at most 7d and the prime t. For larger primes
different from t, the product of the seven shifts has at most 7d roots.
This code checks the algebra and local conditions, not an analytic estimate.
"""

import argparse
from math import isqrt, prod


VERTICES = (0, 1, 3, 2, 4, 6, 8)
EDGES = ((0, 1, 0), (1, 2, 0), (2, 0, 0),
         (3, 4, 0), (4, 5, 0), (5, 6, 0), (6, 3, 1))
EXPECTED_EXPONENTS = (1, 4, 3, 6, 10, 14, 11)


def is_prime(n):
    return n >= 2 and all(n % p for p in range(2, isqrt(n) + 1))


def multiply(left, right):
    coefficients = [0] * (len(left) + len(right) - 1)
    for i, x in enumerate(left):
        for j, y in enumerate(right):
            coefficients[i + j] += x * y
    return coefficients


def evaluate(polynomial, x, modulus=None):
    value = 0
    for coefficient in reversed(polynomial):
        value = value * x + coefficient
        if modulus is not None:
            value %= modulus
    return value


def audit(t, degree):
    if t == 2 or not is_prime(t) or degree < 4 or degree % 2:
        raise ValueError('t must be an odd prime, and the degree even and at least four')
    exponents = tuple(VERTICES[u] + VERTICES[v] + color for u, v, color in EDGES)
    if exponents != EXPECTED_EXPONENTS:
        raise ValueError(f'expected exponents {EXPECTED_EXPONENTS}, got {exponents}')

    h = [210 * t * v for v in range(1, 8)]
    polynomials = []
    for i, (u, v, _) in enumerate(EDGES):
        q = [t ** exponents[i]]
        for _ in range(degree - 2):
            q = multiply(q, [1, t])
        q = multiply(multiply(q, [1 + h[u], t]), [1 + h[v], t])
        if len(q) != degree + 1 or q[-1] != t ** (EXPECTED_EXPONENTS[i] + degree):
            raise ValueError(f'shift {i + 1} has an incorrect degree or leading coefficient')
        polynomials.append(q)
    if len({q[-1] for q in polynomials}) != len(EDGES):
        raise ValueError('leading coefficients must be distinct')
    for ell in sorted({t} | {p for p in range(2, 7 * degree + 1) if is_prime(p)}):
        offsets = [[evaluate(q, r, ell) for q in polynomials] for r in range(ell)]
        for n in range(ell):
            admissible = any(n not in values for values in offsets)
            if admissible != (ell != t or n != 0):
                raise ValueError(f'incorrect admissibility at N={n} modulo {ell}')
    # For all m > max(h)^2, each constant square subtracted from the midpoint
    # square is smaller than the gap to the previous square. All offsets then
    # have the same ordering as their distinct exponents e (t >= 3).
    r = max(h) ** 2 // t + 1
    m = t * r + 1
    values = [evaluate(q, r) for q in polynomials]
    if len(set(values)) != 7 or m <= max(h) ** 2:
        raise ValueError('the test point must give seven distinct offsets past the cutoff')
    if any(isqrt(value) ** 2 == value for value in values):
        raise ValueError('the seven offsets must all be nonsquares')
    triangle, square = prod(values[:3]), prod(values[3:])
    if isqrt(triangle) ** 2 != triangle or t * isqrt(square // t) ** 2 != square:
        raise ValueError('the triangle and quadrilateral have incorrect square classes')
    height = max(max(q) for q in polynomials)
    # With nonnegative coefficients height <= max Q_i(1).
    bound = (2 ** (degree - 2)) * (1472 ** 2) * t ** (degree + 14)
    if height > bound:
        raise ValueError(f'coefficient height {height} exceeds {bound}')
    print(f't={t}, d={degree}, e={exponents}, coefficient height={height}, '
          f'local checks and squareclass checks passed')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--degree', default=12, type=int)
    parser.add_argument('--primes', default=[3, 5, 7], nargs='+', type=int)
    arguments = parser.parse_args()
    for t in arguments.primes:
        audit(t, arguments.degree)
