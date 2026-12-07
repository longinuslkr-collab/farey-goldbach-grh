"""Compute the first smoothness cutoff for each of two augmented square classes."""

from itertools import groupby
from math import isqrt, prod


def prime_factors(n):
    factors = []
    for d in range(2, isqrt(n) + 1):
        while n % d == 0:
            factors.append(d)
            n //= d
        if n == 1:
            break
    if n > 1:
        factors.append(n)
    return factors


def reduce_vector(value, witness, pivots):
    while value:
        pivot = pivots.get(value.bit_length())
        if pivot is None:
            break
        value ^= pivot[0]
        witness ^= pivot[1]
    return value, witness


def thresholds(n):
    primes = [p for p in range(2, n) if prime_factors(p) == [p]]
    index = {q: i + 1 for i, q in enumerate(primes)}
    t = next(q for q in primes if n % q != 0)
    columns = []
    for i, p in enumerate(primes):
        factors = prime_factors(n - p)
        value = 1  # Bit 0 records cardinality parity.
        for q in factors:
            value ^= 1 << index[q]
        columns.append((max(factors, default=1), value, 1 << i))
    targets = {'O': 1, 'E': 1 << index[t]}
    pivots = {}
    answers = {}
    for y, group in groupby(sorted(columns), key=lambda col: col[0]):
        for _, value, witness in group:
            value, witness = reduce_vector(value, witness, pivots)
            if value:
                pivots[value.bit_length()] = value, witness
        for key, target in targets.items():
            if key in answers:
                continue
            value, witness = reduce_vector(target, 0, pivots)
            if value:
                continue
            labels = [p for i, p in enumerate(primes) if witness & (1 << i)]
            product = prod(n - p for p in labels)
            factor = 1 if key == 'O' else t
            assert len(labels) % 2 == (key == 'O')
            assert factor * isqrt(product // factor) ** 2 == product
            answers[key] = y, labels
        if answers.keys() == targets.keys():
            break
    tenth = [p for col, p in zip(columns, primes) if col[0] ** 10 <= n]
    return t, answers, tenth


if __name__ == '__main__':
    for n in [1024, 2026, 3000, 5000, 10000]:
        t, answers, tenth = thresholds(n)
        print(f'N={n}, t={t}, {answers}, labels at delta=1/10: {tenth}')
