"""Find disjoint square-center witnesses from the norm form and the two prime pairs.

Run with Python 3: python square_norm_witness.py --roots 32 50 128
The default cutoff is y=s. This finite search imposes no asymptotic box on b.
"""
import argparse
from math import isqrt, prod


def arithmetic_table(n):
    largest = [1] * (n + 1)
    primes = set()
    for q in range(2, n + 1):
        if largest[q] == 1:
            primes.add(q)
            for v in range(q, n + 1, q):
                largest[v] = q
    return primes, largest


def find_witness(s):
    if s <= 2 or s % 6 != 2:
        raise ValueError("Use s > 2 congruent to 2 modulo 6.")
    n = s * s
    primes, largest = arithmetic_table(n)
    def pair_parameters(a, b):
        out = []
        for u in range(1, n // max(a, b) + 1, 2):
            values = (a * u, b * u)
            labels = tuple(n - x for x in values)
            if all(p in primes for p in labels) and all(
                largest[x] <= s and isqrt(x) ** 2 != x for x in values
            ):
                out.append((u, labels))
        return out

    uv3 = pair_parameters(1, 3)
    left = pair_parameters(1, 9)
    right = pair_parameters(9, 3)
    for b in range(1, isqrt((n - 2) // 3) + 1, 6):
        norm_prime = n - 3 * b * b
        if norm_prime not in primes or largest[n - norm_prime] > s:
            continue
        for h, pair in uv3:
            odd = (norm_prime, *pair)
            if len(set(odd)) != 3:
                continue
            for u, first in left:
                if set(odd).intersection(first):
                    continue
                for v, last in right:
                    if len({1, 9, u, v}) != 4:
                        continue
                    even = (*first, *last)
                    if len(set(odd + even)) != 7:
                        continue
                    square = prod(n - p for p in odd)
                    colored = prod(n - p for p in even)
                    assert isqrt(square) ** 2 == square
                    assert 3 * isqrt(colored // 3) ** 2 == colored
                    assert all(largest[n - p] <= s for p in odd + even)
                    assert 2 * s - 1 not in primes
                    return dict(s=s, b=b, h=h, odd_labels=odd,
                                cycle=(1, u, 9, v), cycle_labels=even)
    return dict(s=s, witness=None)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--roots", type=int, nargs="+", default=[32, 50, 128])
    for root in parser.parse_args().roots:
        print(find_witness(root))
