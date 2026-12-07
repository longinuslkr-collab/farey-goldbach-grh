"""Reproduce the norm-anchored 3- and 5-cycle tests on eight square centres.

Run python square_cycle_witnesses.py. Uses the standard library only.
The cutoff is y=s, and all square complements and repeated labels are excluded.
The output counts usable anchors, with one example of each joint certificate.
"""

import argparse
import json
from math import isqrt, prod

from square_norm_witness import arithmetic_table


def cycle_labels(center, vertices, colors, t, label):
    if len(set(vertices)) != len(vertices):
        return None
    values = [
        label(t**j * a * b)
        for a, b, j in zip(vertices, vertices[1:] + vertices[:1], colors)
    ]
    if None in values or len(set(values)) != len(values):
        return None
    product = prod(center - p for p in values)
    color = sum(colors) % 2
    assert product == t**color * isqrt(product // t**color)**2
    return dict(vertices=vertices, labels=values)


def test_root(s, fixed_color=None):
    center = s * s
    primes, largest = arithmetic_table(center)
    t = fixed_color or min(p for p in primes if p > 2 and s % p)
    eligible = {
        center - p: p for p in primes if p > 2 and p < center
        and largest[center - p] <= s and isqrt(center - p)**2 != center - p
    }
    label = eligible.get
    params = sorted(eligible)
    even_left = [u for u in params if t*t*u in eligible and u not in (1, t*t)]
    even_right = [v for v in params if t*t*v in eligible and t*v in eligible
                  and v not in (1, t*t)]

    def paired_even(odd):
        used = set(odd["labels"])
        for u in even_left:
            if used.intersection((label(u), label(t*t*u))):
                continue
            for v in even_right:
                if used.intersection((label(t*v), label(t*t*v))):
                    continue
                witness = cycle_labels(center, [1, u, t*t, v], [0, 0, 0, 1], t, label)
                if witness:
                    assert used.isdisjoint(witness["labels"])
                    return witness
        return None

    norm_count = triangle_count = pentagon_count = 0
    triangle_pair = pentagon_pair = None
    for b in range(1, isqrt((center - 3) // t) + 1, 2):
        if t*b*b not in eligible:
            continue
        norm_count += 1
        triangle = next((w for v in range(1, (center - 3) // (t*b) + 1, 2)
                         if (w := cycle_labels(center, [b, t*b, v], [0]*3, t, label))), None)
        if triangle:
            triangle_count += 1
            if triangle_pair is None and (even := paired_even(triangle)):
                triangle_pair = [triangle, even]
        if b == 1:
            continue
        v_choices = [v for v in params if t*b*v in eligible and v not in (1, b, t*b)]
        w_choices = [w for w in params if b*w in eligible and w not in (1, b, t*b)]
        pentagon = next((cycle for v in v_choices for w in w_choices
                         if (cycle := cycle_labels(center, [b, t*b, v, 1, w],
                                                   [0]*5, t, label))), None)
        if pentagon:
            pentagon_count += 1
            if pentagon_pair is None and (even := paired_even(pentagon)):
                pentagon_pair = [pentagon, even]
    return dict(s=s, t=t, hard=(2*s-1 not in primes), norm_anchors=norm_count,
                triangle_anchors=triangle_count, pentagon_anchors=pentagon_count,
                triangle_and_even=triangle_pair, pentagon_and_even=pentagon_pair)


def verify_three_label_counterexample():
    s, t, b, u = 28, 3, 5, 11
    center = s * s
    primes, largest = arithmetic_table(center)
    complements = [t*b*b, u, t*u]
    assert 2*s - 1 not in primes and b > 0 and u % b
    assert all(center - m in primes and largest[m] <= s for m in complements)
    assert prod(complements) == (t*b*u)**2
    edges = []
    loops = []
    for m in complements:
        for color in (0, 1):
            if m % t**color:
                continue
            value = m // t**color
            for a in range(1, isqrt(value) + 1, 2):
                if value % a == 0:
                    c = value // a
                    if a == c:
                        loops.append((m, color, a))
                    else:
                        edges.append((m, color, a, c))
    one_side = {1, 3, 5}
    assert all((a in one_side) != (c in one_side) for _, _, a, c in edges)
    return dict(s=s, t=t, b=b, u=u, prime_labels=[center - m for m in complements],
                edges=edges, excluded_loops=loops, one_side=sorted(one_side))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--roots", type=int, nargs="+",
                        default=[32, 40, 50, 64, 100, 128, 160, 192])
    parser.add_argument("--fixed-color", type=int)
    parser.add_argument("--counterexample", action="store_true")
    args = parser.parse_args()
    if args.counterexample:
        print(json.dumps(verify_three_label_counterexample()))
        raise SystemExit(0)
    for root in args.roots:
        if root < 4 or root % 2:
            parser.error("The root must be an even integer at least 4")
        print(json.dumps(test_root(root, args.fixed_color)))
