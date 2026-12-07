"""Compute PD(1) smooth-band parity by a delay equation.

Requires SciPy. Run python pd_band_parity.py, or give --band ETA DELTA
multiple times. All logs in the band definition are normalized natural logs.
"""

import argparse
from bisect import bisect_left

from scipy.integrate import solve_ivp


def smooth_band_moment(eta, delta, z):
    """Return E[1(max V_i <= delta) z**#{eta <= V_i <= delta}]."""
    if not 0 < eta < delta <= 1:
        raise ValueError("Require 0 < eta < delta <= 1")
    if eta < 0.01:
        raise ValueError("This numerical implementation requires eta >= 0.01")
    knots = {1.0}
    for i in range(int(1 / eta) + 1):
        for j in range(int(1 / delta) + 1):
            knot = i * eta + j * delta
            if eta < knot < 1:
                knots.add(round(knot, 14))

    ends = [eta]
    segments = [lambda _: [1.0]]

    def previous(t):
        if t < -1e-13:
            return 0.0
        i = bisect_left(ends, t)
        if i == len(ends):
            assert t - ends[-1] < 1e-12
            i -= 1
        return float(segments[i](t)[0])

    for stop in sorted(knots):
        start = ends[-1]
        if stop <= start + 1e-13:
            continue

        def derivative(t, _):
            value = (z - 1) * previous(max(0.0, t - eta))
            if start >= delta - 1e-13:
                value -= z * previous(max(0.0, t - delta))
            return [value / t]

        current = solve_ivp(derivative, (start, stop), [previous(start)],
                            dense_output=True, rtol=5e-10, atol=2e-12)
        assert current.success
        ends.append(stop)
        segments.append(current.sol)
    return previous(1.0)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--band", nargs=2, type=float, action="append",
                        metavar=("ETA", "DELTA"))
    args = parser.parse_args()
    bands = args.band or [(0.65, 0.9), (0.51, 0.95), (0.4, 0.8),
                         (0.25, 0.99), (0.2, 0.99)]
    for eta, delta in bands:
        smooth = smooth_band_moment(eta, delta, 1)
        moment = smooth_band_moment(eta, delta, -1)
        even, odd = (smooth + moment) / 2, (smooth - moment) / 2
        print(f"eta={eta:g} delta={delta:g} smooth={smooth:.9f} "
              f"even={even:.9f} odd={odd:.9f} "
              f"chi_plus_positive_lower={max(0.0, even - 0.5):.9f} "
              f"all_positive_lower={max(0.0, even - 0.5, odd - 0.5):.9f}")


if __name__ == "__main__":
    main()
