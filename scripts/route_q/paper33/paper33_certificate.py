"""Run the exact arithmetic certificate for the common-root pairing theorem.

The four-factor upper sum uses JavaScript BigInt. The remaining calculations
use Python standard-library fractions. All displayed decimals are rounded
outwards, and all comparisons use exact rationals.
"""

import json
import subprocess
from fractions import Fraction as F
from pathlib import Path


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def log_interval(x, terms=32):
    """Bound log(x) using the atanh series and its geometric tail."""
    require(x > 0, "a logarithm argument must be positive")
    u = (x - 1) / (x + 1)
    square = u * u
    power = u
    total = F(0)
    for j in range(terms):
        total += 2 * power / (2 * j + 1)
        power *= square
    tail = 2 * abs(power) / ((2 * terms + 1) * (1 - square))
    return total - tail, total + tail


def grid_counts():
    script = Path(__file__).with_name("paper33_exact_grid.js")
    result = subprocess.check_output(["node", str(script)], text=True)
    data = {key: int(value) for key, value in json.loads(result).items()}
    identifiers = tuple(data[key] for key in ("Q", "y", "v", "sCap", "scale"))
    require(identifiers == (4000, 13775, 55000, 23847, 10**14),
            "the grid parameters do not match the theorem")
    return data


def five_factor_upper(tau, y_max, v):
    """Integrate the simplex bound, splitting at both changes of formula."""
    first, switch, last = tau / v, y_max / v, y_max / 5
    breakpoints = (first, F(1, 4), switch, last)
    require(first > F(2, 9) and first < F(1, 4) < switch < last < F(2, 7),
            "the fifth-prime completion bound uses different breakpoints")

    def rational_primitive(a):
        r = y_max / a
        return -r**3 / 3 + 15 * r**2 / 2 - 75 * r

    total = F(0)
    for left, right, completions in zip(breakpoints, breakpoints[1:], (4, 3, 3)):
        low, high = log_interval(right / left)
        if right <= switch:
            integral_upper = (v - 5)**3 * high
        else:
            integral_upper = (rational_primitive(right) - rational_primitive(left)
                              - 125 * low)
        total += completions * integral_upper / 576
    return total


def certificate(data):
    tau, top = F("1.27"), F("1.316")
    y_max, v, s_cap = (F(data[key], 10000) for key in ("y", "v", "sCap"))
    pair_upper = F(data["pairUnits"], 4 * data["scale"])
    triple_upper = F(data["tripleUnits"], 4 * data["scale"])
    four_upper = pair_upper + triple_upper
    offset = F(".7502")
    A, B = v - 1, v * offset
    g_low, g_high = (bound / top for bound in log_interval(A - B / top))

    # R(y) increases and yR'(y) decreases, so their comparison at y_max
    # proves monotonicity of R(y)/y on the full exponent interval.
    require(B / (A * y_max - B) > log_interval(A - B / y_max)[1],
            "the monotonicity check failed")
    require(log_interval(A - B / tau)[0] > 0,
            "the sieve parameter must exceed two")
    require(y_max * g_high < log_interval(s_cap - 1)[0],
            "the outward cap on the sieve parameter is too small")

    f6_lower = F(".555") * (
        F(1, 3) + log_interval(F(3, 2))[0] + 6 * log_interval(F(9, 10))[0]
    )
    require(log_interval(F(2))[0] > F(".6925"),
            "the elementary Buchstab comparison failed")
    require(log_interval(F(3, 2))[0] > F(".3875"),
            "the endpoint comparison at five halves failed")
    bottom_upper = F(".715545") - f6_lower
    tail_lower = 1 - bottom_upper - 2 * (top**2 - F("1.25")**2)
    require(f6_lower > F(".0591826178") and bottom_upper < F(".656362383"),
            "the sharpened source coefficient failed")
    require(tail_lower > 0, "the source tail at the top exponent must be positive")

    def primitive(alpha):
        linear = A * alpha - B
        low1, high1 = log_interval(linear)
        low2, high2 = log_interval(alpha)
        return (linear / A * (low1 - 1) - alpha * (high2 - 1),
                linear / A * (high1 - 1) - alpha * (low2 - 1))

    integral_lower = primitive(top)[0] - primitive(tau)[1]
    source_lower = (g_low * tail_lower + 4 * integral_lower) / 4
    five_upper = five_factor_upper(tau, y_max, v)
    surplus = source_lower - four_upper - five_upper
    require(source_lower > F(".0126470406"), "the source bound failed")
    require(five_upper < F(".0000852122"), "the five-factor bound failed")
    require(surplus > 0, "deletion exhausted the root-class capacity")

    b = (y_max - F("1.0001")) / (y_max - offset)

    def eta(y):
        return 4 - y / (b * (y - offset)) - F(".0001")

    s = 1 / (b * (1 - eta(y_max)))
    require(2 < s < 3 and (y_max - offset) / s > F(".23"),
            "the local sieve parameters are outside their stated range")
    slope = 1 / b - 1
    l1, u1 = log_interval(b * s)
    l2, u2 = log_interval((1 - b) / (1 - 1 / s))
    i_low, i_high = l1 + slope * l2, u1 + slope * u2
    require(i_low > 0, "the Richert integral must be positive")
    l_low, l_high = log_interval(s - 1)
    G_low = l_low - i_high / eta(y_max)
    G_high = l_high - i_low / eta(y_max)
    require(G_low > F(".0147667785"), "the local positive constant failed")
    require(l_low - i_high / eta(F(2)) > 2 * G_high / y_max,
            "the concavity endpoint comparison failed")
    require(G_high / y_max < g_low,
            "the upper Richert endpoint must lie below the lower source coefficient")

    matching = G_low * surplus / (6 * y_max * g_high + 4 * G_low)
    require(matching > F("0.00000175735"), "the optimized matching certificate failed")
    return (
        ("F6 lower", f6_lower, False),
        ("source bottom upper", bottom_upper, True),
        ("source lower", source_lower, False),
        ("four-factor pair upper", pair_upper, True),
        ("four-factor triple upper", triple_upper, True),
        ("four upper", four_upper, True),
        ("five upper", five_upper, True),
        ("surplus lower", surplus, False),
        ("Richert G lower", G_low, False),
        ("matching lower", matching, False),
    )


def decimal_bound(value, upward, places=16):
    scaled = value * 10**places
    numerator, denominator = scaled.numerator, scaled.denominator
    units = -(-numerator // denominator) if upward else numerator // denominator
    sign = "-" if units < 0 else ""
    integer, fractional = divmod(abs(units), 10**places)
    return f"{sign}{integer}.{fractional:0{places}d}"


def check_decimal_bounds():
    for value, upward, expected in (
        (F(-1, 10), False, "-0.1"),
        (F(-1, 10), True, "-0.1"),
        (F(-1, 20), False, "-0.1"),
        (F(-1, 20), True, "0.0"),
    ):
        require(decimal_bound(value, upward, 1) == expected,
                "signed decimal rounding failed")


def main():
    check_decimal_bounds()
    data = grid_counts()
    for label, key in (
        ("pair boxes", "pairBoxes"), ("triple boxes", "tripleBoxes"),
        ("pair units", "pairUnits"), ("triple units", "tripleUnits"),
        ("mass scale", "scale"),
    ):
        print(f"{label} = {data[key]}")
    for label, value, upward in certificate(data):
        print(f"{label} = {decimal_bound(value, upward)}")
    print("Exact comparison: matching lower > 1.75e-6.")


if __name__ == "__main__":
    main()
