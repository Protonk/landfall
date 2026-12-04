"""Bound the Stieltjes integral by summing over the mediant cells directly."""

from collections import defaultdict
from fractions import Fraction
import sys


SCALE = 2**80
TERMS = 30


def ceiling(numerator, denominator):
    return -(-numerator // denominator)


def log_interval(numerator, denominator):
    """Integer bounds for SCALE * ln(numerator/denominator) when the ratio is in [1, 2]."""
    assert denominator <= numerator <= 2 * denominator and denominator > 0
    a, b = numerator - denominator, numerator + denominator
    low = SCALE * a // b
    high = ceiling(SCALE * a, b)
    a2, b2 = a * a, b * b
    lower_sum = upper_sum = 0
    for j in range(1, 2 * TERMS, 2):
        # low and high enclose SCALE * (a/b)^j.
        lower_sum += low // j
        upper_sum += ceiling(high, j)
        low = low * a2 // b2
        high = ceiling(high * a2, b2)
    # The tail of 2 * sum z^j/j over odd j starting at J is at most
    # 2*z^J / (J*(1-z^2)). Here z <= 1/3, so one unit at this scale covers it.
    j = 2 * TERMS + 1
    assert 9 * SCALE <= 4 * j * 3**j
    return 2 * lower_sum, 2 * upper_sum + 1


def direct_bracket(depth):
    if depth < 0:
        raise ValueError("depth must be nonnegative")
    # Each left endpoint contributes log2(a+b) - log2(b).
    counts = defaultdict(int)

    def visit(a, b, c, d, remaining):
        if remaining == 0:
            counts[a + b] += 1
            counts[b] -= 1
            return
        p, q = a + c, b + d
        visit(a, b, p, q, remaining - 1)
        visit(p, q, c, d, remaining - 1)

    visit(0, 1, 1, 1, depth)
    ln2_low, ln2_high = log_interval(2, 1)
    low = high = 0
    for value, count in counts.items():
        if count == 0:
            continue
        exponent = value.bit_length() - 1
        lo, hi = log_interval(value, 2**exponent)
        left = exponent * SCALE + SCALE * lo // ln2_high
        right = exponent * SCALE + ceiling(SCALE * hi, ln2_low)
        low += count * (left if count > 0 else right)
        high += count * (right if count > 0 else left)
    # The right-endpoint sum exceeds the left-endpoint sum by log2(2) - log2(1) = 1.
    denominator = SCALE * 2**depth
    return Fraction(low, denominator), Fraction(high + SCALE, denominator)


if __name__ == "__main__":
    depth = int(sys.argv[1]) if len(sys.argv) > 1 else 26
    low, high = direct_bracket(depth)
    print(f"Depth {depth}: {low} <= I <= {high}")
    if depth == 26:
        published_low = Fraction("0.571613894029")
        published_high = Fraction("0.571613908931")
        assert published_low <= low <= high <= published_high
        print("Both depth-26 decimal bounds verified.")
