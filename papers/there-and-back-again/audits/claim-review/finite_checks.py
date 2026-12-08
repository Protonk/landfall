"""Independent arithmetic for the examples in the review. Standard library only."""

from fractions import Fraction
from math import isqrt


def return_tag(opening):
    """A public return goes from one halving arrival to the next."""
    position = opening
    moves = 0
    while position < 2:
        position *= Fraction(3, 2)
        moves += 1
    assert moves in (1, 2)
    return "GH"[moves - 1], position / 2


def check_openings():
    parameter = Fraction(4, 3)
    word = []
    for expected in [1, Fraction(9, 8), Fraction(81, 64)]:
        tag, parameter = return_tag(parameter)
        assert parameter == expected
        word.append(tag)
    assert "".join(word) == "GHH"

    opening = Fraction(9, 8)
    starts = []
    for _ in range(105):
        starts.append(opening)
        tag, closing = return_tag(opening)
        if tag == "H":
            starts.append(opening * Fraction(3, 2))
        _, opening = return_tag(closing)
    ordered = sorted(set(starts))
    assert len(ordered) == 179
    cyclic = ordered[1:] + [2 * ordered[0]]
    max_ratio = max(b / a for a, b in zip(ordered, cyclic))
    # Radius = half the largest phase gap, so radius < 1/100 iff ratio^50 < 2.
    assert max_ratio**50 < 2
    print("4/3 gives GHH. The 105-call record has 179 starts and radius below 1/100.")


def convergents(numerator, denominator, count):
    previous, current = (1, 0), (0, 1)
    result = []
    for _ in range(count):
        digit, rest = divmod(denominator, numerator)
        previous, current = current, (
            digit * current[0] + previous[0],
            digit * current[1] + previous[1],
        )
        result.append(current)
        numerator, denominator = rest, numerator
    return result


def check_deadlines():
    digits = "".join(str(4 * j + 2) for j in range(100))[:100]
    numerator, scale = int(digits), 10**100
    lower = Fraction(numerator, scale)
    upper = Fraction(numerator + 1, scale)
    endpoints = convergents(numerator, scale, 10)
    assert endpoints == convergents(numerator + 1, scale, 10)
    (p8, q8), (p9, q9), (p10, q10) = endpoints[-3:]
    assert (p9, q9) == (12791, 49005)
    candidate = Fraction(p9, q9)
    assert p9 * q8 - p8 * q9 == p9 * q10 - p10 * q9 == 1
    p, n = p10 + p9, q10 + q9
    assert n == 21974984081914379426520868298129245937548421
    assert Fraction(p10, q10) < lower < upper < Fraction(p, n) < candidate
    for k in range(1, q9):
        assert k * numerator // scale == k * (numerator + 1) // scale == k * p9 // q9
    for bound in [numerator, numerator + 1]:
        assert q9 * bound // scale == p9 - 1
        assert n * bound // scale == p - 1
    assert q9 * candidate - (p9 - 1) == 1
    assert n * candidate - (p - 1) == Fraction(49006, 49005)
    print(f"Floor failure at {q9}. First strict separator denominator {n}.")


def check_flag_prices():
    for a in range(16):
        q = isqrt(a)
        r = a - q * q
        a0, a3 = bool(a & 1), bool(a & 8)
        r1, r2, q1 = bool(r & 2), bool(r & 4), bool(q & 2)
        gt = r2 or (not a3 and (r1 and a0))
        eq = not a0 and (not q1 or r1)
        assert (gt, eq) == (r > q, r == q)
        for digit in range(4):
            assert (gt or (eq and digit != 0)) == isqrt(4 * a + digit) % 2
    probes = [(isqrt(16 * a + 1), isqrt(16 * a + 4)) for a in range(4, 9)]
    assert probes == [(8, 8), (9, 9), (9, 10), (10, 10), (11, 11)]
    print("Alternative flags agree on all 16 accepted prefixes. Two probes give five rows.")


if __name__ == "__main__":
    check_openings()
    check_deadlines()
    check_flag_prices()
