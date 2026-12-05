"""Rational certificates for ALTERNATE-RETURNS.md. Run with python3 -B."""

from fractions import Fraction as F
from itertools import compress, cycle

from silent_moves import FACTOR, walk


def next_opening(x):
    """First return from a halving, including the G branch at exactly 4/3."""
    return 9 * x / 8 if x < F(4, 3) else 3 * x / 4


def largest_gap_ratio(points, period):
    """On the log circle, 2^gap is a ratio. Include the gap across the cut."""
    points = sorted(points)
    following = points[1:] + [period * points[0]]
    return max(b / a for a, b in zip(points, following))


def ln_bounds(x):
    """Enclose ln(x) for 1 <= x <= 2 by a positive series and its geometric tail."""
    x = F(x)
    assert 1 <= x <= 2
    z = (x - 1) / (x + 1)
    terms = 12
    lower = 2 * sum(z**k / k for k in range(1, 2 * terms, 2))
    first_omitted = 2 * terms + 1
    tail = 2 * z**first_omitted / (first_omitted * (1 - z * z))
    return lower, lower + tail


def log2_bounds(ratio):
    low, high = ln_bounds(ratio)
    ln2_low, ln2_high = ln_bounds(F(2))
    return low / ln2_high, high / ln2_low


def certify_between(label, bounds, low, high):
    assert F(low) < bounds[0] <= bounds[1] < F(high), label
    print(f"{low} < {label} < {high} turns")


def check_calls(positions, carries):
    theta_low, theta_high = log2_bounds(FACTOR)
    certify_between("alternate step on the normalized opening circle",
                    (4 - 2 / theta_low, 4 - 2 / theta_high), "0.58097741729", "0.58097741730")
    # Coordinates and ordinals are verifier taps. The selector only flips on a report.
    openings = [x for x, half in zip(positions[1:], carries) if half]
    assert openings[0] == F(9, 8) and next_opening(F(4, 3)) == 1
    assert all(next_opening(a) == b for a, b in zip(openings, openings[1:]))

    for call_now in (True, False):
        chosen = list(compress(openings[:210], cycle((call_now, not call_now))))
        assert len(chosen) == 105
        last = 208 if call_now else 209  # Further reports since the witnessed opening.
        assert chosen[-1] == openings[last] and next_opening(chosen[-1]) == openings[last + 1]
        assert all(next_opening(next_opening(a)) == b for a, b in zip(chosen, chosen[1:]))
        gap = largest_gap_ratio(chosen, FACTOR)
        assert gap**100 < 2
        # Each H also covers the move from its silent mark. On the unit circle
        # a largest gap under 0.02 gives a covering radius under 0.01.
        covered = chosen + [FACTOR * x for x in chosen if x < F(4, 3)]
        assert largest_gap_ratio(covered, 2)**50 < 2
        if call_now:
            # An ordinary open interval missed by all of the first 104 calls.
            left, right = chosen[73], chosen[30]
            assert 1 < left < right < FACTOR and not any(left < x < right for x in chosen[:104])
            missed = right / left
            assert missed**100 > 2
            certify_between("missed width at 104 calls", log2_bounds(missed), "0.01051239", "0.01051240")
        certify_between(f"largest gap at 105 calls (call now = {call_now})",
                        log2_bounds(gap), "0.00602507", "0.00602508")
    print("Every width-0.01 target gets a call by report 209 and a close by report 210.")


def check_stability(positions):
    n = len(positions)  # Proof landmarks 0 through n-1. These are independent of the calls.
    assert n == 665 and positions[0] == 1
    gap = largest_gap_ratio(positions, 2)
    gap_low, gap_high = log2_bounds(gap)
    certify_between("G_665", (gap_low, gap_high), "0.00153775", "0.00153776")
    delta = epsilon = F(1, 10**6)
    allowance = (n - 1) * (4 * delta + 3 * epsilon)
    certify_between("G_665 + 664(4δ + 3ε)", (gap_low + allowance, gap_high + allowance),
                    "0.00618575", "0.00618576")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    positions, carries, _ = walk(FACTOR, 664)
    check_calls(positions, carries)
    check_stability(positions)
