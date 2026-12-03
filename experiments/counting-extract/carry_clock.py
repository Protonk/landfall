"""Equal strides on a multiplicative walk, checked against counted halvings.

Run from the repository root with Python 3.9+:

    python3 -B experiments/counting-extract/carry_clock.py

Eve multiplies a coordinate on [1, 2) by 3/2 and halves it when it leaves. The
positions and halvings are exact rationals and integers. No logarithm is used
to produce them. Floating point appears only in the final table of long-run
mean squares, which is labelled as such.
"""

import math
import sys
from fractions import Fraction as Q
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "benford-extract"))
from rational_fit import MidpointFit, Reading, native_word  # noqa: E402

FACTOR = Q(3, 2)
PINNED_FIRST = [7, 17, 53, 94, None, 17, None]  # recorded from the first exact run
PINNED_LATER = [359, 665]                       # 31/53 and 599/1024, same run


def walk(factor, ticks):
    """Positions, halvings and cumulative turns from multiply, compare, halve."""
    x, turns = Q(1), 0
    positions, carries, totals = [x], [], [0]
    for _ in range(ticks):
        x *= factor
        carry = int(x >= 2)
        if carry:
            x /= 2
        turns += carry
        positions.append(x)
        carries.append(carry)
        totals.append(turns)
    return positions, carries, totals


def bracket(totals, ticks):
    """Strides equal through `ticks` put the stride in this closed interval."""
    low = max(Q(totals[n], n) for n in range(1, ticks + 1))
    high = min(Q(totals[n] + 1, n) for n in range(1, ticks + 1))
    return low, high


def exposed(figure, totals):
    """First tick at which a marker advancing by `figure` leaves Eve's turn."""
    for n in range(1, len(totals)):
        if not 0 <= n * figure - totals[n] <= 1:
            return n
    return None


def strides(reading, positions, carries):
    return [reading(positions[k + 1]) - reading(positions[k]) + carries[k]
            for k in range(len(carries))]


def affine(x):
    return x - 1


def installed_reading(fit, x):
    """Rooted reading of the midpoint-fit installation at a native address."""
    return fit.move(fit.root, x - 1).reading.minus(fit.root.reading)


def turn(scale):
    return Reading(Q(2) ** scale, scale)


def plus(a, b):
    scale = math.lcm(a.scale, b.scale)
    return Reading(a.at_scale(scale) * b.at_scale(scale), scale)


def main():
    positions, carries, totals = walk(FACTOR, 100)

    # The count agrees with exact comparisons of powers.
    for n, turns in enumerate(totals):
        assert Q(2) ** turns <= FACTOR ** n < Q(2) ** (turns + 1)
        assert positions[n] * 2 ** turns == FACTOR ** n
    assert [positions[k] for k in range(5)] == [1, Q(3, 2), Q(9, 8), Q(27, 16), Q(81, 64)]
    assert carries[:12] == [0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 1]
    assert totals[5] == 2 and totals[12] == 7 and totals[53] == 31
    print("positions x_0..x_4:", ", ".join(str(positions[k]) for k in range(5)))
    print("halvings at ticks 0..11:", "".join(str(c) for c in carries[:12]))

    # The walk never returns to the root: an odd numerator stays above one.
    assert all(positions[n].numerator % 2 == 1 and positions[n] != 1 for n in range(1, 101))

    print("\nstride bracket after N equal strides")
    expected = {12: (Q(7, 12), Q(3, 5)), 53: (Q(31, 53), Q(24, 41))}
    for ticks in (1, 2, 5, 12, 41, 53, 100):
        low, high = bracket(totals, ticks)
        assert low < high
        if ticks in expected:
            assert (low, high) == expected[ticks]
        print("  N=%3d  %s <= stride <= %s   width %.6f" % (ticks, low, high, float(high - low)))

    print("\nfirst tick at which a constant figure is exposed (within 100 ticks)")
    figures = [Q(1, 2), Q(3, 5), Q(7, 12), Q(24, 41), Q(31, 53), Q(19, 32), Q(599, 1024)]
    first = {figure: exposed(figure, totals) for figure in figures}
    for figure in figures:
        print("  %-9s %s" % (figure, first[figure] if first[figure] else "survives 100 ticks"))
    assert [first[figure] for figure in figures] == PINNED_FIRST
    long_totals = walk(FACTOR, 2000)[2]
    later = [exposed(Q(31, 53), long_totals), exposed(Q(599, 1024), long_totals)]
    print("  31/53 is exposed at tick %s and 599/1024 at tick %s" % tuple(later))
    assert later == PINNED_LATER

    # The affine reading, exactly.
    affine_strides = strides(affine, positions, carries)
    assert affine_strides[:4] == [Q(1, 2), Q(5, 8), Q(9, 16), Q(37, 64)]
    print("\naffine reading, first strides:", ", ".join(str(s) for s in affine_strides[:4]))

    # A finite window does not rank readings by the sum of squares.
    four = sum(s * s for s in affine_strides[:4])
    assert four == Q(5289, 4096) and float(four) < 4 * math.log2(1.5) ** 2 - 0.07
    print("affine sum of squares over four ticks: %s, below the logarithm's %.6f"
          % (four, 4 * math.log2(1.5) ** 2))

    # The reflected reading G = 2(x - 1) - log2 x has stride 2 * affine - log2(3/2).
    # Its first two strides therefore differ by twice the affine difference.
    assert 2 * (affine_strides[1] - affine_strides[0]) == Q(1, 4)
    print("reflected reading, second stride minus first: 1/4")

    # The midpoint-fit installation with one split at 3/2, read at native addresses.
    fit = MidpointFit([1, Q(3, 2), 2])
    at = [installed_reading(fit, positions[k]) for k in range(3)]
    assert (at[0].power, at[0].scale) == (1, 4)
    assert at[1].at_scale(4) == Q(81, 16) and at[2].at_scale(4) == Q(3, 2)
    first_stride = at[1].minus(at[0])
    second_stride = plus(at[2].minus(at[1]), turn(4))
    assert first_stride.at_scale(4) == Q(81, 16)
    assert second_stride.at_scale(4) == Q(128, 27)
    witness = first_stride.minus(second_stride)
    assert (witness.at_scale(4), witness.scale) == (Q(2187, 2048), 4)
    print("midpoint-fit installation: first stride (81/16 @ 4), second (128/27 @ 4),")
    print("  difference (2187/2048 @ 4), about %.6f turn" % (math.log2(2187 / 2048) / 4))

    # The same comparison in release form: two copies of the piece on input 1
    # against one turn and the piece from the root to 9/8.
    doubled = plus(first_stride, first_stride)
    assert doubled.minus(plus(turn(4), at[2])).at_scale(4) == Q(2187, 2048)

    # A release tied away from the root. Arm the gate only after the first bit.
    # On input 11 the tie is at 3/2 and the reference squares 7/6.
    tied = fit.move(fit.root, Q(1, 2))
    last = fit.native_tick(tied, 1, "1")
    assert (tied.x, last.x) == (Q(3, 2), Q(7, 4))
    piece = last.reading.minus(tied.reading)
    assert piece.at_scale(4) == Q(16, 9)
    assert piece.word(3) == native_word(Q(7, 6), 3) == "001"
    assert Reading(Q(2), 4).word(3) == "010"   # the uncorrected piece 1/4
    print("release tied at 3/2: chord piece (16/9 @ 4) reads 001 like the reference,")
    print("  the uncorrected piece 1/4 reads 010")

    # Long-run mean squares. Floating point, positions from the fractional parts.
    lam = math.log2(1.5)
    ticks = 200000
    chord = lambda x: 2 * lam * (x - 1) if x <= 1.5 else lam + 2 * (1 - lam) * (x - 1.5)
    clocks = [("logarithm", math.log2), ("affine", lambda x: x - 1),
              ("chord through 3/2", chord),
              ("reflected", lambda x: 2 * (x - 1) - math.log2(x))]
    print("\nlong-run mean square of strides over %d ticks (floating point)" % ticks)
    print("  square of the halving rate: %.6f" % lam ** 2)
    results = {}
    for name, clock in clocks:
        total = 0.0
        for k in range(ticks):
            t = (k * lam) % 1.0
            x = 2.0 ** t
            y = x * 1.5
            carry = y >= 2.0
            if carry:
                y /= 2.0
            total += (clock(y) - clock(x) + carry) ** 2
        results[name] = total / ticks
        print("  %-18s %.6f   excess %.6f" % (name, results[name], results[name] - lam ** 2))
    closed_form = lam - 1 / (6 * math.log(2))
    assert abs(results["logarithm"] - lam ** 2) < 1e-9
    assert abs(results["affine"] - closed_form) < 1e-4
    assert abs((results["reflected"] - lam ** 2) - 4 * (closed_form - lam ** 2)) < 4e-4
    assert results["chord through 3/2"] > lam ** 2 + 1e-4
    print("  affine closed form log2(3/2) - 1/(6 ln 2) = %.6f" % closed_form)
    print("\nALL EXACT ASSERTIONS PASSED")


if __name__ == "__main__":
    main()
