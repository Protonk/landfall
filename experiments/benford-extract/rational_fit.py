"""A rational midpoint fit and its first releases. Run with Python 3.9+."""

from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import product
from math import lcm


@dataclass(frozen=True)
class Reading:
    """The stored rational equals 2 raised to (scale times the lifted reading)."""

    power: Q
    scale: int

    def at_scale(self, scale):
        assert scale % self.scale == 0
        return self.power ** (scale // self.scale)

    def advance(self, ratio, share):
        scale = lcm(self.scale, share.denominator)
        exponent = share.numerator * (scale // share.denominator)
        return Reading(self.at_scale(scale) * ratio**exponent, scale)

    def minus(self, tied):
        scale = lcm(self.scale, tied.scale)
        return Reading(self.at_scale(scale) / tied.at_scale(scale), scale)

    def lifted_cell(self, depth):
        """The signed index floor(2**depth * reading), including whole turns."""
        value = self.power ** (1 << depth)
        e = value.numerator.bit_length() - value.denominator.bit_length()
        if value < Q(2)**e:
            e -= 1
        return e // self.scale

    def word(self, horizon):
        """Locate the phase in a half-open binary cell by integer comparisons."""
        if horizon == 0:
            return ""
        index = self.lifted_cell(horizon) % (1 << horizon)
        return format(index, f"0{horizon}b")


@dataclass(frozen=True)
class Cursor:
    x: Q
    reading: Reading


class MidpointFit:
    def __init__(self, vertices):
        vertices = [Q(x) for x in vertices]
        self.cells = list(zip(vertices, vertices[1:]))
        assert vertices[0] == 1 and vertices[-1] == 2
        assert all(a < b for a, b in self.cells)
        bias_factor = max((a + b)**2 / (4*a*b) for a, b in self.cells)
        self.root = Cursor(Q(1), Reading(bias_factor, 4))

    def move(self, cursor, distance):
        end = cursor.x + distance
        assert cursor.x <= end <= 2
        reading = cursor.reading
        for a, b in self.cells:
            start, stop = max(a, cursor.x), min(b, end)
            if start < stop:
                reading = reading.advance(b/a, (stop - start)/(b - a))
        return Cursor(end, reading)

    def native_tick(self, cursor, layer, bit):
        return self.move(cursor, Q(int(bit), 2**(layer + 1)))


def probe_scan(fit, verbose=False):
    """Retain the entry for four labelled trials. Continue from the actual 11 exit."""
    entry = fit.root
    visited = {entry.x: entry}
    bound = entry.reading.power
    worst_factor = Q(1)
    for a, b in fit.cells:
        assert entry.x == a
        half = (b-a)/2
        final = {}
        for bits in ("00", "01", "10", "11"):
            first = fit.move(entry, int(bits[0]) * half)
            last = fit.move(first, int(bits[1]) * half)
            raw = last.reading.at_scale(4)
            error = raw / last.x**4              # verifier only
            worst_factor = max(worst_factor, error, 1/error)
            if verbose:
                print(f"[{a}, {b}] {bits}  R: {entry.reading.power} -> "
                      f"{first.reading.power} -> {raw}  x={last.x}  R/x^4={error}")
            assert last == visited.setdefault(last.x, last)
            final[bits] = last
        assert final["00"] == entry and final["01"] == final["10"]
        assert final["01"].reading.power**2 == entry.reading.power * final["11"].reading.power
        entry = final["11"]
        assert entry.reading.minus(fit.root.reading).at_scale(4) == b**4
    assert worst_factor == bound
    return visited


@dataclass(frozen=True)
class Release:
    first: Cursor
    last: Cursor
    horizon: int

    def measured(self):
        return self.last.reading.minus(self.first.reading)


def first_release(fit, bits, horizon):
    cursor = fit.root
    for layer, bit in enumerate(bits):
        tied = cursor if layer < 2 else None       # offer before the input
        cursor = fit.native_tick(cursor, layer, bit)
        if bit == "1" and tied is not None:
            return Release(tied, cursor, horizon)
    return None


def native_word(ratio, horizon):
    """Independent reference, from the physical endpoints in the test harness."""
    assert 1 <= ratio < 2
    bits = []
    for _ in range(horizon):
        ratio *= ratio
        carry = ratio >= 2
        bits.append("1" if carry else "0")
        if carry:
            ratio /= 2
    return "".join(bits)


def reflected_reading(cursor):
    """A second readout of the same state, with the additive correction negated."""
    affine = 2 * (cursor.x - 1)
    scale = lcm(cursor.reading.scale, affine.denominator)
    exponent = affine.numerator * (scale // affine.denominator)
    return Reading(Q(2)**exponent / cursor.reading.at_scale(scale), scale)


def orientation_control(fit):
    release = first_release(fit, "1", 1)
    measured = release.measured().word(1)
    reflected = reflected_reading(release.last).minus(reflected_reading(release.first)).word(1)
    ratio = release.last.x / release.first.x
    carry = int(ratio**2 >= 2)
    assert (measured, reflected, carry) == ("1", "0", 1)
    print(f"input=1  first fitted bit={measured}  reflected bit={reflected}  "
          f"carry of ({ratio})^2={carry}")


def release_trials(fit, visited):
    for horizon in range(1, 5):
        for bits in ("1", "01"):
            release = first_release(fit, bits, horizon)
            assert release.first == fit.root and release.last == visited[release.last.x]
            word = release.measured().word(release.horizon)
            native = native_word(release.last.x / release.first.x, horizon)
            assert (word == native) == (bits == "1" or horizon <= 3)
            print(f"h={horizon}  input={bits:2}  tied={release.first.reading.power}  "
                  f"last={release.last.reading.power}  measured={word}  native={native}")
    assert first_release(fit, "00111", 3) is None
    # The boundary touching the upper edge of the right word is excluded.
    assert native_word(Q(5, 4), 4) == "0101" and native_word(Q(3, 2), 4) == "1001"
    mid, right = int("0101", 2), int("1001", 2)
    assert 2*mid == right + 1 and 2*(mid + 1) < 16


def check_native_names(fit):
    seen = {}
    count = 0
    for depth in range(6):
        for bits in product("01", repeat=depth):
            cursor = fit.root
            for layer, bit in enumerate(bits):
                cursor = fit.native_tick(cursor, layer, bit)
            # Readings with different denominators are equal iff their quotient encodes zero.
            previous = seen.setdefault(cursor.x, cursor.reading)
            assert cursor.reading.minus(previous).power == 1
            assert fit.native_tick(cursor, depth, "0") == cursor
            count += 1
    print(f"{count} native names through depth 5, {len(seen)} coordinates")


def main():
    coarse = MidpointFit([Q(1), Q(3, 2), Q(2)])
    visited = probe_scan(coarse, verbose=True)
    release_trials(coarse, visited)
    orientation_control(coarse)
    check_native_names(coarse)

    refined = MidpointFit([Q(1), Q(5, 4), Q(3, 2), Q(7, 4), Q(2)])
    refined_visits = probe_scan(refined)
    x = Q(5, 4)
    before = visited[x].reading.minus(coarse.root.reading)
    after = refined_visits[x].reading.minus(refined.root.reading)
    assert before.power == Q(9, 4) and after.power == Q(625, 256)
    assert before.at_scale(4) / x**4 == 1 / coarse.root.reading.power**2
    assert after.minus(before).at_scale(4) == Q(25, 24)**2
    print(f"at {x} after subtracting each actual root: coarse R={before.power}, "
          f"refined R={after.power}, quotient={after.minus(before).power}")
    refined_release = first_release(refined, "01", 4)
    assert refined_release.measured() == after
    assert before.word(3) == after.word(3) == "010"
    assert (before.word(4), after.word(4), native_word(x, 4)) == ("0100", "0101", "0101")
    print("refined 01 preserves 010 and releases 0101 at four pulses")


if __name__ == "__main__":
    main()
