"""Exact traces for CHASE-WITNESSES.md. Run with Python 3, without -O."""

from fractions import Fraction as F
from math import floor, isqrt
from pathlib import Path
import sys

experiments = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(experiments / "counting-extract"), str(experiments / "benford-extract")]
from carry_clock import exposed, walk
from rational_fit import Reading


def binade(value):
    """Return k, r with value = 2**k * r and 1 <= r < 2."""
    k = Reading(value, 1).lifted_cell(0)
    return k, value / F(2) ** k


def reading(x, precision, offset):
    scale = 2**precision
    k, r = binade(x**scale)
    return (k + offset(r)) / scale


def affine(r):
    return r - 1


def recover_native(mark, precision):
    scaled = 2**precision * mark
    k = floor(scaled)
    power = F(2) ** k * (1 + scaled - k)
    a, b = power.as_integer_ratio()
    for _ in range(precision):
        root_a, root_b = isqrt(a), isqrt(b)
        if root_a**2 != a or root_b**2 != b:
            raise ValueError("mark has no rational preimage at this precision")
        a, b = root_a, root_b
    return F(a, b)


def prefixes(bits):
    x = F(1)
    yield x
    for n, bit in enumerate(bits, 1):
        x += F(int(bit), 2**n)
        yield x


def one_bit_record(points, offset):
    """At each arrival include the point and every earlier occurrence, in order."""
    placed = [reading(x, 1, offset) for x in points]
    return [(floor(2 * q), tuple(floor(2 * (q - u)) for u in placed[:i]))
            for i, q in enumerate(placed)]


def check_recovery():
    for precision in range(1, 6):
        for depth in range(9):
            for j in range(2**depth):
                x = 1 + F(j, 2**depth)
                recovered = recover_native(reading(x, precision, affine), precision)
                assert (recovered - 1) * 2**depth == j
    a, b = list(prefixes("010")), list(prefixes("011"))
    assert one_bit_record(a, affine) == one_bit_record(b, affine)
    assert [reading(path[-1], 1, affine) for path in (a, b)] == [F(9, 32), F(57, 128)]
    assert [one_bit_record(prefixes(bits), affine)[-1][0]
            for bits in ("0101", "0111")] == [0, 1]
    assert list(prefixes("01100"))[-1] == b[-1]
    assert [one_bit_record(prefixes(bits), affine)[-1][0]
            for bits in ("0111", "011001")] == [1, 0]
    assert 64 * reading(F(3, 2), 1, affine) == 36 and F(3, 2)**64 > 2**37
    print("Recovered all addresses through depth 8 at precisions 1 through 5.")
    print("010 and 011 give the same previous words. Their marks are 9/32 and 57/128, "
          "and the next 1 gives point words 0 and 1.")


# The fixed two-tick installation and a rival with the same calibration.
A = F(9, 8)
D = A**3 * (A - 1)
PIECE = (1 + D) / 2
JOIN = F(7463, 4096)


def guarded_offset(r):
    for j in range(4):
        if r <= A ** (j + 1):
            return j * D + A ** (3 - j) * (r - A**j)
    if r <= JOIN:
        return 4 * D + (r - A**4) / 2
    return affine(r)


def rival_offset(r):
    bump = max(F(0), F(1, 64) - abs(r - A**2)) / 2
    return guarded_offset(r) + bump


def native_offset(r):
    """Install a dyadic change between the two successive ones on 0011."""
    s = r - 1
    bump = max(0, min(s - F(68, 256), F(31, 256), (F(167, 256) - s) / 2))
    return s + bump


def check_words():
    # Compare each ordered pair directly to the independent rational-power oracle.
    grid = [1 + F(j, 128) for j in range(128)]
    for offset in (affine, native_offset, guarded_offset, rival_offset):
        marks = [reading(x, 1, offset) for x in grid]
        for x, held in zip(grid, marks):
            for y, arrival in zip(grid, marks):
                cell = floor(2 * (arrival - held))
                assert F(2) ** cell <= (y / x) ** 2 < F(2) ** (cell + 1)
    path = list(prefixes("0011"))
    first = reading(path[-2], 1, affine)
    assert reading(path[-2], 1, native_offset) == first == F(17, 128)
    assert reading(path[-1], 1, native_offset) == 2 * first == F(17, 64)
    assert reading(path[-1], 1, affine) == F(105, 512)
    assert one_bit_record(path, native_offset) == one_bit_record(path, affine)
    print("On 0011 the copied peg is 136/512. The two arrivals are 136/512 and 105/512.")


def check_walk():
    positions, _, turns = walk(F(3, 2), 302)
    q = [reading(x, 1, guarded_offset) for x in positions]
    other = [reading(x, 1, rival_offset) for x in positions]
    lifts = [v + c for v, c in zip(q, turns)]
    rival_lifts = [v + c for v, c in zip(other, turns)]
    assert q[:3] == [0, PIECE, D]
    assert other[:3] == [0, PIECE, D + F(1, 256)]
    assert PIECE == F(4825, 8192) > F(10, 17) and 3**17 < 2**27
    assert reading(F(5, 4), 1, guarded_offset) == reading(F(5, 4), 1, rival_offset) == F(2755, 8192)
    for x in (F(3, 2), F(5, 4)):
        k, _ = binade(x**8)
        assert floor(8 * reading(x, 1, guarded_offset)) == k

    starts = [n for n in range(2, 301) if turns[n] - turns[n - 2] == 2]
    assert starts == [n for n in range(2, 301) if positions[n] < A]
    assert starts
    for n in starts:
        assert [lifts[n + j] - lifts[n] for j in (1, 2)] == [PIECE, 2 * PIECE]
    # Report the first later gate exposing the rival, plus two stronger failures.
    first_rival = next((n, j) for n in starts for j in (1, 2)
                       if rival_lifts[n + j] - rival_lifts[n] != j * PIECE)
    first_stride = next(n for n in range(1, len(q)) if lifts[n] - lifts[n - 1] != PIECE)
    first_outside = exposed(PIECE, turns)
    deadlines = [n + j for n in starts for j in (1, 2)]
    first_root_miss = min(n for n in deadlines if lifts[n] != n * PIECE)
    impossible_deadline = min(n for n in deadlines if not 0 <= n * PIECE - turns[n] <= 1)
    assert starts[:3] == [7, 12, 19] and len(starts) == 50
    assert first_rival == (48, 1)
    assert first_stride == 5 and lifts[5] - lifts[4] == F(72097, 131072)
    assert first_outside == 17 and 17 * PIECE - turns[17] == F(8297, 8192)
    assert first_root_miss == 8
    assert impossible_deadline == 85 and 85 * PIECE - turns[85] == F(8717, 8192)
    print(f"The first gates open at {starts[:6]}. There are {len(starts)} through tick 300.")
    n, j = first_rival
    print(f"The rival first misses copy {j} from gate {n}, at arrival {n + j}.")
    print(f"The first unequal stride is at tick {first_stride}, with length {lifts[first_stride] - lifts[first_stride - 1]}.")
    print(f"Counting every tick forces {first_outside * PIECE - turns[first_outside]} "
          f"at tick {first_outside}, after {turns[first_outside]} turns.")
    print(f"Counting from the root at the same deadlines gives the first miss at {first_root_miss}. "
          f"Every bounded history with that piece fails by {impossible_deadline}.")


def check_crossing():
    deadline = (1 - PIECE) / PIECE

    def retimed(s):
        return s / 2 if s <= F(1, 2) else (3 * s - 1) / 2

    late = (2 * deadline + 1) / 3
    assert retimed(F(0)) == 0 and retimed(F(1)) == 1
    assert PIECE * (1 + deadline) == 1
    assert PIECE * (1 + retimed(deadline)) == F(7463, 8192)
    assert PIECE * (1 + retimed(late)) == 1
    print(f"The two plays reach the root at {deadline} and {late} of slot two. "
          "The retimed mark is 7463/8192 at the first deadline.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to check the assertions.")
    check_recovery()
    check_words()
    check_walk()
    check_crossing()
