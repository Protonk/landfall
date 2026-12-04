"""What a finite window of the carry clock knows about its stride, in Stern-Brocot terms.

Run from the repository root with Python 3.9+:

    python3 -B experiments/gauss-minkowski/carry_bracket.py

The carry clock multiplies a coordinate on [1, 2) by a fixed figure m and halves
it on leaving. Equal strides through N ticks confine the stride to the closed
interval from max C_n/n to min (C_n + 1)/n over 1 <= n <= N, where C_n counts
the halvings. This module computes the same interval a second way, by comparing
the stride with mediants, and reads off the word of that descent.

Every comparison of the stride log2(m) with a fraction p/q is the integer
comparison of m^q with 2^p. The carry counts come from the maintained
carry-clock experiment and are not recomputed here.

One count of fits is one Gauss step on the stride. It replaces the binade [1, 2)
and the figure m by the binade [1, m) and the figure 2/m^a1. Watched only on its
visits to [1, m), the first walk is the second one run backwards.
"""

from dataclasses import dataclass
from fractions import Fraction as Q
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "counting-extract"))
from carry_clock import bracket, exposed, walk, walk_ticks  # noqa: E402

from farey_dyadic import ROOT, Cell, blocks, cell, minkowski_from, word_from_blocks  # noqa: E402


@dataclass(frozen=True)
class CarryReceiver:
    """Elapsed physical ticks and the inferred rate cell, including its dyadic address."""

    ticks: int = 0
    rate_cell: Cell = ROOT

    @property
    def word(self):
        c = self.rate_cell
        return format(c.j, f"0{c.n}b") if c.n else ""

    @property
    def next_refinement(self):
        return self.rate_cell.b + self.rate_cell.d

    def observe(self, carry):
        """Consume one bit. An impossible arrival leaves the prior state available."""
        if carry not in (0, 1):
            raise ValueError("expected one carry bit")
        tick = self.ticks + 1
        c = self.rate_cell
        if tick == self.next_refinement:
            return CarryReceiver(tick, c.child("1" if carry else "0"))
        # At a silent tick all slopes in [left,right) give the left endpoint's bit.
        expected = (tick * c.a) // c.b - (self.ticks * c.a) // c.b
        if carry != expected:
            raise ValueError(f"incompatible carry at tick {tick}")
        return CarryReceiver(tick, c)

    def digit_record(self):
        """Closed digits and current open run of the resolved rate address."""
        return blocks(self.word)

    @classmethod
    def from_completed(cls, ticks, completed):
        """Restore from every digit issued through this physical tick, including silence."""
        if ticks < 0:
            raise ValueError("ticks must be nonnegative")
        completed = tuple(completed)
        prefix = word_from_blocks(completed, 1)
        c = cell(prefix)
        if completed and max(c.b, c.d) > ticks:
            raise ValueError("digit record reaches beyond the reported tick")
        # With no further closures, every subsequent resolved letter repeats this side.
        side = "1" if len(completed) % 2 else "0"
        fixed, moving = (c.d, c.b) if side == "1" else (c.b, c.d)
        extra = max(0, (ticks - moving) // fixed)
        for _ in range(extra):
            c = c.child(side)
        return cls(ticks, c)


def stride_sign(figure, fraction):
    """Sign of log2(figure) - fraction, by comparing figure^q with 2^p."""
    fraction = Q(fraction)
    powered = Q(figure) ** fraction.denominator
    target = Q(2) ** fraction.numerator
    return (powered > target) - (powered < target)


def descend(figure, ticks):
    """Compare the stride with mediants while the mediant's denominator is at most `ticks`.

    Returns the final cell and the word of the descent: 1 when the stride lies above the
    mediant and the lower end rises, 0 when it lies below and the upper end falls.
    """
    current, word = ROOT, []
    while current.b + current.d <= ticks:
        sign = stride_sign(figure, current.mediant)
        if sign == 0:
            raise ValueError("the stride is rational and equals a mediant")
        bit = "1" if sign > 0 else "0"
        word.append(bit)
        current = current.child(bit)
    return current, "".join(word)


def simplest_between(figure, entered):
    """The fraction of least denominator strictly between an entered rational stride and
    log2(figure), found by descending from 0/1 and 1/1."""
    entered = Q(entered)
    side = stride_sign(figure, entered)      # +1 when the true stride is above the entered one
    if side == 0:
        raise ValueError("the entered stride is the true one")
    current = ROOT
    while True:
        mediant = current.mediant
        above_entered = (mediant > entered) - (mediant < entered)
        below_true = stride_sign(figure, mediant)
        if above_entered == side and below_true == side:
            return mediant
        # The mediant does not separate them. Move toward the pair.
        if above_entered == 0:
            bit = "1" if side > 0 else "0"
        else:
            bit = "0" if above_entered > 0 else "1"
        current = current.child(bit)


def counted_fits(figure, count):
    """Continued-fraction digits of log2(figure) by a Euclidean algorithm on ratios.

    Start with the pair (2, figure). Count how many times the smaller ratio divides into
    the larger before the quotient drops below one. The quotient left over is the next
    smaller ratio. Only multiplication, division and comparison with one are used.
    """
    larger, smaller = Q(2), Q(figure)
    if not 1 < smaller < 2:
        raise ValueError("expected a figure strictly between 1 and 2")
    digits, ratios = [], [larger, smaller]
    for _ in range(count):
        fits = 0
        while larger >= smaller:
            larger /= smaller
            fits += 1
        if larger == 1:
            raise ValueError("the figure is multiplicatively dependent on 2")
        digits.append(fits)
        larger, smaller = smaller, larger
        ratios.append(smaller)
    return digits, ratios


def visits_to_first_arc(figure, ticks):
    """Eve's positions, in order, on her visits to [1, figure) among the first `ticks` arrivals."""
    figure = Q(figure)
    positions, _, _ = walk(figure, ticks)
    return [position for position in positions if position < figure]


def smaller_walk_backwards(figure, count):
    """The walk on the binade [1, figure) by the ratio 2/figure^a1 left over from the first
    count of fits, run backwards from 1: divide by the ratio and multiply by the figure on
    falling below one."""
    figure = Q(figure)
    ratio = counted_fits(figure, 1)[1][2]
    position, visits = Q(1), [Q(1)]
    while len(visits) < count:
        position /= ratio
        if position < 1:
            position *= figure
        visits.append(position)
    return visits


def word_of_digits(digits):
    """Address letters 0^(a1-1) 1^a2 0^a3 ... of a point whose digits begin with `digits`,
    stopping before the last listed block is known to be closed."""
    letters = []
    for index, digit in enumerate(digits):
        length = digit - 1 if index == 0 else digit
        letters.append(("0" if index % 2 == 0 else "1") * length)
    return "".join(letters)


def survivors(figure, ticks):
    """The closed interval of constant strides that stay inside Eve's turn through `ticks`."""
    _, _, totals = walk(Q(figure), ticks)
    return bracket(totals, ticks)


def main():
    figure = Q(3, 2)
    _, _, totals = walk(figure, 1100)
    print("ticks   bracket from counted halvings   descent word      determinant")
    for ticks in (1, 2, 3, 5, 7, 12, 17, 29, 41, 53, 94, 100, 359, 665):
        low, high = bracket(totals, ticks)
        c, word = descend(figure, ticks)
        assert (c.left, c.right) == (low, high)
        print(f"  {ticks:4}  [{low}, {high}]".ljust(34), f"{word:17} {c.determinant}")
    print()
    print("tick  bit  rate address   rate width  Q-cell width  completed CF digits  open run")
    receiver = CarryReceiver()
    for tick, (_, bit) in enumerate(walk_ticks(figure, 53), 1):
        receiver = receiver.observe(bit)
        if tick <= 12 or tick in (17, 29, 41, 52, 53):
            c = receiver.rate_cell
            report = receiver.digit_record()
            print(tick, bit, receiver.word or "empty", c.width, c.dyadic_width,
                  report.completed, report.run)
    digits, ratios = counted_fits(figure, 9)
    print()
    print("Digits of the stride by counted fits:", digits)
    print("Successive ratios:", ", ".join(str(r) for r in ratios[:7]))
    word = word_of_digits(digits[:8])
    print("Descent word from those digits:      ", word)
    print("Descent word after 665 ticks:        ", descend(figure, 665)[1])
    print("Question-mark value of the truncated stride [0; 1, 1, 2, 2, 3, 1, 5, 2]:",
          minkowski_from(digits[:8]), "(its binary digits are the descent word)")
    seen = visits_to_first_arc(figure, 12)
    assert seen == smaller_walk_backwards(figure, len(seen))
    print("Visits to [1, 3/2) in twelve ticks:", ", ".join(str(x) for x in seen),
          "(the walk by 4/3 on [1, 3/2), backwards)")
    print()
    print("Entered figure   first tick exposed   simplest fraction between it and the stride")
    for entered in (Q(1, 2), Q(3, 5), Q(19, 32), Q(29, 50), Q(7, 12), Q(24, 41), Q(31, 53),
                    Q(599, 1024)):
        between = simplest_between(figure, entered)
        print(f"  {str(entered):14}  {exposed(entered, totals)!s:18}   {between}")


if __name__ == "__main__":
    main()
