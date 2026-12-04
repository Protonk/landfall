"""Exact actions of completed CF digits and numerical enclosures between changes."""

from dataclasses import dataclass
from fractions import Fraction

from carry_bracket import digit_arrivals, open_repeats, walk_ticks


@dataclass(frozen=True)
class DigitAction:
    """t ↦ (origin_units + sign*t) / 2**duration, in the local tail coordinate."""

    origin_units: int = 0
    duration: int = 0
    sign: int = 1

    def __post_init__(self):
        if not isinstance(self.origin_units, int) or not isinstance(self.duration, int) or self.duration < 0:
            raise ValueError("expected an integer origin in units of 2**(-duration) and a nonnegative duration")
        if self.sign not in (-1, 1) or not isinstance(self.sign, int):
            raise ValueError("expected orientation +1 or -1")

    @classmethod
    def digit(cls, a):
        if not isinstance(a, int) or a < 1:
            raise ValueError("expected a positive continued-fraction digit")
        return cls(2, a, -1)

    @classmethod
    def from_digits(cls, digits):
        action = cls()
        for a in digits:
            action = action.compose(cls.digit(a))
        return action

    def compose(self, inner):
        """The outer block was observed first. The inner block uses its own origin."""
        units = (self.origin_units << inner.duration) + self.sign * inner.origin_units
        return DigitAction(units, self.duration + inner.duration, self.sign * inner.sign)

    def apply(self, tail):
        return (self.origin_units + self.sign * Fraction(tail)) / (1 << self.duration)

    @property
    def total(self):
        if not self.origin_units:
            return Fraction(0)
        return Fraction(self.origin_units, 1 << self.duration)


@dataclass(frozen=True)
class OpenEvaluation:
    """Earned digit action and resolved depth. The endpoint fractions are expanded on demand."""

    action: DigitAction
    depth: int

    @classmethod
    def from_report(cls, tick, completed):
        """All digits issued through tick, including the information that no further digit closed."""
        completed = tuple(completed)
        extra = open_repeats(tick, completed)
        action = DigitAction.from_digits(completed)
        return cls(action, action.duration + extra)

    @property
    def enclosure(self):
        endpoint = self.action.total
        width = Fraction(1, 1 << self.depth)
        return ((endpoint, endpoint + width) if self.action.sign == 1
                else (endpoint - width, endpoint))


def evaluate_carries(carries):
    """Each tick yields its physical time, resolved letter, issued digit and current evaluation."""
    action, depth = DigitAction(), 0
    for tick, letter, digit in digit_arrivals(carries):
        if letter is not None:
            depth += 1
        if digit is not None:
            action = action.compose(DigitAction.digit(digit))
        yield tick, letter, digit, OpenEvaluation(action, depth)


if __name__ == "__main__":
    bits = (carry for _, carry in walk_ticks(Fraction(3, 2), 53))
    print("tick  letter  issued digit  resolved letters  closed digits  charge  total  enclosure")
    previous, count = Fraction(0), 0
    for tick, letter, digit, state in evaluate_carries(bits):
        total = state.action.total
        if digit is not None:
            count += 1
        if tick in (7, 8, 12, 17, 29, 41, 52, 53):
            lo, hi = state.enclosure
            print(tick, letter, digit, state.depth, count, total - previous, total, f"[{lo}, {hi}]")
        previous = total
