"""Exact finite-window controls for the walk by 3/2. Run with Python 3.9+."""

from fractions import Fraction


def position_and_turns(tick):
    """Normalize the exact power 3**tick / 2**tick into [1, 2)."""
    numerator = 3**tick
    exponent = numerator.bit_length() - 1
    return Fraction(numerator, 2**exponent), exponent - tick


def bracket(prefix):
    bounds = [(Fraction(turns, k), Fraction(turns + 1, k))
              for k, (_, turns) in enumerate(prefix) if k > 0]
    return max(lower for lower, _ in bounds), min(upper for _, upper in bounds)


def interpolated_reading(knots, x):
    for (left, a), (right, b) in zip(knots, knots[1:]):
        if left <= x <= right:
            return a + (b - a) * (x - left) / (right - left)
    raise ValueError("Reading requested outside the binade")


def check_window(walk, horizon):
    prefix = walk[:horizon + 1]
    low, high = bracket(prefix)
    stride = (low + high) / 2
    assert low < stride < high
    knots = sorted((x, k * stride - turns) for k, (x, turns) in enumerate(prefix))
    knots.append((Fraction(2), Fraction(1)))
    assert knots[0] == (1, 0)
    assert all(x < y and a < b for (x, a), (y, b) in zip(knots, knots[1:]))

    # Evaluate the one interpolant throughout this trial, including the next tick.
    strides = []
    for (x, _), (y, _) in zip(walk[:horizon + 1], walk[1:horizon + 2]):
        product = Fraction(3, 2) * x
        carry = int(product >= 2)
        assert y == product / 2**carry
        strides.append(interpolated_reading(knots, y) - interpolated_reading(knots, x) + carry)
    assert strides[:horizon] == [stride] * horizon
    assert strides[horizon] != stride
    return stride


def first_exposed(walk, rate):
    return next(k for k, (_, turns) in enumerate(walk) if not 0 <= k * rate - turns <= 1)


if __name__ == "__main__":
    walk = [position_and_turns(k) for k in range(102)]
    for horizon, expected in [(12, Fraction(71, 120)), (100, Fraction(5829, 9964))]:
        stride = check_window(walk, horizon)
        assert stride == expected
        print(f"One strictly increasing reading passes {horizon} ticks at {stride} "
              f"and fails tick {horizon + 1}.")

    nearer, farther = Fraction(29, 50), Fraction(19, 32)
    low, high = bracket(walk[:101])
    # log2(3/2) is in [low, high], strictly below the candidates' midpoint.
    assert nearer < low <= high < (nearer + farther) / 2 < farther
    assert (first_exposed(walk, nearer), first_exposed(walk, farther)) == (12, 17)
    print("29/50 is closer to log2(3/2) and leaves [0,1] at tick 12. "
          "19/32 first leaves at tick 17.")
