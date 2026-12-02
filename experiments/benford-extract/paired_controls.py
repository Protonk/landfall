"""Exact controls for the paired phase observation, including its source memo."""

from fractions import Fraction as Q

from rational_fit import MidpointFit, first_release


def coefficient(rows, i, j):
    """Rows are in quarter turns. Return the real and imaginary parts exactly."""
    units = [(1, 0), (0, -1), (-1, 0), (0, 1)]
    terms = [units[(i*x + j*y) % 4] for x, y in rows]
    return tuple(Q(sum(axis), len(rows)) for axis in zip(*terms))


def main():
    fit = MidpointFit([Q(1), Q(3, 2), Q(2)])
    middle = first_release(fit, "01", 4)
    right = first_release(fit, "1", 4)
    assert middle.first == right.first == fit.root
    # The signed observation is 2*d_middle - d_right for this matched pair.
    observed = middle.measured().at_scale(4)**2 / right.measured().at_scale(4)
    physical = (middle.last.x / middle.first.x)**2 / (right.last.x / right.first.x)
    assert observed == 1 and physical == Q(25, 24)
    print(f"paired fitted factor at scale 4={observed}, native ratio at scale 1={physical}")

    aligned, swapped = [(0, 0), (2, 2)], [(0, 2), (2, 0)]
    for rows in (aligned, swapped):
        assert coefficient(rows, 1, 0) == coefficient(rows, 0, -1) == (0, 0)
    assert coefficient(aligned, 1, -1) == (1, 0)
    assert coefficient(swapped, 1, -1) == (-1, 0)
    print("same zero marginals, joint coefficients +1 and -1")

    rows = [(0, 0), (1, 3)]
    assert coefficient(rows, 1, -1) == (0, 0)
    assert coefficient(rows, 1, 0) == coefficient(rows, 0, -1) == (Q(1, 2), Q(-1, 2))
    print("joint amplitude 0, product of marginal amplitudes 1/2")


if __name__ == "__main__":
    main()
