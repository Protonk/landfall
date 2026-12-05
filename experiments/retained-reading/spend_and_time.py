"""Exact checks for SPEND-AND-TIME.md. Run with python3 -B, without -O."""

from fractions import Fraction as F
from itertools import combinations

from chase_witnesses import affine, binade, reading, walk


def check_open_choices():
    # A depth-k subdivision of the native cell 01 = [5/4, 3/2).
    previous = None
    for depth in range(13):
        count = 2**depth
        denominator = 4 * count
        boundary_square = 2 * denominator**2
        open_cells = [
            left for left in range(5 * count, 6 * count)
            if left**2 < boundary_square < (left + 1)**2
        ]
        assert len(open_cells) == 1
        current = open_cells[0]
        if previous is not None:
            assert current // 2 == previous
        previous = current
    assert F(11, 8)**2 < 2 < F(23, 16)**2
    print("From 01, exactly one cell still permits both point bits at each depth 0..12.")


def check_halving_windows(factor):
    positions, carries, totals = walk(factor, 256)
    halvings = [i for i, carry in enumerate(carries, 1) if carry]
    powers = [factor**d for d in range(len(positions) + 1)]
    windows = 0
    for start, stop in combinations(halvings, 2):
        moves = stop - start
        scale = 2 ** (totals[stop] - totals[start])
        assert positions[start] * powers[moves] == positions[stop] * scale
        assert powers[moves - 1] < scale < powers[moves + 1]
        windows += 1
    if factor == F(3, 2):
        for start, stop in ((2, 7), (12, 18)):
            assert start in halvings and stop in halvings
            assert totals[stop] - totals[start] == 3
        assert powers[5] < 8 < powers[6]
    print(f"Factor {factor}: both strict bounds hold on all {windows} halving windows.")


# Each pair names the exponents of two available powers to multiply.
PRODUCTS = (
    ((1, 1), (2, 2), (4, 4), (8, 8)),
    ((1, 1), (2, 1), (2, 2), (3, 4), (7, 7), (14, 2)),
    ((1, 1), (2, 1), (3, 2), (5, 2), (7, 7), (14, 2)),
)


def check_product_plans():
    for plan, expected_depth in zip(PRODUCTS, (4, 5, 6)):
        depths = {1: 0}
        for left, right in plan:
            exponent = left + right
            assert exponent not in depths
            depths[exponent] = 1 + max(depths[left], depths[right])
        assert depths[16] == expected_depth
        needed = {16}
        for left, right in reversed(plan):
            assert left + right in needed
            needed.update((left, right))

        for depth in range(9):
            for address in range(2**depth):
                x = 1 + F(address, 2**depth)
                values = {1: x}
                for left, right in plan:
                    values[left + right] = values[left] * values[right]
                k, remainder = binade(values[16])
                assert (k + remainder - 1) / 16 == reading(x, 4, affine)
        print(f"{len(plan)} products, depth {depths[16]}: same exact mark on all 511 names.")


def check_race():
    positions, carries, _ = walk(F(3, 2), 7)
    leg = list(zip(positions[3:8], carries[2:7]))  # open just after the halving at move 2
    figure = F(5, 4)
    target = figure**32

    def settle(order):
        value = figure
        squares, arrivals = [], []
        halvings = 0
        posted = None
        at_closure = None
        for player in order:
            if player == "A":
                value *= value
                squares.append(value)
                if len(squares) == 5:
                    posted = value
            else:
                position, carry = leg[len(arrivals)]
                arrivals.append((position, carry))
                halvings += carry
                if carry and halvings == 3:
                    # The peg checks the answer. Only the experimenter counts squares.
                    at_closure = (posted == target, len(squares))
        return (squares, arrivals), at_closure

    prefix = "EA" * 4
    early, early_outcome = settle(prefix + "AE")
    late, late_outcome = settle(prefix + "EA")
    assert early == late and early[0][-1] == target
    assert early_outcome == (True, 5) and late_outcome == (False, 4)

    counts = set()
    for alice_slots in combinations(range(10), 5):
        order = ["A" if slot in alice_slots else "E" for slot in range(10)]
        logs, (hit, squares_at_closure) = settle(order)
        assert logs == early
        assert hit == (squares_at_closure == 5)
        counts.add(squares_at_closure)
    assert counts == set(range(6))
    print("The same two private logs allow every count from 0 to 5 squares at closure.")


if __name__ == "__main__":
    check_open_choices()
    for multiplier in (F(4, 3), F(3, 2), F(7, 4)):
        check_halving_windows(multiplier)
    check_product_plans()
    check_race()
