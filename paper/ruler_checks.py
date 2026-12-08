"""Arithmetic for the drawings and lap counts in There and Back Again (Python 3.9+)."""

import argparse
from decimal import Decimal, localcontext
from fractions import Fraction
from itertools import islice
from math import ceil


SIXTEENTHS = (0, 3, 6, 10, 13, 17, 20, 23, 25, 28, 31, 33, 36, 38, 40, 43, 46)
FIFTHS = (25, 6, 33, 14, 41, 22, 3, 30, 11, 38, 19, 0)


def exact_fifths():
    x = Fraction(1)
    while True:
        x *= Fraction(3, 2)
        wrap = x >= 2
        if wrap:
            x /= 2
        yield x, wrap


def eligible_openings():
    for tick, (x, wrap) in enumerate(exact_fifths(), 1):
        if wrap and x >= Fraction(4, 3):
            yield tick, x


def board():
    marks = {1 + Fraction(j, 16): r for j, r in enumerate(SIXTEENTHS)}
    previous = wraps = 0
    print("Fifth  Native arrival  Reading  Payment")
    for n, ((x, wrap), reading) in enumerate(zip(exact_fifths(), FIFTHS), 1):
        wraps += wrap
        payment = reading - previous + 46 * wrap
        assert payment == (25 if n == 1 else 27)
        if x in marks:
            assert marks[x] == reading
        marks[x] = reading
        previous = reading
        print(f"{n:5}  {str(x):>14}  {reading:7}  {payment:7}")
    assert wraps == 7 and x == Fraction(531441, 524288) and marks[x] == 0
    ordered = sorted(marks.items())
    assert all(a[1] <= b[1] for a, b in zip(ordered, ordered[1:]))
    print("Join in native order:", " ".join(f"({x},{r})" for x, r in ordered))
    errors = []
    for width in (16, 8, 4, 2):
        errors.append(max(abs(SIXTEENTHS[j + width // 2]
                              - Fraction(SIXTEENTHS[j] + SIXTEENTHS[j + width], 2))
                          for j in range(0, 16, width)))
    span = max(b - a for a, b in zip(SIXTEENTHS, SIXTEENTHS[1:]))
    assert errors == [2, Fraction(1, 2), 1, Fraction(1, 2)] and span == 4
    print("Largest midpoint errors:", *errors, "  Largest sixteenth span:", span)


def tally():
    # Up to depth 12 every cut is below 37/25, which is below the tie.
    assert 2**481 * 243**6400 < 256**6400
    cut = left = Fraction(1)
    edges = []
    for depth in range(13):
        assert cut < Fraction(37, 25)
        left = max(left, cut)
        if depth >= 3:
            edges.append(left)
        cut = 4 * cut / 3 if cut < Fraction(9, 8) else 8 * cut / 9

    rows = []
    print("Root tick   Additional report needed (columns 1 through 10)")
    for tick, x in islice(eligible_openings(), 7):
        row = [int(x >= edge) for edge in edges]
        print(f"{tick:9}  ", *row)
        rows.append(row)
    columns = list(map(sum, zip(*rows)))
    assert sum(map(sum, rows)) == sum(columns) == 25
    print("Columns:    ", *columns)


def lap(bits, interval):
    grid = 1 << bits

    def step(k):
        return 3 * k // (4 if 3 * k >= 4 * grid else 2)

    # A double-speed marker catches the single-speed one on the eventual lap.
    slow, fast = step(grid), step(step(grid))
    while slow != fast:
        slow, fast = step(slow), step(step(fast))
    # The catch is a whole number of lap lengths from the root in slow steps.
    # Walking from both places at equal speed locates the first recurrent key.
    entry = grid
    while entry != slow:
        entry, slow = step(entry), step(slow)

    first, stop = (ceil(grid * bound) for bound in interval)
    k, period, wraps = entry, 0, 0
    residues = [0] * 4
    while True:
        period += 1
        wraps += 3 * k >= 4 * grid
        if first <= k < stop:
            residues[k % 4] += 1
        k = step(k)
        if k == entry:
            return period, wraps, residues


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    commands.add_parser("board", help="verify and print the 46-space drawing")
    commands.add_parser("tally", help="count the first seven bookmark rows at width ten")
    laps = commands.add_parser("laps", help="count the lap reached from 1 on each binary grid")
    laps.add_argument("bits", type=int, nargs="+")
    laps.add_argument("--interval", type=Fraction, nargs=2, metavar=("LEFT", "RIGHT"),
                      default=(1, 2), help="half-open departure interval, using integers or fractions")
    args = parser.parse_args()
    if args.command == "board":
        board()
    elif args.command == "tally":
        tally()
    else:
        left, right = args.interval
        if min(args.bits) < 1 or not 1 <= left < right <= 2:
            parser.error("use positive bit counts and interval endpoints 1 <= LEFT < RIGHT <= 2")
        print(f"b   N   p   c   scaled bias   k mod 4 = 0, 1, 2, 3 in [{left}, {right})")
        with localcontext() as ctx:
            ctx.prec = max(50, max(args.bits) // 3 + 20)
            ln2 = Decimal(2).ln()
            theta = Decimal("1.5").ln() / ln2
            for bits in args.bits:
                p, c, counts = lap(bits, args.interval)
                grid = 1 << bits
                bias = grid * (theta - Decimal(c) / p)
                print(bits, grid, p, c, f"{bias:.8f}", *counts)
            print(f"Conditional prediction: {1 / (6 * ln2**2):.8f}")


if __name__ == "__main__":
    main()
