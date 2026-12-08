"""Read a finite window of Eve's tape at a pair of integer pegs."""

import argparse
from fractions import Fraction
from itertools import count


def reports(tape, start):
    if tape == "home":
        if start % 2 == 0:
            yield 0
        for peak in count(start // 2 + 1):
            yield peak
            yield 0
    else:
        sign = 1 if start % 2 else -1
        for counter in count(start):
            report = sign * counter
            yield Fraction(1, report) if tape == "reciprocal" else report
            sign = -sign


def lamps(report, radius):
    left = report < -radius
    right = radius < report
    return left, right, left or right


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("tape", nargs="?", default="opening", choices=("opening", "home", "reciprocal"))
    parser.add_argument("--radius", type=int, default=3, help="set the pegs at -R and R")
    parser.add_argument("--start", type=int, default=1, help="first tick to print")
    parser.add_argument("--ticks", type=int, default=6, help="number of ticks to print")
    args = parser.parse_args()
    if args.radius < 0 or args.start < 1 or args.ticks < 0:
        parser.error("radius and ticks must be nonnegative and start must be at least one")

    print("tick", "report", "left", "right", "OR", sep="\t")
    window = range(args.start, args.start + args.ticks)
    for tick, report in zip(window, reports(args.tape, args.start)):
        left, right, either = lamps(report, args.radius)
        print(tick, report, int(left), int(right), int(either), sep="\t")


if __name__ == "__main__":
    main()
