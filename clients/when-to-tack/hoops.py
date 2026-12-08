"""Deal the paper's hoop exercises or check a partner's registration."""

import argparse


FIRST = {0, 2, 4}
WAVE = (1, -1, 1, -1, 1, -1, 1, -1)
HAAR = (0, 0, 0, 0, 1, 1, -1, -1)
TACK_READING = (-3, 1)
WATCH = (0, 7, 3, 5, 1, 1)


def turn(size, field, shift):
    return {(j + shift) % size for j in field}


def registrations(size, before, seen, partial=False):
    matches = []
    for shift in range(size):
        image = turn(size, before, shift)
        fits = seen.issubset(image) if partial else seen == image
        if fits:
            matches.append(shift)
    return matches


def readings(field):
    return sum(WAVE[j] for j in field), sum(HAAR[j] for j in field)


def show_table():
    print("turn  missing  wave  Haar  order")
    for shift in range(8):
        missing = (6 + shift) % 8
        w, h = readings(turn(8, FIRST, shift))
        order = "tack" if (w, h) == TACK_READING else "hold"
        print(f"{shift:>4}  {missing:>7}  {w:>+4}  {h:>+4}  {order}")


def watch(shifts, key):
    print("Each row starts at the bow and runs clockwise. * is lit, . is dark.")
    for look, shift in enumerate(shifts, 1):
        field = turn(8, FIRST, shift)
        face = " ".join("*" if (7 + i) % 8 in field else "." for i in range(8))
        row = f"{look:>2}  | {face}"
        if key:
            w, h = readings(field)
            if (w, h) == TACK_READING:
                print(f"{row}    {w:+d} {h:+d}  tack")
                return
            row += f"    {w:+d} {h:+d}  hold"
        print(row)
    if key:
        print("No tack on these looks.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    games = parser.add_subparsers(dest="game", required=True)
    match = games.add_parser("match", help="list compatible turns from a known first hoop")
    match.add_argument("size", type=int)
    match.add_argument("--before", nargs="*", type=int, required=True)
    sight = match.add_mutually_exclusive_group(required=True)
    sight.add_argument("--after", nargs="*", type=int, help="complete second field")
    sight.add_argument("--visible", nargs="*", type=int, help="only the lights still visible")
    games.add_parser("table", help="inspect all eight turns of the three-light field")
    looks = games.add_parser("watch", help="deal looks in order from the marked bow")
    looks.add_argument("shifts", type=int, nargs="*", help="total shifts from the initial field")
    looks.add_argument("--key", action="store_true", help="show the strip readings and stop at the first tack")
    args = parser.parse_args()

    if args.game == "match":
        partial = args.visible is not None
        seen = set(args.visible if partial else args.after)
        before = set(args.before)
        if args.size < 1 or any(not 0 <= j < args.size for j in before | seen):
            match.error("use a positive rim size and notch labels between zero and size minus one")
        shifts = registrations(args.size, before, seen, partial)
        print(" ".join(map(str, shifts)) if shifts else "No compatible rotation.")
    elif args.game == "table":
        show_table()
    else:
        watch(args.shifts or WATCH, args.key)


if __name__ == "__main__":
    main()
