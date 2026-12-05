"""What a count of Eve's acts buys, row by row.

Run from the repository root with Python 3.9+, without -O:

    python3 -B experiments/unbroken-count/rows.py

Each block fixes a family of histories of Eve's walk, a request that can still be made,
and several receivers that differ only in what reaches them without Alice's record. The
program prints, for each receiver, the largest number of answer tables she cannot tell
apart and the bits that would name one. Every number printed is asserted. The account is
UNBROKEN-COUNT.md.
"""

import sys
from fractions import Fraction as Q
from math import gcd
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(HERE.parent / "retained-reading"))
import game  # noqa: E402
from carry_bracket import digit_arrivals  # noqa: E402
from carry_clock import exposed, walk  # noqa: E402
from chase_witnesses import PIECE, guarded_offset, reading  # noqa: E402
from farey_dyadic import cf_floor, cf_value  # noqa: E402

FIGURE = Q(3, 2)
LAST = 3000


def show(digits):
    return "(" + ", ".join(str(digit) for digit in digits) + ")"


def line(label, result):
    tables = "table " if result.most == 1 else "tables"
    bits = "bit" if result.bits == 1 else "bits"
    print(f"    {label:<58} {result.most:>6} {tables} {result.bits:>3} {bits}")


def at_a_tick():
    """Forget. The figure is public, and the request is the carries of the next ticks."""
    print("Forget: the walk by 3/2 at a tick, asked for the next carries")
    histories = game.ticks(FIGURE, LAST, 89)
    receivers = [
        ("holds nothing", lambda t: ()),
        ("holds a stopwatch started at the last halving", lambda t: t.since),
        ("holds the count of halvings", lambda t: t.turns),
        ("holds that count and the stopwatch", lambda t: (t.turns, t.since)),
        ("holds the count of multiplications from the root", lambda t: t.count),
    ]
    pinned = {5: (6, 4, 2, 1, 1), 12: (13, 8, 2, 1, 1), 41: (42, 25, 2, 1, 1),
              89: (90, 53, 2, 1, 1)}
    for length, expected in pinned.items():
        print(f"  the next {length} carries")
        results = [game.owed(histories, holds, game.next_carries(length)) for _, holds in receivers]
        assert tuple(r.most for r in results) == expected
        assert results[0].most == length + 1
        for (label, _), result in zip(receivers, results):
            line(label, result)
    one, two, request = game.owed(histories, lambda t: (), game.next_carries(5)).witness
    assert (one.count, two.count, request) == (0, 1, 0)
    print(f"  witness: ticks {one.count} and {two.count} give the receiver nothing to tell them apart, "
          f"and the carry of the next tick is {one.ahead[0]} after one and {two.ahead[0]} after the other")


def at_a_handoff():
    """Forget and Clock. A completed head is handed on and one more digit, 2, is reported."""
    print("Forget and Clock: a completed head of digit sum S, asked for any bit after the digit 2")
    receivers = [
        ("holds nothing", lambda h: ()),
        ("holds the old word K0", lambda h: h.k0),
        ("K0 and a stopwatch from closure to the report", lambda h: (h.k0, h.reports - h.closes)),
        ("K0 and a root stamp on the closure", lambda h: (h.k0, h.closes)),
        ("K0 and a root stamp on the report", lambda h: (h.k0, h.reports)),
        ("K0 and the carry on the issuing multiplication", lambda h: (h.k0, h.carry)),
        ("only the stopwatch", lambda h: h.reports - h.closes),
        ("only the root stamp on the closure", lambda h: h.closes),
        ("only the root stamp on the report", lambda h: h.reports),
        ("only the two root stamps", lambda h: (h.closes, h.reports)),
        ("only the carry on the issuing multiplication", lambda h: h.carry),
        ("the two root stamps and that carry", lambda h: (h.closes, h.reports, h.carry)),
    ]
    pinned = {2: (2, 2, 2, 2, 2, 1, 2, 2, 2, 2, 1, 1), 3: (4, 2, 2, 1, 1, 1, 4, 2, 2, 2, 2, 1),
              8: (128, 2, 2, 1, 1, 1, 16, 12, 8, 2, 64, 1),
              18: (131072, 2, 2, 1, 1, 1, 204, 124, 60, 2, 65536, 1)}
    for total, expected in pinned.items():
        print(f"  S = {total}")
        histories = list(game.heads(total))
        assert len(histories) == 2 ** (total - 1)
        for head in histories:
            assert head.k1 == head.k0 + (1 if head.carry else -1) and head.k0 % 8 == 4
        results = [game.owed(histories, holds, game.word_bits) for _, holds in receivers]
        assert tuple(r.most for r in results) == expected, tuple(r.most for r in results)
        assert results[0].bits == total - 1
        for (label, _), result in zip(receivers, results):
            line(label, result)
    one, two, request = game.owed(list(game.heads(3)), lambda h: (h.k0, h.reports - h.closes),
                                  game.word_bits).witness
    assert {one.digits, two.digits} == {(3,), (2, 1)} and one.reports - one.closes == 6
    print(f"  witness: {show(one.digits)} and {show(two.digits)} share K0 = {one.k0} and a stopwatch "
          f"reading of {one.reports - one.closes}, and bit {request} of the next word differs")

    for total in range(2, 13):
        shared = {}
        for head in game.heads(total):
            shared.setdefault((head.closes, head.reports), []).append(head.digits)
        for pair in shared.values():
            (lead, *rest), other = sorted(pair, reverse=True)
            assert len(pair) == 2 and lead >= 2 and other == (1, lead - 1, *rest)
    one, two, _ = game.owed(list(game.heads(3)), lambda h: (h.closes, h.reports),
                            game.word_bits).witness
    assert {one.digits, two.digits} == {(3,), (1, 2)} and (one.closes, one.reports) == (4, 10)
    print(f"  witness: {show(one.digits)} and {show(two.digits)} both close at tick {one.closes} and "
          f"are reported at tick {one.reports}. For S from 2 to 12 the two heads with one pair of "
          "stamps are (a, ...) and (1, a - 1, ...)")

    print("  a handoff tick fixed before play must follow every closure and precede every report")
    empty = None
    for total in range(2, 9):
        histories = list(game.heads(total))
        after, before = max(h.closes for h in histories), min(h.reports for h in histories)
        if empty is None and after >= before:
            empty = (total, after, before)
    assert empty == (6, 21, 19)
    print(f"    at S = {empty[0]} it would need {empty[1]} <= tick < {empty[2]}")

    print("  the two tick formulas and the carry, on exact walks")
    checked = 0
    for figure in (Q(3, 2), Q(4, 3), Q(5, 4), Q(5, 3), Q(7, 4), Q(7, 5), Q(11, 9), Q(22, 17)):
        _, carries, _ = walk(figure, 400)
        digits = []
        for tick, _, digit in digit_arrivals(carries):
            if digit is None:
                continue
            digits.append(digit)
            assert tick == sum(game.continuants(digits))
            assert carries[tick - 1] == len(digits) % 2
            checked += 1
        assert game.stride_digits(figure, len(digits)) == digits
    assert checked == 41
    print(f"    {checked} closures on 8 walks: each closes at the sum of two denominators, "
          "and the carry there is the parity of the closure")


def between_halvings():
    """Clock. A receiver joins at a halving and names a later halving as her deadline."""
    print("Clock: Eve's multiplications between a halving and the K-th halving after it")
    receivers = [
        ("holds K", lambda s: s.later),
        ("K, and whether each halving followed a halving", lambda s: (s.later, s.tags)),
        ("K, and the root index of the opening halving", lambda s: (s.later, s.opening)),
    ]
    pinned = {3: (5, 6), 20: (34, 35)}
    for later, values in pinned.items():
        histories = game.spans(FIGURE, LAST, later)
        assert tuple(sorted({s.multiplications for s in histories})) == values
        for span in histories:
            assert span.multiplications == 2 * later - sum(span.tags)
        results = [game.owed(histories, holds, lambda s: (s.multiplications,))
                   for _, holds in receivers]
        assert tuple(r.most for r in results) == (2, 1, 1)
        print(f"  K = {later}: Eve made {values[0]} or {values[1]} multiplications, "
              f"always {2 * later} less the number of halvings that followed a halving")
        for (label, _), result in zip(receivers, results):
            line(label, result)


def with_the_figure_unknown():
    """Forget. The receiver continues a carry tape whose figure she does not know."""
    print("Forget: a carry tape of at most 16 ticks, figure unknown, asked to keep reading")
    histories = game.tapes(16)
    counts = [sum(1 for t in histories if t.count == n) for n in range(17)]
    assert counts == [1, 1, 2, 4, 6, 10, 12, 18, 22, 28, 32, 42, 46, 58, 64, 72, 80]
    assert sum(counts[:13]) == 224 and 2 ** 13 - 1 - 224 == 7967
    print(f"    {sum(counts[:13])} of the {2 ** 13 - 1} tapes through tick 12 are produced by some stride")
    for n in range(1, 17):
        assert counts[n] == sum(1 for k in range(1, n + 1) for j in range(k) if gcd(j, k) == 1)
    print("    at each tick from 1 to 16 their number is the sum of Euler's totient up to the tick")
    request = game.continued(17)
    alone = game.owed(histories, lambda t: (t.low, t.high), request)
    timed = game.owed(histories, lambda t: (t.low, t.high, t.count), request)
    assert (alone.most, timed.most) == (8, 1)
    line("holds the cell of strides", alone)
    line("holds the cell and the tick", timed)
    held = {}
    for tape in histories:
        held.setdefault((tape.low, tape.high), []).append((tape.count, request(tape)))
    whole = 0
    for (low, high), entries in held.items():
        b, d = low.denominator, high.denominator
        if (low, high) == (0, 1):
            assert [n for n, _ in entries] == [0, 1]  # also held before Eve's opening multiplication
            continue
        if b + d > 17:
            continue
        whole += 1
        assert [n for n, _ in entries] == list(range(max(b, d), b + d))
        assert len({table for _, table in entries}) == min(b, d)
    assert whole == 94
    print(f"    each of the {whole} proper cells whose ends have denominators b and d with b + d <= 17 "
          "is held at the ticks from max(b, d) to b + d - 1, with a different continuation at each")
    shared = sorted(t.count for t in histories if (t.low, t.high) == (Q(7, 12), Q(3, 5)))
    assert shared == [12, 13, 14, 15, 16]
    print(f"    the cell from 7/12 to 3/5 is held at ticks {shared[0]} to {shared[-1]}, "
          "and the cell from 1/9 to 1/8 at ticks 9 to 16")


def surviving_figures():
    """Curve. Which constant figures stay within one turn of Eve."""
    print("Curve: constant figures that stay within Eve's turn on the walk by 3/2")
    positions, _, totals = walk(FIGURE, LAST)
    print("  a count of copies that restarts, never running more than W ticks")
    for span in (2, 5, 12, 41, 53):
        low, high = game.restarted(totals, span)
        assert (low, high) == game.unbroken(totals, span)
        print(f"    W = {span:>2}: every figure from {low} to {high}, on all {LAST} ticks recorded")
    print("  one count from the root, through tick n")
    pinned = {12: (Q(7, 12), Q(3, 5)), 53: (Q(31, 53), Q(24, 41)), 306: (Q(31, 53), Q(179, 306)),
              3000: (Q(389, 665), Q(1735, 2966))}
    for tick, expected in pinned.items():
        assert game.unbroken(totals, tick) == expected
        low, high = expected
        print(f"    n = {tick:>4}: from {low} to {high}, width 1/{1 / (high - low)}")
    print("  tick at which a convergent of the stride is exposed by the count from the root")
    for figure, tick in ((Q(7, 12), 53), (Q(24, 41), 94), (Q(31, 53), 359), (Q(179, 306), 971)):
        assert exposed(figure, totals) == tick
        print(f"    {figure}: tick {tick}")

    print("  the installation of CHASE-WITNESSES.md, whose first piece is 4825/8192")
    places, _, turned = walk(FIGURE, 302)
    lifts = [reading(x, 1, guarded_offset) + c for x, c in zip(places, turned)]
    gates = [n for n in range(2, 301) if turned[n] - turned[n - 2] == 2]
    restart = [n + j for n in gates for j in (1, 2) if lifts[n + j] - lifts[n] != j * PIECE]
    rooted = sorted(n + j for n in gates for j in (1, 2) if lifts[n + j] != (n + j) * PIECE)
    every = [n for n in range(1, 301) if lifts[n] - lifts[n - 1] != PIECE]
    assert (len(gates), restart, rooted[0], len(rooted), every[0]) == (50, [], 8, 100, 5)
    print(f"    two copies from the mark held at each of {len(gates)} gates: no miss through tick 300")
    print(f"    one copy per tick from the root at the same deadlines: all {len(rooted)} miss, "
          f"the earliest at tick {rooted[0]}")
    print(f"    one copy at every tick: the stride at tick {every[0]} is already unequal")

    print("  the deadline of ExposureDeadline.figure_deadline, q * (3^q + 1), against the walk")
    for denominator in (1, 2, 3):
        bound = denominator * (3 ** denominator + 1)
        for numerator in range(denominator + 1):
            figure = Q(numerator, denominator)
            assert exposed(figure, totals) <= bound
            for n in range(bound + 1, LAST + 1):
                assert not 0 <= n * figure - totals[n] <= 1
    for figure, tick in ((Q(1, 2), 7), (Q(3, 5), 17), (Q(7, 12), 53)):
        bound = figure.denominator * (3 ** figure.denominator + 1)
        assert exposed(figure, totals) == tick <= bound
        print(f"    {figure}: exposed at tick {tick}, and the theorem's deadline is {bound}")
    return positions


def bidder_stride():
    """The first 100 digits of BIDDER's concatenation of 2, 6, 10, 14, ... over 10^100."""
    text, i = "", 0
    while len(text) < 100:
        text, i = text + str(4 * i + 2), i + 1
    numerator, modulus = int(text[:100]), 10 ** 100
    digits = cf_floor(Q(numerator, modulus))
    assert digits[:9] == cf_floor(Q(numerator + 1, modulus))[:9]
    assert cf_value(digits[:9]) == Q(12791, 49005) and len(str(digits[9])) == 39
    return numerator, modulus


def stretches_and_digits(positions):
    """The count of stretches does not see the stride. The digits of a mark do."""
    print("Names: stretches of the carry stream, and binary digits of a mark that resolves the narrowest")
    histories = game.ticks(FIGURE, LAST, 89)
    for length, digits in ((5, 4), (12, 6), (41, 6), (53, 9), (89, 9)):
        most = game.owed(histories, lambda t: (), game.next_carries(length)).most
        assert most == length + 1 and game.walk_mark_digits(positions, length) == digits
        print(f"    walk by 3/2, next {length:>2} carries: {most:>2} stretches, "
              f"{(most - 1).bit_length()} bits to name one, {digits} digits of the mark")
    numerator, modulus = bidder_stride()
    carries = game.rotation_carries(numerator, modulus, 60000)
    for length in (5, 12, 41, 89):
        assert game.situations(carries, length) == length + 1
    print("    BIDDER's stride, 60000 ticks: the next 5, 12, 41 and 89 carries make 6, 13, 42 and 90 stretches")
    for length, digits in ((49004, 16), (49005, 144)):
        assert game.rotation_mark_digits(numerator, modulus, length) == digits
        print(f"    BIDDER's stride, marks of ticks 0 to {length}: {length.bit_length()} bits would name "
              f"one of {length + 1}, and the narrowest gap takes {digits} digits")
    short = modulus - 49005 * numerator % modulus
    assert game.rotation_least_gap(numerator, modulus, 49005) == short
    assert 4550 * 10 ** 53 < short < 4551 * 10 ** 53
    print("    that gap is Eve's return at tick 49005, when her mark stands 4.55e-44 of a turn "
          "short of her start")
    assert all(j * 12791 // 49005 == j * numerator // modulus for j in range(49005))
    assert (49005 * numerator // modulus, 49004 * numerator // modulus) == (12790, 12790)
    print("    a marker advanced by the convergent 12791/49005 halves at that tick and Eve does not, "
          "and through tick 49004 their halvings agree")

    for length in (5, 12, 41, 53, 89):
        points = sorted(positions[:length + 1])
        ratios = sorted({b / a for a, b in zip(points, points[1:])} | {2 * points[0] / points[-1]})
        assert len(ratios) in (2, 3) and (len(ratios) == 2 or ratios[2] == ratios[0] * ratios[1])
    for length in (49004, 49005):
        points = sorted(j * numerator % modulus for j in range(length + 1))
        gaps = sorted({b - a for a, b in zip(points, points[1:])} | {modulus - points[-1] + points[0]})
        assert len(gaps) in (2, 3) and (len(gaps) == 2 or gaps[2] == gaps[0] + gaps[1])
    print("    in each of these seven sets of marks the gaps take two or three sizes, "
          "and the largest of three is the other two together")


def periods_of_the_stride():
    """Whether the digits of the stride repeat is settled one candidate period at a time."""
    print("Rungs: the receiver's rate letters, and candidate periods for the digits of the stride")
    digits = game.stride_digits(FIGURE, 13)
    assert digits == [1, 1, 2, 2, 3, 1, 5, 2, 23, 2, 2, 1, 1]
    print(f"    digits of the stride of the walk by 3/2, from exact powers: {digits}")
    latest = 0
    for preperiod in range(5):
        for period in range(1, 5):
            latest = max(latest, next(j for j in range(preperiod + period + 1, 14)
                                      if digits[j - 1] != digits[j - 1 - period]))
    closes = sum(game.continuants(digits[:latest]))
    assert (latest, closes) == (9, 16266)
    print(f"    every rule 'the digits repeat with period p after the first k', k <= 4 and p <= 4, "
          f"is contradicted by digit {latest} or sooner, and digit {latest} closes at tick {closes}")

    low, high = game.ln2_bounds(200)
    below, above = 1 / high - 1, 1 / low - 1
    natural = cf_floor(below)[:23]
    assert natural == cf_floor(above)[:23]
    assert natural == [2, 3, 1, 6, 3, 1, 1, 2, 1, 1, 1, 1, 3, 10, 1, 1, 1, 2, 1, 1, 1, 1, 3]
    print(f"    digits of the stride 1/ln 2 - 1 of the walk by e/2, from two rational bounds on ln 2: "
          f"{natural[:14]}")
    e_low, e_high = game.e_bounds(30)
    under = over = Q(1)
    for n in range(1, 61):
        under, over = under * e_low / 2, over * e_high / 2
        carry = int(under >= 2)
        assert carry == int(over >= 2) == n * below // 1 - (n - 1) * below // 1
        assert carry == n * above // 1 - (n - 1) * above // 1
        if carry:
            under, over = under / 2, over / 2
    print("    the first 60 carries of that walk, multiplied out from two rational bounds on e, "
          "are those of that stride")
    latest = 0
    for preperiod in range(5):
        for period in range(1, 5):
            latest = max(latest, next(j for j in range(preperiod + period + 1, 24)
                                      if natural[j - 1] != natural[j - 1 - period]))
    closes = sum(game.continuants(natural[:latest]))
    assert (latest, closes) == (9, 2731)
    print(f"    on the walk by e/2 every such rule is contradicted by digit {latest} or sooner, "
          f"and digit {latest} closes at tick {closes}")
    lengths = (1, 2, 3, 4, 6, 8, 12)
    for label, stream, expected in (
            ("walk by 3/2", game.letters(digits), (2, 4, 6, 9, 16, 21, 23)),
            ("walk by e/2", game.letters(natural)[:45], (2, 4, 8, 14, 27, 33, 34)),
            ("stride with every digit 2", game.letters([2] * 23), (2, 4, 4, 4, 4, 4, 4)),
            ("stride with every digit 1", game.letters([1] * 46), (2, 2, 2, 2, 2, 2, 2))):
        counts = tuple(game.situations(stream, length) for length in lengths)
        assert counts == expected and len(stream) == 45
        print(f"    {label}, first 45 letters, stretches of length {lengths}: {counts}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to check the assertions.")
    at_a_tick()
    at_a_handoff()
    between_halvings()
    with_the_figure_unknown()
    places = surviving_figures()
    stretches_and_digits(places)
    periods_of_the_stride()
