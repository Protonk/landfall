"""Exact tests of what a prefix does to each figure of a cell.

Run from the repository root with Python 3.9+:

    python3 -B experiments/optimal-recovery/tail_and_value.py

A cell is a pair of fractions a/b < c/d with b*c - a*d = 1. A word of letters 0
and 1 names a cell: start from 0/1 and 1/1 and keep the left or the right part
at each mediant. Place one extra 0 before the word. Its closed runs are the
completed continued-fraction digits D, and its last run, of length k, is open.
[0; d1, d2, ...] is a finite continued fraction. q and q' are the last two
convergent denominators of D, and y = q'/q. The cell map of a word sends 0 and
1 to the two ends of its cell, in that order, and the tail of a point of the
cell is its preimage under that map. A figure fails tick n against a stride
when n*figure - floor(n*stride) leaves [0, 1].

Every comparison uses exact fractions. Each block prints what it counted, and a
failed comparison raises AssertionError. The two lines marked "display" are
floating point, printed for reading only.

figures             The ends are [0; D] and [0; D, k], the mediant is
                    [0; D, k+1] and the midpoint is [0; D, 2k, D reversed].
                    y = [0; D reversed]. The mediant's worst distance from
                    a stride of the cell is 2(k+y)/(k+1+y) times the midpoint's.
weights             The point with weights l : m on the two ends is sent by
                    every cell map to the point with the same weights on the
                    image cell. The midpoint has weights d : b.
two_directions      After complete digits the midpoint's tail is
                    [0; 2, D reversed] = 1/(2+y). Sending either best report
                    where the other was wanted costs the factor 2(1+y)/(2+y).
gaps                For a stride rho of a cell put A = b*rho - a and
                    B = c - d*rho. Then d*A + b*B = 1, rho has weights B : A,
                    its tail is t = A/(A+B) and A + B = 1/(b + (d-b)*t). Two
                    strides differ by the difference of their tails times the
                    product of their two values of A + B.
open_digit          Against a stride whose open digit is n, the midpoint fails
                    earliest at the tick the run closes when n < 2k, and at the
                    tick the run passes 2k when n > 2k (for 0 < y < 1). The
                    mediant fails no earlier than tick (k+2)q + q'.
separator           The earliest failing tick of a figure is b*(v-u) + d*u,
                    where u/v is the fraction of least denominator strictly
                    between the figure's tail and the stride's tail.
logarithmic_figure  The number whose reading log2(1+x) lies midway between the
                    readings of the two ends is sqrt(N(N+1))/(b*d) - 1 with
                    N = d*(a+b). It is never a fraction, and distinct cells
                    share it. No two cells that share it share a tick. The
                    two integers N and b*d return the cell.
walk                The walk by 3/2 at each cut through tick 94.
reversed_digits     Reversing a list of digits leaves unchanged the three
                    numbers that weigh its cylinder under the logarithmic law
                    and under fair letters: N, q and the sum of the digits.
                    The length of the cylinder changes.
mean_factor         The factor 2(k+y)/(k+1+y) averaged over the words of one
                    depth, and over those whose open run has length one. Both
                    means lie between exact lower and upper sums against the
                    law of fair letters, in which every cell of depth n has
                    weight 1/2^n.
one_equation        f(x) = (f(l) + f(r))/2 at the cut x of a cell with ends l
                    and r. With Minkowski's function, computed here from
                    continued-fraction digits alone, the cut of every cell
                    satisfies it. By length only the root's cut does.
                    Completed digits send the tail 1/2 to the figure that
                    satisfies it for the value. On the walk by 3/2 the
                    reading of that figure becomes an end of the receiver's
                    enclosure at each cut.
"""

import itertools
import math
import random
from fractions import Fraction as Q
from math import floor

import sweep


def cell_of_word(word):
    a, b, c, d = 0, 1, 1, 1
    for letter in word:
        if letter == 0:
            c, d = a + c, b + d
        else:
            a, b = a + c, b + d
    return a, b, c, d


def completed_and_open(word):
    """Completed digits and the length of the open run, after one extra 0."""
    letters = [0] + list(word)
    runs = [[letters[0], 1]]
    for letter in letters[1:]:
        if letter == runs[-1][0]:
            runs[-1][1] += 1
        else:
            runs.append([letter, 1])
    return [length for _, length in runs[:-1]], runs[-1][1]


def continued_fraction(digits):
    """[0; d1, d2, ...]. The empty list is 0."""
    x = Q(0)
    for a in reversed(digits):
        x = 1 / (a + x)
    return x


def digits_of(x):
    """Digits of a fraction in (0, 1). The last digit is at least 2."""
    out = []
    while x != 0:
        x = 1 / x
        a = floor(x)
        out.append(a)
        x -= a
    return out


def last_two_denominators(digits):
    q_before, q = 0, 1
    for a in digits:
        q_before, q = q, a * q + q_before
    return q, q_before


def cell_map(cell, t):
    a, b, c, d = cell
    return (a + (c - a) * t) / (b + (d - b) * t)


def least_denominator_between(x, y):
    """The fraction of least denominator strictly between two distinct fractions."""
    low, high = min(x, y), max(x, y)
    a, b, c, d = 0, 1, 1, 0
    while True:
        m = Q(a + c, b + d)
        if m <= low:
            a, b = a + c, b + d
        elif m >= high:
            c, d = a + c, b + d
        else:
            return m


def figures(depth=12):
    count = 0
    for n in range(depth + 1):
        for word in itertools.product((0, 1), repeat=n):
            a, b, c, d = cell_of_word(word)
            D, k = completed_and_open(word)
            left, right = Q(a, b), Q(c, d)
            q, q_before = last_two_denominators(D)
            y = Q(q_before, q)
            assert {left, right} == {continued_fraction(D), continued_fraction(D + [k])}
            assert {b, d} == {q, k * q + q_before}
            assert Q(a + c, b + d) == continued_fraction(D + [k + 1])
            assert (left + right) / 2 == continued_fraction(D + [2 * k] + D[::-1])
            assert continued_fraction(D[::-1]) == y
            assert Q(2 * max(b, d), b + d) == 2 * (k + y) / (k + 1 + y)
            count += 1
    print("Figures of a cell as continued fractions of its completed digits and open run:")
    print(f"  {count} words to depth {depth}. The midpoint is the digits, twice the open run,")
    print(f"  then the digits reversed. The mediant is the digits, then the open run plus one.")


def weights(outer_depth=6, inner_depth=5):
    count = 0
    for n in range(outer_depth + 1):
        for outer in itertools.product((0, 1), repeat=n):
            image_of_unit = cell_of_word(outer)
            for m in range(inner_depth + 1):
                for inner in itertools.product((0, 1), repeat=m):
                    a, b, c, d = cell_of_word(inner)
                    A, B, C, D = cell_of_word(outer + inner)
                    assert cell_map(image_of_unit, Q(a, b)) == Q(A, B)
                    assert cell_map(image_of_unit, Q(c, d)) == Q(C, D)
                    for l, m_ in ((1, 1), (1, 2), (2, 1), (3, 5), (d, b)):
                        inside = Q(l * a + m_ * c, l * b + m_ * d)
                        assert cell_map(image_of_unit, inside) == Q(l * A + m_ * C, l * B + m_ * D)
                    assert (Q(A, B) + Q(C, D)) / 2 == Q(D * A + B * C, 2 * B * D)
                    count += 1
    print(f"Weights carried by a prefix: {count} pairs of an outer and an inner word. The same")
    print(f"  weights name the image point. The midpoint's weights are the two denominators crossed.")


def two_directions(largest_digit=5, length=3):
    count = 0
    for D in itertools.product(range(1, largest_digit + 1), repeat=length):
        D = list(D)
        q, q_before = last_two_denominators(D)
        p, p_before = continued_fraction(D).numerator, continued_fraction(D[:-1]).numerator
        y = Q(q_before, q)

        def value(t):
            return (p + p_before * t) / (q + q_before * t)

        ends = (value(Q(0)), value(Q(1)))
        best_tail = Q(q, 2 * q + q_before)
        assert best_tail == continued_fraction([2] + D[::-1]) == 1 / (2 + y)
        assert value(best_tail) == (ends[0] + ends[1]) / 2
        least = abs(ends[1] - ends[0]) / 2
        tail_report_scored_on_value = max(abs(value(Q(1, 2)) - e) for e in ends) / least
        value_report_scored_on_tail = max(best_tail, 1 - best_tail) / Q(1, 2)
        assert tail_report_scored_on_value == value_report_scored_on_tail == 2 * (1 + y) / (2 + y)
        count += 1
    print(f"Either best report where the other was wanted: {count} lists of {length} digits,")
    print(f"  the same factor 2(1+y)/(2+y) in both directions.")


def gaps(samples=2000, seed=3):
    rng = random.Random(seed)
    count = 0
    for _ in range(samples):
        word = [rng.randint(0, 1) for _ in range(rng.randint(0, 9))]
        a, b, c, d = cell = cell_of_word(word)
        t, s = Q(rng.randint(1, 96), 97), Q(rng.randint(1, 100), 101)
        rho, sigma = cell_map(cell, t), cell_map(cell, s)
        A, B = b * rho - a, c - d * rho
        assert A > 0 and B > 0 and d * A + b * B == 1
        assert rho == (B * a + A * c) / (B * b + A * d)
        assert t == A / (A + B) and A + B == 1 / (b + (d - b) * t)
        other = (b * sigma - a) + (c - d * sigma)
        assert abs(rho - sigma) == abs(t - s) * (A + B) * other
        count += 1
    print(f"Gap lengths: {count} strides. The tail is A/(A+B), and two strides differ by the")
    print(f"  difference of their tails times the product of their largest gaps A+B.")


def open_digit(samples=1500, seed=12):
    rng = random.Random(seed)
    generic = boundary = 0
    for _ in range(samples):
        D = [rng.randint(1, 4) for _ in range(rng.randint(0, 4))]
        k = rng.randint(1, 4)
        n = rng.randint(k, 3 * k + 2)
        later = [rng.randint(1, 5) for _ in range(8)] + [7]
        stride = continued_fraction(D + [n] + later)
        q, q_before = last_two_denominators(D)
        y = Q(q_before, q)
        horizon = 12 * ((3 * k + 4) * q + q_before)
        assert stride.denominator > horizon
        counts = [floor(tick * stride) for tick in range(horizon + 1)]
        midpoint_fails = sweep.exposure(continued_fraction(D + [2 * k] + D[::-1]), counts)
        mediant_fails = sweep.exposure(continued_fraction(D + [k + 1]), counts)
        if 0 < y < 1 and n != 2 * k:
            closes = (n + 1) * q + q_before
            passes_twice = (2 * k + 1) * q + q_before
            assert midpoint_fails == (closes if n < 2 * k else passes_twice)
            generic += 1
        else:
            boundary += 1
        if n >= k + 2:
            assert mediant_fails == (k + 2) * q + q_before
        elif n == k and later[0] >= 2:
            assert mediant_fails == (2 * k + 1) * q + 2 * q_before
        assert midpoint_fails is None or midpoint_fails >= (k + 1) * q + q_before
        assert mediant_fails is None or mediant_fails >= (k + 2) * q + q_before
    print(f"The open digit: {generic} strides with 0 < y < 1 and open digit other than 2k. The")
    print(f"  midpoint fails when the run closes short of 2k or passes 2k. {boundary} boundary")
    print(f"  cases were held only to the earliest ticks, (k+1)q+q' and (k+2)q+q'.")


def separator(samples=1500, seed=7):
    rng = random.Random(seed)
    count = 0
    for _ in range(samples):
        a, b, c, d = cell = cell_of_word([rng.randint(0, 1) for _ in range(rng.randint(0, 7))])
        figure_tail = Q(rng.randint(1, 30), 31)
        stride_tail = continued_fraction([rng.randint(1, 6) for _ in range(7)] + [9])
        figure, stride = cell_map(cell, figure_tail), cell_map(cell, stride_tail)
        between = least_denominator_between(figure_tail, stride_tail)
        u, v = between.numerator, between.denominator
        tick = b * (v - u) + d * u
        assert cell_map(cell, between) == least_denominator_between(figure, stride)
        assert cell_map(cell, between).denominator == tick < stride.denominator
        counts = [floor(n * stride) for n in range(tick + 1)]
        assert sweep.exposure(figure, counts) == tick
        count += 1
    print(f"Earliest failing tick from the two tails: {count} pairs of a figure and a stride,")
    print(f"  tick b(v-u)+du for the least-denominator fraction u/v between the tails.")


def logarithmic_figure(depth=10):
    by_number, names = {}, set()
    for n in range(depth + 1):
        for word in itertools.product((0, 1), repeat=n):
            a, b, c, d = cell_of_word(word)
            N = d * (a + b)
            assert N + 1 == b * (c + d)
            assert math.isqrt(N * (N + 1)) ** 2 != N * (N + 1)
            square = Q(N * (N + 1), (b * d) ** 2)
            assert square == (1 + Q(a, b)) * (1 + Q(c, d))
            by_number.setdefault(square, []).append(word)
            # The integers N and b*d say more than the number does. They return the cell.
            d_back = math.gcd(N, b * d)
            b_back = b * d // d_back
            a_back = N // d_back - b_back
            assert (a_back, b_back, (a_back * d_back + 1) // b_back, d_back) == (a, b, c, d)
            names.add((N, b * d))
    cells = sum(len(words) for words in by_number.values())
    assert len(names) == cells
    assert by_number[Q(2)][:2] == [(), (0, 1)]
    shared = [words for words in by_number.values() if len(words) > 1]
    pairs = at_one_tick = 0
    for words in shared:
        for one, other in itertools.combinations(words, 2):
            _, b1, _, d1 = cell_of_word(one)
            _, b2, _, d2 = cell_of_word(other)
            pairs += 1
            at_one_tick += max(b1, d1, b2, d2) < min(b1 + d1, b2 + d2)
    assert at_one_tick == 0
    sharing, root_two = sum(len(words) for words in shared), len(by_number[Q(2)])
    if depth == 10:
        assert (cells, len(by_number), len(shared), sharing, pairs, root_two) == (2047, 2009, 27, 65, 57, 6)
    print(f"Figure under the reading log2(1+x): irrational for all {cells} cells to depth {depth},")
    print(f"  with {len(by_number)} distinct values. {len(shared)} values are shared, by {sharing} cells")
    print(f"  in {pairs} pairs. {root_two} cells have sqrt(2) - 1, among them the unit cell and")
    print("  [1/3, 1/2]. No two cells that share a value share a tick. The integers N and")
    print("  b*d return every cell.")


def walk(ticks=700, last_cut=94):
    carries = sweep.walk_carries(Q(3, 2), ticks)
    counts = [0]
    for carry in carries:
        counts.append(counts[-1] + carry)
    cell, rows = sweep.ROOT, {}
    for n in range(1, last_cut + 1):
        cut = sweep.cut(cell, n, counts[n])
        if cut != cell:
            cell = cut
            b, d = cell[0].denominator, cell[1].denominator
            midpoint, mediant = sweep.report(cell), sweep.mediant(cell)
            rows[n] = (cell, digits_of(midpoint), digits_of(mediant), Q(2 * max(b, d), b + d),
                       sweep.exposure(midpoint, counts), sweep.exposure(mediant, counts))
    assert rows[12] == ((Q(7, 12), Q(3, 5)), [1, 1, 2, 4, 2, 2], [1, 1, 2, 3], Q(24, 17), 17, 29)
    assert {n: (r[4], r[5]) for n, r in rows.items()} == {
        2: (3, 5), 3: (53, 17), 5: (7, 12), 7: (41, 53), 12: (17, 29), 17: (41, 41),
        29: (53, 94), 41: (53, 359), 53: (94, 147), 94: (200, 200)}
    # The stride of the walk by 151/100 lies between [0; 1, 1, 2, 6] and [0; 1, 1, 2, 7].
    assert continued_fraction([1, 1, 2, 6]) == Q(19, 32) and 151 ** 32 > 2 ** 19 * 100 ** 32
    assert continued_fraction([1, 1, 2, 7]) == Q(22, 37) and 151 ** 37 < 2 ** 22 * 100 ** 37
    other = [0]
    for carry in sweep.walk_carries(Q(151, 100), 40):
        other.append(other[-1] + carry)
    assert sweep.exposure(Q(71, 120), other) == 27
    print("The walk by 3/2 at each cut: tick, cell, digits of the midpoint, digits of the")
    print("  mediant, the mediant's factor, and the earliest failing tick of each figure.")
    for n, (cell, mid, med, factor, mid_fails, med_fails) in rows.items():
        print(f"  {n:3d}  [{cell[0]}, {cell[1]}]  {mid}  {med}  {factor}  {mid_fails}  {med_fails}")


def reversed_digits(largest_digit=5, longest=4):
    def cylinder(D):
        ends = sorted((continued_fraction(D), continued_fraction(D[:-1] + [D[-1] + 1])))
        (a, b), (c, d) = ((e.numerator, e.denominator) for e in ends)
        assert b * c - a * d == 1
        return d * (a + b), last_two_denominators(D)[0], Q(1, b * d)

    count = changed = 0
    for n in range(1, longest + 1):
        for D in itertools.product(range(1, largest_digit + 1), repeat=n):
            D = list(D)
            forward, backward = cylinder(D), cylinder(D[::-1])
            assert forward[:2] == backward[:2]
            changed += forward[2] != backward[2]
            count += 1
    assert changed > 0
    print(f"Reversed digits: {count} lists. The integer N of the logarithmic weight log2(1+1/N)")
    print(f"  and the last denominator are unchanged. The length changes for {changed} lists.")


def mean_factor(depth=12, letter_depth=10, longest_run=40, samples=600, seed=5):
    def cells(n):
        level = [(0, 1, 1, 1)]
        for _ in range(n):
            level = [child for a, b, c, d in level
                     for child in ((a, b, a + c, b + d), (a + c, b + d, c, d))]
        return level

    def factor(k, y):
        return 2 * (k + y) / (k + 1 + y)

    level = cells(depth)
    lower = sum(factor(1, Q(a, b)) for a, b, _, _ in level) / 2 ** depth
    upper = sum(factor(1, Q(c, d)) for _, _, c, d in level) / 2 ** depth
    assert upper - lower == Q(1, 3 * 2 ** depth)
    assert Q(1194, 1000) < lower < upper < Q(1195, 1000)
    level = cells(letter_depth)
    low = high = Q(0)
    for k in range(1, longest_run + 1):
        low += sum(factor(k, Q(a, b)) for a, b, _, _ in level) / 2 ** (letter_depth + k)
        high += sum(factor(k, Q(c, d)) for _, _, c, d in level) / 2 ** (letter_depth + k)
    high += Q(2, 2 ** longest_run)
    assert Q(1358, 1000) < low < high < Q(1359, 1000)
    at_letter, at_digit = [], []
    for word in itertools.product((0, 1), repeat=depth):
        _, b, _, d = cell_of_word(word)
        at_letter.append(Q(2 * max(b, d), b + d))
        if completed_and_open(word)[1] == 1:
            at_digit.append(at_letter[-1])
    by_letter, by_digit = sum(at_letter) / len(at_letter), sum(at_digit) / len(at_digit)
    assert lower < by_digit < upper and low < by_letter < high
    print(f"Mean factor over the {len(at_letter)} words of depth {depth}: {float(by_letter):.5f}. Over the")
    print(f"  {len(at_digit)} of them whose open run has length one: {float(by_digit):.5f}.")
    print(f"  Sums against the law of fair letters: between {float(lower):.5f} and {float(upper):.5f}")
    print(f"  at a completed digit, and between {float(low):.4f} and {float(high):.4f} at a letter.")
    rng = random.Random(seed)
    total = terms = 0
    for _ in range(samples):
        q_before, q = 0, 1
        for i, a in enumerate(digits_of(Q(rng.getrandbits(300) | 1, 1 << 300))[:45]):
            q_before, q = q, a * q + q_before
            if i >= 10:
                total += factor(1, q_before / q)
                terms += 1
    print(f"  Display, a point drawn by length: {total / terms:.4f} at a completed digit over")
    print(f"  {terms} digits. Display, 2*log2(3/2) = {2 * math.log2(1.5):.4f}.")


def question_mark(x):
    """Minkowski's function at a fraction of [0, 1], as the signed sum over its
    continued-fraction digits. It uses no cell and no address."""
    total, position, sign = Q(0), 0, 1
    for a in digits_of(x):
        position += a
        total += sign * Q(2, 2 ** position)
        sign = -sign
    return total


def one_equation(depth=10, largest_digit=5, longest=3, last_cut=94):
    cells = 0
    for n in range(depth + 1):
        for word in itertools.product((0, 1), repeat=n):
            a, b, c, d = cell_of_word(word)
            left, right, mediant = Q(a, b), Q(c, d), Q(a + c, b + d)
            # Question-mark reading: the cell has arc 1/2^n and its cut is the forced figure.
            assert question_mark(right) - question_mark(left) == Q(1, 2 ** n)
            assert question_mark(mediant) == (question_mark(left) + question_mark(right)) / 2
            # Length: the cut is the forced figure at the root only.
            assert max(mediant - left, right - mediant) == Q(1, min(b, d) * (b + d))
            assert (mediant == (left + right) / 2) == (b == d) == (n == 0)
            cells += 1
    # Completed digits send the tail 1/2 to the forced figure of the value in the
    # question-mark reading, and never to the forced figure by distance.
    lists = 0
    for length in range(1, longest + 1):
        for D in itertools.product(range(1, largest_digit + 1), repeat=length):
            def value(t):
                for a in reversed(D):
                    t = 1 / (a + t)
                return t

            ends, half = (value(Q(0)), value(Q(1))), value(Q(1, 2))
            marks = (question_mark(ends[0]), question_mark(ends[1]))
            assert abs(marks[1] - marks[0]) == Q(1, 2 ** sum(D))
            assert question_mark(half) == (marks[0] + marks[1]) / 2
            assert half != (ends[0] + ends[1]) / 2
            lists += 1
    # The walk by 3/2. At each cut the forced report in the question-mark reading is the
    # reading of an end of the next cell. The midpoint is an end of the next cell only
    # at the root.
    counts = [0]
    for carry in sweep.walk_carries(Q(3, 2), last_cut):
        counts.append(counts[-1] + carry)
    cell, kept = sweep.ROOT, {}
    for n in range(1, last_cut + 1):
        new = sweep.cut(cell, n, counts[n])
        if new != cell:
            forced = (question_mark(cell[0]) + question_mark(cell[1])) / 2
            assert forced == question_mark(sweep.mediant(cell))
            assert forced in (question_mark(new[0]), question_mark(new[1]))
            assert (sweep.report(cell) in new) == (cell == sweep.ROOT)
            kept[n] = forced
            cell = new
    assert kept[17] == Q(39, 64) and kept[53] == Q(305, 512)
    # The cell after tick 12, named by the word 10011: its three weights and three figures.
    twelve = sweep.follow(sweep.ROOT, 0, sweep.walk_carries(Q(3, 2), 12))
    assert twelve == (Q(7, 12), Q(3, 5)) and cell_of_word((1, 0, 0, 1, 1)) == (7, 12, 3, 5)
    assert (sweep.report(twelve), sweep.worst(twelve, sweep.report(twelve))) == (Q(71, 120), Q(1, 120))
    assert (question_mark(twelve[0]), question_mark(twelve[1])) == (Q(19, 32), Q(5, 8))
    assert twelve[1] - twelve[0] == Q(1, 60)
    assert question_mark(twelve[1]) - question_mark(twelve[0]) == Q(1, 2 ** 5)
    assert (1 + twelve[1]) / (1 + twelve[0]) == Q(96, 95)
    assert sweep.mediant(twelve) == Q(10, 17)
    assert (1 + twelve[0]) * (1 + twelve[1]) == Q(38, 15)
    # After tick 17 the mediant is the upper end, and its reading is the upper end of the enclosure.
    seventeen = sweep.follow(sweep.ROOT, 0, sweep.walk_carries(Q(3, 2), 17))
    assert seventeen == (Q(7, 12), Q(10, 17))
    assert (question_mark(seventeen[0]), question_mark(seventeen[1])) == (Q(19, 32), Q(39, 64))
    print(f"One equation: on {cells} cells to depth {depth}, Minkowski's function at the cut is midway")
    print("  between its values at the two ends. By length the cut is midway at the root only.")
    print(f"  After {lists} lists of digits the value at the tail 1/2 is midway in Minkowski's")
    print(f"  function and never by length. On the walk by 3/2, at each of {len(kept)} cuts through")
    print(f"  tick {last_cut}, the value midway is the value at an end of the next cell.")


def main():
    figures()
    weights()
    two_directions()
    gaps()
    open_digit()
    separator()
    logarithmic_figure()
    walk()
    reversed_digits()
    mean_factor()
    one_equation()
    print("All tests passed.")


if __name__ == "__main__":
    main()
