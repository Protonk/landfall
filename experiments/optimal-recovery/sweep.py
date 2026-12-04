"""Exact sweeps behind OPTIMAL-RECOVERY.md, written without the Lean definitions.

Run from the repository root with Python 3.9+:

    python3 -B experiments/optimal-recovery/sweep.py

A cell is a pair of fractions a/b < c/d with b*c - a*d = 1. Its midpoint is the
report. Every comparison uses exact fractions, except the final block on the
two-mark corrections, which is floating point and says so. Each block prints
what it counted. A failed comparison raises AssertionError.
"""

import math
from bisect import bisect_right
from fractions import Fraction as Q
from math import floor, gcd

ROOT = (Q(0), Q(1))


# The receiver, re-implemented here from its description.

def cut(cell, n, count):
    """Slopes of the cell whose count at tick n is `count`."""
    return (max(cell[0], Q(count, n)), min(cell[1], Q(count + 1, n)))


def advance(cell, n, carry):
    """One carry. The earlier count is recomputed from the left end and the tick."""
    return cut(cell, n + 1, floor(n * cell[0]) + carry)


def follow(cell, n, carries):
    for carry in carries:
        cell = advance(cell, n, carry)
        n += 1
    return cell


def report(cell):
    return (cell[0] + cell[1]) / 2


def decode(z):
    return (Q(z.numerator - 1, z.denominator), Q(z.numerator + 1, z.denominator))


def passes(z):
    left, right = decode(z)
    return z.denominator == 2 * left.denominator * right.denominator


def worst(cell, z):
    return max(abs(z - cell[0]), abs(z - cell[1]))


def slope_carries(rho, start, stop):
    return [floor((n + 1) * rho) - floor(n * rho) for n in range(start, stop)]


def walk_carries(m, ticks):
    """Multiply, compare with two, halve."""
    x, out = Q(1), []
    for _ in range(ticks):
        x *= m
        carry = int(x >= 2)
        if carry:
            x /= 2
        out.append(carry)
    return out


def farey(order):
    return sorted({Q(a, b) for b in range(1, order + 1) for a in range(b + 1)})


def cells_within_unit(bound, product=None):
    """Every cell inside [0, 1] with both denominators at most `bound`."""
    out = []
    for b in range(1, bound + 1):
        for d in range(1, bound + 1):
            if gcd(b, d) != 1 or (product is not None and b * d > product):
                continue
            a = 0 if b == 1 else (-pow(d, -1, b)) % b
            c = (1 + a * d) // b
            assert b * c - a * d == 1 and 0 <= a and c <= d
            out.append((Q(a, b), Q(c, d)))
    return out


def is_cell(cell):
    return cell[0].denominator * cell[1].numerator - cell[0].numerator * cell[1].denominator == 1


def mediant(cell):
    return Q(cell[0].numerator + cell[1].numerator, cell[0].denominator + cell[1].denominator)


def parents(x):
    """The cell whose mediant is the reduced fraction x, by one modular inverse."""
    u, v = x.numerator, x.denominator
    b = pow(u, -1, v) if v > 1 else 1
    a = (b * u - 1) // v
    return (Q(a, b), Q(u - a, v - b))


def round_trip(bound=60):
    cells = cells_within_unit(bound)
    reports = set()
    for cell in cells:
        z = report(cell)
        b, d = cell[0].denominator, cell[1].denominator
        assert z.denominator == 2 * b * d
        assert decode(z) == cell and passes(z)
        assert worst(cell, z) == Q(1, z.denominator) == Q(1, 2 * b * d)
        assert parents(mediant(cell)) == cell
        reports.add(z)
    assert len(reports) == len(cells)
    assert len({mediant(cell) for cell in cells}) == len(cells)
    print(f"{len(cells)} cells with denominators at most {bound}: the midpoint decodes to the cell,")
    print("  its denominator is the reciprocal of the worst error, and the mediant also")
    print("  returns the cell by one modular inverse.")


def receiver_test(bound=240):
    midpoints = {report(cell) for cell in cells_within_unit(bound // 2, product=bound // 2)}
    total = accepted = 0
    for v in range(1, bound + 1):
        for u in range(v + 1):
            if gcd(u, v) != 1:
                continue
            z = Q(u, v)
            total += 1
            accepted += passes(z)
            assert passes(z) == (z in midpoints), z
            left, right = decode(z)
            assert report((left, right)) == z
    print(f"{total} reduced fractions in [0, 1] with denominator at most {bound}: the receiver's test")
    print(f"  accepts {accepted}, exactly the midpoints of cells.")


def farey_cells(order):
    fractions = farey(order)
    return fractions, list(zip(fractions, fractions[1:]))


def carries_to_farey(max_tick=40, window=6):
    slopes = sorted({Q(a, b) for b in (7, 11, 13, 29, 53) for a in range(1, b)}
                    | {Q(7, 12), Q(10, 17), Q(71, 120), Q(239, 408), Q(101, 170), Q(0), Q(1, 97)})
    slopes = slopes[::3]
    sequences = {n: farey(n) for n in range(1, max_tick + 1)}
    cells_checked = handovers = 0
    for rho in slopes:
        carries = slope_carries(rho, 0, max_tick)
        held = [ROOT]
        for n in range(max_tick):
            held.append(advance(held[-1], n, carries[n]))
        for n in range(1, max_tick + 1):
            fractions = sequences[n]
            i = bisect_right(fractions, rho)
            neighbours = (fractions[i - 1], fractions[i])
            assert held[n] == neighbours, (rho, n)
            b, d = neighbours[0].denominator, neighbours[1].denominator
            assert is_cell(neighbours) and max(b, d) <= n < b + d
            cells_checked += 1
        for n in range(max_tick + 1):
            z = report(held[n])
            assert passes(z) and decode(z) == held[n]
            for later in range(n + 1, min(max_tick, n + window) + 1):
                assert follow(decode(z), n, carries[n:later]) == held[later]
                handovers += 1
    print(f"{len(slopes)} slopes through tick {max_tick}: at each of {cells_checked} ticks the receiver's cell is")
    print("  the pair of neighbours of the slope among fractions of denominator at most the tick,")
    print(f"  a cell whose denominators sum above the tick. {handovers} hand-overs from the fraction and")
    print("  the tick reproduce the later cell.")


def coarse_packets(max_order=40):
    earliest = None
    for order in range(1, max_order + 1):
        _, cells = farey_cells(order)
        by_width = {}
        for cell in cells:
            b, d = cell[0].denominator, cell[1].denominator
            by_width.setdefault(b * d, set()).add(b + d)
        clashes = {w: sorted(s) for w, s in by_width.items() if len(s) > 1}
        if clashes and earliest is None:
            earliest = (order, clashes)
    assert earliest is not None and earliest[0] == 10 and earliest[1] == {30: [11, 13]}, earliest
    _, cells = farey_cells(10)
    same = [cell for cell in cells if cell[0].denominator * cell[1].denominator == 30]
    shown = ", ".join(f"[{c[0]}, {c[1]})" for c in same)
    print("Half-width alone: horizon 10 is the earliest at which two cells have one half-width")
    print(f"  and different ticks for the next cut. The cells are {shown},")
    print("  with half-width 1/60 and next cuts at ticks 13, 11, 13, 11.")
    for order in (10, 20, 40):
        _, cells = farey_cells(order)
        mids = [report(cell) for cell in cells]
        digits = 1
        while len({floor(m * 2 ** digits) for m in mids}) < len(mids):
            digits += 1
        bits = max(m.numerator.bit_length() + m.denominator.bit_length() for m in mids)
        print(f"  horizon {order}: {len(cells)} cells, {digits} binary digits of the midpoint tell them apart,")
        print(f"    and the longest exact fraction takes {bits} bits")


def packet_growth(ticks=400):
    carries = walk_carries(Q(3, 2), ticks)
    cell, changes = ROOT, []
    for n, carry in enumerate(carries):
        new = advance(cell, n, carry)
        if new != cell:
            changes.append((n + 1, report(new)))
        cell = new
    assert [tick for tick, _ in changes][:8] == [2, 3, 5, 7, 12, 17, 29, 41]
    assert dict(changes)[12] == Q(71, 120) and dict(changes)[17] == Q(239, 408)
    print(f"Walk by 3/2 through tick {ticks}: the report changes at ticks")
    print("  " + ", ".join(str(tick) for tick, _ in changes))
    tick, z = changes[-1]
    bits = z.numerator.bit_length() + z.denominator.bit_length()
    print(f"  the report after tick {tick} is {z}, {bits} bits; after tick 12 it is 71/120, 14 bits.")


def convergent_prefix(digits):
    """H(t) = [0; a_1, ..., a_k + t] as (p, p', q, q') with H(t) = (p + p' t)/(q + q' t)."""
    p_prev, q_prev, p, q = 1, 0, 0, 1
    for a in digits:
        p_prev, q_prev, p, q = p, q, a * p + p_prev, a * q + q_prev
    return p, p_prev, q, q_prev


def digit_strings(length, largest):
    if length == 0:
        yield ()
        return
    for rest in digit_strings(length - 1, largest):
        for a in range(1, largest + 1):
            yield rest + (a,)


def composition(max_length=4, largest=6):
    prefixes = worse = 0
    top = Q(0)
    for length in range(1, max_length + 1):
        for digits in digit_strings(length, largest):
            p, p1, q, q1 = convergent_prefix(digits)
            assert abs(p * q1 - p1 * q) == 1 and q > 0 and 0 <= q1 <= q

            def value(t):
                return (p + p1 * t) / (q + q1 * t)

            image = tuple(sorted((value(Q(0)), value(Q(1)))))
            best = Q(q, 2 * q + q1)
            assert value(best) == report(image)
            assert worst(image, value(best)) == Q(1, 2 * q * (q + q1))
            assert value(Q(1, 2)) == mediant(image)
            assert worst(image, value(Q(1, 2))) == Q(1, q * (2 * q + q1))
            assert is_cell(image) and decode(report(image)) == image
            ratio = worst(image, value(Q(1, 2))) / worst(image, value(best))
            assert ratio == Q(2 * (q + q1), 2 * q + q1) <= Q(4, 3)
            assert (ratio == Q(4, 3)) == (q1 == q) and (ratio == 1) == (q1 == 0)
            for i in range(121):
                t = Q(i, 120)
                assert worst(image, value(t)) > worst(image, value(best)) or t == best
            top = max(top, ratio)
            worse += ratio > 1
            prefixes += 1
    print(f"{prefixes} continued-fraction prefixes of length at most {max_length}, digits at most {largest}:")
    print("  the best report after the prefix is the midpoint of its two end values, reached from")
    print("  the tail q/(2q+q'); the tail 1/2 is sent to their mediant, with worst error")
    print(f"  2(q+q')/(2q+q') times the least. It is worse for {worse} of them, and the largest factor is {top}.")

    cells = [cell for cell in cells_within_unit(8)]
    pairs = 0
    top = Q(0)
    for length in range(1, 4):
        for digits in digit_strings(length, 4):
            p, p1, q, q1 = convergent_prefix(digits)

            def value(t):
                return (p + p1 * t) / (q + q1 * t)

            for tail in cells:
                image = tuple(sorted((value(tail[0]), value(tail[1]))))
                assert is_cell(image) and decode(report(image)) == image
                through_decoding = report(tuple(sorted(value(end) for end in decode(report(tail)))))
                assert through_decoding == report(image)
                sent = value(report(tail))
                assert image[0] < sent < image[1]
                ratio = worst(image, sent) / worst(image, report(image))
                assert 1 <= ratio < 2
                top = max(top, ratio)
                pairs += 1
    print(f"{pairs} pairs of a tail cell and a prefix: decoding the tail's report, sending the two ends")
    print("  through and reporting their midpoint gives the least worst error. Sending the report")
    print(f"  itself through costs a factor of at most {top} ({float(top):.4f}) here, always below 2.")


def exposure(z, counts):
    """Earliest tick at which a figure fails the closed test 0 <= n*z - C_n <= 1."""
    for n in range(1, len(counts)):
        if not 0 <= n * z - counts[n] <= 1:
            return n
    return None


def survival(bound=7):
    """Worst-case earliest failure of a figure, over every slope of its cell."""
    figures_checked = 0
    for cell in cells_within_unit(bound):
        b, d = cell[0].denominator, cell[1].denominator
        horizon = 3 * (b + d)
        inside = sorted({Q(k, n) for n in range(1, horizon + 1) for k in range(n + 1)
                         if cell[0] <= Q(k, n) <= cell[1]})
        truths = [t for t in inside if t < cell[1]]
        figures = sorted({f for f in inside if f.denominator <= 2 * (b + d)} | {report(cell)})
        counts = {t: [floor(n * t) for n in range(horizon + 2)] for t in truths}
        for z in figures:
            ticks = [exposure(z, counts[t]) for t in truths]
            earliest = min(tick for tick in ticks if tick is not None)
            if z == report(cell):
                cut = mediant(cell)
                for t, first in zip(truths, ticks):
                    in_narrower_child = (b > d and t < cut) or (d > b and t >= cut)
                    assert (first == b + d) == in_narrower_child, (cell, t, first)
            if z == mediant(cell):
                assert earliest == b + d + min(b, d), (cell, z, earliest)
            else:
                assert earliest == b + d, (cell, z, earliest)
            figures_checked += 1
    walks = {m: [0] for m in (Q(3, 2), Q(151, 100))}
    for m, counts in walks.items():
        for carry in walk_carries(m, 60):
            counts.append(counts[-1] + carry)
    found = {(str(z), str(m)): exposure(z, walks[m]) for z in (Q(71, 120), Q(10, 17)) for m in walks}
    assert found == {("71/120", "3/2"): 17, ("71/120", "151/100"): 27,
                     ("10/17", "3/2"): 29, ("10/17", "151/100"): 22}, found
    print(f"Closed test of the carry-clock note, {figures_checked} figures in cells with denominators at most {bound}:")
    print("  against the least favourable slope of its cell, every figure but the mediant fails earliest")
    print("  at tick b+d, and the mediant fails earliest at tick b+d+min(b,d).")
    print("  In the cell [7/12, 3/5): 71/120 fails earliest at tick 17 on the walk by 3/2 and at tick 27")
    print("  on the walk by 151/100; the mediant 10/17 fails earliest at ticks 29 and 22.")


def two_mark_centres(m=5):
    """Floating point. The midpoint of the two corrections at each suffix of depth m."""
    def residual(j):
        t = j / 2 ** (m + 1)
        return math.log2(1 + t) - t

    tolerance = math.log2(9 / 8) / 4
    centres = [(residual(s) + residual(s + 2 ** m)) / 2 for s in range(2 ** m)]
    gaps = [abs(residual(s + 2 ** m) - residual(s)) for s in range(2 ** m)]
    assert abs(centres[0] - tolerance) < 1e-15 and abs(gaps[0] - 2 * tolerance) < 1e-15
    rising = sum(1 for x, y in zip(centres, centres[1:]) if y > x)
    ordered = sorted(centres)
    closest = min(y - x for x, y in zip(ordered, ordered[1:]))
    print(f"Floating point, two marks at depths 1 and {m + 1}: the midpoint correction rises over {rising}")
    print(f"  of the {2 ** m - 1} steps between suffixes and falls over the rest. The closest two midpoints")
    print(f"  differ by {closest:.2e}; the tolerance is {tolerance:.5f}. The smallest gap between")
    print(f"  the two corrections of one suffix is {min(gaps):.2e}.")


def main():
    round_trip()
    receiver_test()
    carries_to_farey()
    coarse_packets()
    packet_growth()
    composition()
    survival()
    two_mark_centres()
    print("All sweeps passed.")


if __name__ == "__main__":
    main()
