"""Finite checks for the compression study. Run with stock Python 3.9 or later."""

from bisect import bisect_left
from fractions import Fraction as F
from itertools import islice
from pathlib import Path
import sys

# The referee packet puts the paper's command-line checker at its root.
root = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(root / "paper" if (root / "paper/ruler_checks.py").is_file() else root))
from ruler_checks import FIFTHS, SIXTEENTHS, eligible_openings, exact_fifths


def cycles(grid):
    visited = set()
    for start in range(grid, 2 * grid):
        k = start
        path = {}
        while k not in visited and k not in path:
            path[k] = len(path)
            k = 3 * k // (4 if 3 * k >= 4 * grid else 2)
        if k in path:
            yield list(path)[path[k]:]
        visited.update(path)


def fifth(x):
    wrap = 3 * x >= 4
    return 3 * x / (4 if wrap else 2), wrap


def check_ranks():
    laps = probes = 0
    for grid in range(1, 121):
        for lap in cycles(grid):
            laps += 1
            period = len(lap)
            wraps = sum(3 * k >= 4 * grid for k in lap)
            keys = sorted(F(k, grid) for k in lap)
            assert 2**(period + wraps) < 3**period < 2**(period + wraps + 1)
            # Invert each exact fifth to find every cut of the second rank.
            cuts = sorted({F(1), F(4, 3), F(2), *keys,
                           *(s * (4 if s < F(3, 2) else 2) / 3 for s in keys)})
            for lo, hi in zip(cuts, cuts[1:]):
                for x in (lo, (lo + hi) / 2):
                    y, wrapped = fifth(x)
                    paid = bisect_left(keys, y) - bisect_left(keys, x) + period * wrapped
                    assert paid in (wraps, wraps+1)
                    probes += 1
            for i, k in enumerate(lap):
                r = bisect_left(keys, F(k, grid))
                s = bisect_left(keys, F(lap[(i + 1) % period], grid))
                assert s - r + period * (3 * k >= 4 * grid) == wraps
    print(f"Grids 1–120: {laps} primitive laps, {probes} exact replay probes.")


def check_board():
    marks = {1 + F(j, 16): r for j, r in enumerate(SIXTEENTHS)}
    arrivals = [x for x, _ in islice(exact_fifths(), 47)]

    def pin(x, reading):
        assert marks.setdefault(x, reading) == reading

    for x, reading in zip(arrivals, FIFTHS):
        pin(x, reading)
    for tick in (30, 42):
        for i, reading in enumerate((24, 4, 32, 13, 40, 21)):
            pin(arrivals[tick + i - 1], reading)
    readings = [marks[x] for x in sorted(marks)]
    assert readings == sorted(readings)
    assert 13 * arrivals[29] / 256 < F(3, 40) < F(7, 93) < 13 * arrivals[41] / 256
    assert 2**3 * 243**40 < 256**40 and 256**93 < 2**7 * 243**93
    print("One optimal ruler, two opposite winners: ticks 30 and 42 share six readings.")


def check_tag_order():
    openings = list(islice(eligible_openings(), 7))
    words = []
    for _, x in (openings[1], openings[6]):
        word = []
        for _ in range(6):
            if x >= F(4, 3):
                word.append("G")
                x *= F(3, 4)
            else:
                word.append("H")
                x *= F(9, 8)
        words.append("".join(word))
    assert words == ["GHHHGH", "GHHGHH"]
    assert 14 * 52 == 728 < 729
    assert 14 * 13 * 243 + 91 * 13**2 == 59605 > 59049 == 243**2
    print("Same counts and same last tag, opposite actual winners:", *words)


def log_bounds(z, terms=80):
    """Enclose ln((1+z)/(1-z)) by summing positive terms and bounding the tail."""
    total = sum(2 * z**(2*i + 1) / (2*i + 1) for i in range(terms))
    exponent = 2 * terms + 1
    tail = 2 * z**exponent / (exponent * (1 - z*z))
    return total, total + tail


def compare_waits():
    a, b = log_bounds(F(13, 499))  # ln(256/243)
    c, d = log_bounds(F(1, 3))     # ln(2)
    log_lo, log_hi = a / d, b / c
    tie_lo, tie_hi = 256 * log_lo / 13, 256 * log_hi / 13
    cut = left = F(1)
    right = F(3, 2)
    cells = []
    for _ in range(187):
        if cut < tie_lo:
            left = max(left, cut)
        else:
            assert tie_hi < cut
            right = min(right, cut)
        cells.append((left, right))
        cut *= F(4, 3) if cut < F(9, 8) else F(8, 9)
    assert all(cell == (F(262144, 177147), F(3, 2)) for cell in cells[7:31])
    assert cells[31] == (cells[7][0], F(2**83, 3**52))
    assert all(hi == F(3, 2) for _, hi in cells[:31])
    first_closing = next(tick for tick, x in eligible_openings() if x >= cells[31][1])
    assert first_closing == 307
    print(f"First possible closing verdict: report 31, reached from root tick {first_closing}.")
    waits = []
    for tick, x in islice(eligible_openings(), 7):
        first = next(m - 3 for m in range(3, len(cells))
                     if not cells[m][0] <= x < cells[m][1])
        factor = lo = F(1)
        hi = F(3, 2)
        for m in range(1, len(cells)):
            factor *= F(3, 4) if factor * x >= F(4, 3) else F(9, 8)
            lo, hi = max(lo, 1/factor), min(hi, F(3, 2) / factor)
            if m < 3:
                continue
            denom = 2**(8 + m - 3)
            k = int(log_lo * denom)
            # Certify the same dyadic edges as the scheduled power-test receiver.
            assert k <= log_lo * denom < log_hi * denom < k + 1
            if 13 * hi / 256 <= F(k, denom) or F(k + 1, denom) <= 13 * lo / 256:
                break
        else:
            raise AssertionError("receiver still waiting")
        waits.append((tick, first, m - 3))
    assert waits == [(6, 4, 7), (11, 1, 1), (18, 4, 7), (23, 1, 1),
                     (30, 4, 7), (35, 1, 1), (42, 183, 183)]
    print("Root tick, earliest decision, scheduled decision:", *waits)
    totals = [sum(min(row[j], 10) for row in waits) for j in (1, 2)]
    assert totals == [25, 34]
    print("Strokes at width ten:", *totals)
    return cells


def count_columns(cells):
    openings = list(islice((x for x, wraps in exact_fifths() if wraps), 9126))
    rows = sorted(x for x in openings if x >= F(4, 3))
    assert len(rows) == 2651
    for q, expected in [(24, 3308), (179, 10294)]:
        columns = []
        for m in range((q + 3) // 4, q // 2 + 1):
            lo, hi = cells[m]
            columns.append(bisect_left(rows, hi) - bisect_left(rows, lo))
        assert sum(columns) == expected
        print(f"q={q}, {len(columns)} columns: {sum(columns)} strokes on {len(rows)} rows.")


if __name__ == "__main__":
    check_ranks()
    check_board()
    check_tag_order()
    count_columns(compare_waits())
