"""Exact experiments for SILENT-MOVES.md. Run with python3 -B."""

from fractions import Fraction as F
from functools import cache

from chase_witnesses import A, PIECE, Reading, affine, guarded_offset, prefixes, reading, walk


FACTOR = F(3, 2)
SPLIT = F(256, 243)
MOVES_PER_REPORT = {"G": 1, "H": 2}


def halving_reports(actions, previous_halved=True):
    """Input is local to Eve. Dido receives only H or G, never a blank."""
    for carry in actions:
        if carry is None:  # an entirely idle annotation, with no multiplication
            continue
        if carry:
            yield "G" if previous_halved else "H"
        previous_halved = bool(carry)


def charged_moves(reports):
    return sum(MOVES_PER_REPORT[report] for report in reports)


def audit_at_return(reports, later_tags, piece):
    """Open at the first G and settle at the named later G. None means still pending."""
    if later_tags < 1:
        raise ValueError("choose a positive number of later returns")
    opened = False
    k, g = 0, 0
    for report in reports:
        if report not in MOVES_PER_REPORT:
            raise ValueError("expected a halving report")
        if not opened:
            opened = report == "G"
            continue
        k += 1
        g += int(report == "G")
        if g == later_tags:
            d = 2 * k - g
            return k, d, d * piece - k
    return None


@cache
def between_marked_halvings(halvings):
    """Decode using just K and two gate notices. Check the strict lower and upper bounds."""
    turns = 2**halvings
    low, high = 0, 2 * halvings + 1  # (3/2)^2 > 2
    while low < high:
        mid = (low + high) // 2
        if A * FACTOR**mid > turns:
            high = mid
        else:
            low = mid + 1
    if FACTOR**low < A * turns and turns < A * FACTOR**low:
        return low
    raise ValueError("halving count incompatible with two marked endpoints")


def order_at_three(q):
    if q <= 0:
        raise ValueError("expected a positive ratio")

    def power(n):
        k = 0
        while n % 3 == 0:
            k += 1
            n //= 3
        return k
    return power(q.numerator) - power(q.denominator)


def restraint():
    def cell(word):
        left = list(prefixes(word))[-1]
        return left, left + F(1, 2**len(word))

    before, after = cell("01"), cell("010")
    assert before == (F(5, 4), F(3, 2)) and after == (F(5, 4), F(11, 8))
    assert reading(before[0], 1, affine) == reading(after[0], 1, affine)
    assert after[1]**2 < 2 < before[1]**2
    # The same continuation still exposes the difference at a finite point.
    assert list(prefixes("0111"))[-1]**2 > 2 > list(prefixes("01011"))[-1]**2
    print("The zero after 01 holds the mark and rules out all completions above sqrt(2).")

    # Fractions of the current interval discarded by two successive restraints.
    for i in range(8):
        for j in range(8):
            first = 1 - F(1, 2**i)
            second = 1 - F(1, 2**j)
            assert first + (1 - first) * second == 1 - F(1, 2**(i + j))
    print("One block 00 and two successive zero restraints each discard 3/4 of the starting width.")


def local_encounter():
    # Alice arrives at the peg and stays. Eve starts there and withdraws.
    # Each log has one local event. Compare the two orders consistent with both logs.
    def visit(order):
        eve_at_peg = True
        logs = {"Alice": [], "Eve": []}
        for action in order:
            if action == "arrive":
                logs["Alice"].append(action)
                contact = eve_at_peg
            else:
                logs["Eve"].append(action)
                eve_at_peg = False
        return logs, contact

    first, contact = visit(["arrive", "withdraw"])
    second, miss = visit(["withdraw", "arrive"])
    assert first == second and contact and not miss
    print("Both local logs agree. Occupancy at Alice's arrival depends on the order at the shared peg.")


def check_returns():
    positions, carries, turns = walk(FACTOR, 400)
    marked = [n for n in range(2, len(positions)) if carries[n - 1] and carries[n - 2]]
    halves = [n for n, carry in enumerate(carries, 1) if carry]
    assert marked == [n for n in range(2, len(positions)) if positions[n] < A]
    assert marked[:3] == [7, 12, 19]
    # A receiver newly handed an untagged halving hears the same next H in both cases.
    assert halves[:4] == [2, 4, 6, 7]
    assert sum(carries[2:4]) == sum(carries[6:7]) == 1
    assert (positions[2], positions[3]) == (F(9, 8), F(27, 16))
    assert list(halving_reports(carries[2:3])) == list(halving_reports([])) == []
    assert list(halving_reports(carries[2:4])) == ["H"]

    for i, j in zip(marked, marked[1:]):
        reports = "".join(halving_reports(carries[i:j]))
        if positions[i] < SPLIT:
            assert (reports, j - i, positions[j] / positions[i]) == ("HHHG", 7, F(2187, 2048))
        else:
            assert (reports, j - i, positions[j] / positions[i]) == ("HHG", 5, F(243, 256))
    # The equality case at the split is in the short branch. This point does
    # not occur on the dyadic orbit, so run the physical rule from it separately.
    x, actions = SPLIT, []
    for _ in range(5):
        x *= FACTOR
        actions.append(x >= 2)
        if actions[-1]:
            x /= 2
    assert x == 1 and "".join(halving_reports(actions)) == "HHG"

    for i in halves:
        for j in halves:
            if j < i:
                continue
            reports = list(halving_reports(carries[i:j]))
            assert charged_moves(reports) == j - i
            assert 2 * len(reports) - reports.count("G") == j - i
    for k, i in enumerate(marked):
        for j in marked[k:]:
            assert between_marked_halvings(turns[j] - turns[i]) == j - i
    assert between_marked_halvings(3) == 5 and between_marked_halvings(4) == 7
    # Arbitrarily padding a genuine segment gives Dido exactly the same reports.
    actions = carries[7:12]
    padded = [None, *actions[:3], None, None, *actions[3:], None]
    assert list(halving_reports(actions)) == list(halving_reports(padded)) == list("HHG")
    for i, j in ((2, 4), (6, 7), (7, 12), (12, 19), (7, 125)):
        ratio = positions[j] / positions[i]
        assert order_at_three(ratio) == order_at_three(ratio * 2**13) == j - i
    print("Between marked returns HHG and HHHG account for five and seven multiplications.")

    # Dido starts at a genuine marked event. She never receives these audit indices.
    verdict = audit_at_return(halving_reports(carries, previous_halved=False), 20, PIECE)
    assert verdict == (69, 118, F(2051, 4096))
    start, end = marked[0], marked[20]
    assert audit_at_return(halving_reports(carries[:end-1], previous_halved=False), 20, PIECE) is None
    reports = list(halving_reports(carries[start:end]))
    k = len(reports)
    d = charged_moves(reports)
    assert (start, end, k, reports.count("G"), d) == (7, 125, 69, 20, 118)
    assert d == between_marked_halvings(k)
    assert d * PIECE - k == F(2051, 4096) > F(1, 2)
    for n in marked[1:20]:
        assert abs((n - start) * PIECE - (turns[n] - turns[start])) < F(1, 2)
    held = reading(positions[7], 1, guarded_offset)
    arrival = reading(positions[12], 1, guarded_offset)
    assert arrival - held + 3 != 5 * PIECE
    print(f"Through the twentieth later G, {k} halving reports account for {d} multiplications.")
    print("The stored piece requires a phase difference of 2051/4096 between two marks in [0,1/2).")


def weighted_returns():
    # A Reading(p, s) represents log2(p)/s. All comparisons use rational powers.
    positions, carries, _ = walk(FACTOR, 400)
    halves = [n for n, carry in enumerate(carries, 1) if carry]
    weights = {"G": Reading(F(3), 2), "H": Reading(F(9, 2), 2)}
    marks = {n: Reading(2 * positions[n]**2, 4) for n in halves}
    for i, j in zip(halves, halves[1:]):
        report, = halving_reports(carries[i:j])
        lifted = 2**4 * marks[j].at_scale(4) / marks[i].at_scale(4)
        assert lifted == weights[report].at_scale(4)
    for n in halves:
        assert marks[n].word(1) == Reading(positions[n], 1).word(1)
    assert positions[2] == A and marks[2].word(2) == "01" and Reading(A, 1).word(2) == "00"
    print("The competing event weights preserve every sampled one-bit point word. "
          "At 9/8 the two-bit words are 01 and 00.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to check the assertions.")
    restraint()
    local_encounter()
    check_returns()
    weighted_returns()
