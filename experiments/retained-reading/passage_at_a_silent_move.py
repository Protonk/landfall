"""Exact event trace for PASSAGE-AT-A-SILENT-MOVE.md. All registers encode 2^phase."""
from dataclasses import dataclass
from fractions import Fraction as F

from silent_moves import FACTOR, Reading, charged_moves, halving_reports, walk


def lower(x):
    return x if x <= FACTOR else FACTOR + 2 * (x - FACTOR) ** 2


def upper(x):
    return 2 * x - lower(x)


def passages(a, b, peg):
    """Count peg * 2^k in (a,b] for a continuous forward traversal."""
    assert 0 < a <= b and peg > 0
    return Reading(b / peg, 1).lifted_cell(0) - Reading(a / peg, 1).lifted_cell(0)


class Marker:
    """Numerical model of the marker and the physical copy placement."""

    def __init__(self, here, piece):
        self.here = here
        self.piece = piece
        self.peg = None

    def place_copy(self):
        self.peg = self.here * self.piece

    def traverse_to(self, arrival, strike):
        for _ in range(passages(self.here, arrival, self.peg)):
            strike()
        self.here = arrival


class PassageLatch:
    """Under the proposed coupling, strikes and move closures act at the marker."""

    def __init__(self, place_copy):
        self.place_copy = place_copy
        self.hit = False
        self.all_reached = True
        self.place_copy()

    def strike(self):
        self.hit = True

    def close_move(self, halved):
        self.all_reached &= self.hit
        self.hit = False
        if halved:
            return self.all_reached
        self.place_copy()
        return None


@dataclass(frozen=True)
class ReturnRecord:
    piece: F
    opening: F
    closing: F
    tag: str

    def span_exact(self):
        return 2 * self.closing == self.opening * self.piece ** charged_moves([self.tag])


def settle(record, all_reached):
    """The enriched receiver takes exactly the old return record and one bit."""
    return record.span_exact() and all_reached


@dataclass
class Trial:
    record: ReturnRecord
    pegs: list
    inputs: list
    hits: list
    messages: list


def next_return(h, piece, positions, carries, opening):
    """Verifier driving the proposed device. Only a halving delivers a message."""
    assert carries[opening - 1]
    start = h(positions[opening])
    marker = Marker(start, piece)  # The opening mark sets the local lift.
    latch = PassageLatch(marker.place_copy)
    pegs, inputs, hits, messages = [], [], [], []
    for n in range(opening, len(carries)):
        halved = carries[n]
        arrival = h(positions[n + 1])
        pegs.append(marker.peg)
        inputs.append(arrival)
        marker.traverse_to(arrival * 2**halved, latch.strike)
        hits.append(latch.hit)  # Diagnostic tap before closing the old test.
        messages.append(latch.close_move(halved))
        if halved:
            (tag,) = halving_reports(carries[opening:n + 1])
            return Trial(ReturnRecord(piece, start, arrival, tag), pegs, inputs, hits, messages)
    raise ValueError("the supplied walk ends before the next halving")


def run():
    positions, carries, _ = walk(FACTOR, 7)
    assert positions[2:5] == [F(9, 8), F(27, 16), F(81, 64)]
    assert carries[1:4] == [1, 0, 1] and carries[5:7] == [1, 1]
    names = ["Lower bend", "Logarithm", "Upper bend"]
    # Issue each piece at the first advance and carry it into both trials.
    installations = [(h, h(positions[1]) / h(positions[0])) for h in (lower, lambda x: x, upper)]
    trials = [next_return(h, piece, positions, carries, 2) for h, piece in installations]
    common = ReturnRecord(FACTOR, F(9, 8), F(81, 64), "H")
    fixed_two = common.opening * common.piece**2
    assert all(t.record == common and t.record.span_exact() for t in trials)
    assert [t.inputs[0] for t in trials] == [F(n, 128) for n in (201, 216, 231)]
    assert [t.pegs for t in trials] == [[F(27, 16), F(n, 256)] for n in (603, 648, 693)]
    assert fixed_two == 2 * common.closing == F(81, 32)
    for trial in trials:
        mid = trial.inputs[0]
        assert passages(common.opening, mid, fixed_two) == 1
        assert passages(mid, 2 * common.closing, fixed_two) == 1
    assert [t.hits for t in trials] == [[False, True], [True, True], [True, False]]
    assert [t.messages for t in trials] == [[None, False], [None, True], [None, False]]
    assert [settle(t.record, t.messages[-1]) for t in trials] == [False, True, False]

    print("Endpoint receiver (all three). Registers are powers of two.")
    print(f"  Piece {common.piece}, opening {common.opening}, report H, closing {common.closing}.")
    print(f"  Two-copy target {fixed_two} equals the lifted finish. Span exact: yes.")
    print("  Left at that fixed phase, a peg fires once on each move for all three readings.")
    print("Diagnostic at the device. The first peg is 27/16. Nothing is sent at the silent close.")
    for name, t in zip(names, trials):
        first, second = ("hit" if hit else "miss" for hit in t.hits)
        print(f"  {name}: close {first}; copy from {t.inputs[0]} to {t.pegs[1]}; close {second}.")
    print("Enriched receiver. Each H delivers the endpoint record above plus all-reached.")
    for name, t in zip(names, trials):
        bit = t.messages[-1]
        print(f"  {name}: {int(bit)}; individual moves both exact: {settle(t.record, bit)}.")

    # An actual one-move return exercises the same closure and aggregation.
    for h, piece in installations:
        single = next_return(h, piece, positions, carries, 6)
        assert single.record.tag == "G" and single.messages == [True]
        assert settle(single.record, single.messages[0])
    print("At the G from tick 6 to 7, one move closes and all three readings settle.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    run()
