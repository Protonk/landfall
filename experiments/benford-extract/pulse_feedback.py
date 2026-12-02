"""Terminal pulse feedback after the actual 01 issue. All arithmetic is exact."""

from argparse import ArgumentParser
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import chain
from math import isqrt

from rational_fit import Cursor, MidpointFit, Reading
from refinement import Piece, add_lengths, issue_01


def square_pulse(ratio, turn=2):
    squared = ratio * ratio
    return ("1", squared / turn) if squared >= turn else ("0", squared)


def measured_peg(piece):
    """Double the represented displacement. Recover its scale-one power for squaring."""
    peg = add_lengths(piece.length, piece.length)
    if peg.scale != 4 or peg.power <= 0:
        raise ValueError("expected the issued scale-four register")
    ratio = Q(isqrt(isqrt(peg.power.numerator)), isqrt(isqrt(peg.power.denominator)))
    if ratio**4 != peg.power or not 1 <= ratio < 2:
        raise ValueError("peg has no normalized rational fourth root")
    return peg, ratio


@dataclass(frozen=True)
class Plan:
    piece: Piece
    peg: Reading
    target_word: str
    clearance_word: str

    @property
    def feedback_depth(self):
        return len(self.clearance_word)


def prepare(piece, k):
    """Before travel, locate the target cell and its first later one bit."""
    if k < 0:
        raise ValueError("negative target horizon")
    peg, ratio = measured_peg(piece)
    bits = []
    for _ in range(k):
        bit, ratio = square_pulse(ratio)
        bits.append(bit)
    target_word = "".join(bits)
    target_address = int(target_word or "0", 2)
    address = target_address
    if ratio == 1:
        raise ValueError("target lies on the lower cell edge")
    while True:
        bit, ratio = square_pulse(ratio)
        bits.append(bit)
        address = 2*address + int(bit)
        if address >= (target_address << (len(bits)-k)) + 1:
            return Plan(piece, peg, target_word, "".join(bits))


def execute_motion(piece, vertices):
    """Eve executes her motion from the placed piece over the specified physical interval."""
    fit = MidpointFit(vertices)
    if Q(3, 2) not in vertices:
        raise ValueError("the right motion must retain the original parent")
    return fit.move(Cursor(Q(5, 4), piece.length), Q(1, 4)).reading


def observe_gap(arrival, peg, h):
    """Only the observer can divide these two registers. Only its word goes out."""
    gap = peg.minus(arrival)
    power, turn = gap.power, 1 << gap.scale
    bits = []
    for _ in range(h):
        bit, power = square_pulse(power, turn)
        bits.append(bit)
    return "".join(bits)


def select_correction(report):
    """The entire scalar-setting interface. No arrival, target, or partition input."""
    if any(bit not in "01" for bit in report):
        raise ValueError("expected a binary report")
    j = int(report or "0", 2)
    return Reading(Q(1 << j), 1 << len(report))


@dataclass(frozen=True)
class Score:
    position: Reading
    word: str
    word_agrees: bool
    contact: bool
    at_or_below: bool


def score(position, plan):
    word = position.word(len(plan.target_word))
    relative = position.minus(plan.peg)
    # A full turn has power 2^(D*n), including negative or zero n.
    a, b = relative.power.numerator, relative.power.denominator
    binary_power = a == (1 << (a.bit_length()-1)) and b == (1 << (b.bit_length()-1))
    exponent = a.bit_length() - b.bit_length()
    contact = binary_power and exponent % relative.scale == 0
    return Score(position, word, word == plan.target_word, contact, relative.power <= 1)


@dataclass(frozen=True)
class Flight:
    plan: Plan
    arrival: Reading
    report: str
    correction: Reading
    position: Reading
    scored: Score


def run(plan, vertices, *, score_before=False):
    arrival = execute_motion(plan.piece, vertices)
    early = score(arrival, plan) if score_before else None
    report = observe_gap(arrival, plan.peg, plan.feedback_depth)
    correction = select_correction(report)
    position = add_lengths(arrival, correction)
    return Flight(plan, arrival, report, correction, position,
                  early if score_before else score(position, plan))


def knots(t):
    """The family P_t, including its two endpoints without duplicate vertices."""
    if not 1 <= t <= Q(5, 4):
        raise ValueError("left knot outside the original half-cell")
    return tuple(sorted({Q(1), t, Q(3, 2), Q(2)}))


def rational_knot(n):
    return Q(5, 4) - Q(1, 4*(n+1))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--horizon", type=int, default=6)
    parser.add_argument("--knots", type=int, default=2, help="number of rational knots before the endpoint")
    args = parser.parse_args()
    if args.horizon < 0 or args.knots < 0:
        parser.error("horizon and knot count must be nonnegative")
    issue = issue_01()
    plan = prepare(issue.piece, args.horizon)
    print(f"issue={plan.piece.promised_word()}, peg={plan.peg.power} at scale {plan.peg.scale}, "
          f"target={plan.target_word}, clearance witness={plan.clearance_word}, h={plan.feedback_depth}")
    for t in chain(map(rational_knot, range(args.knots)), [Q(5, 4)]):
        flight = run(plan, knots(t))
        print(f"t={t}, gap report={flight.report}, rotate {int(flight.report, 2)}/{flight.correction.scale}, "
              f"score={flight.scored.word}, contact={flight.scored.contact}, at or below={flight.scored.at_or_below}")
    early = run(plan, knots(Q(5, 4)), score_before=True)
    print(f"score before correction={early.scored.word}, later position={early.position.word(args.horizon)}, "
          f"original piece={early.plan.piece.length.word(4)}")


if __name__ == "__main__":
    main()
