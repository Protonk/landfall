"""Continuations of one issued 01 release. All stored numbers are rational."""

from dataclasses import dataclass
from fractions import Fraction as Q
from math import isqrt, lcm
from typing import Tuple

from rational_fit import MidpointFit, Reading, Release, first_release


P0 = (Q(1), Q(3, 2), Q(2))
P1 = (Q(1), Q(5, 4), Q(3, 2), Q(7, 4), Q(2))


def add_lengths(left, right):
    scale = lcm(left.scale, right.scale)
    return Reading(left.at_scale(scale) * right.at_scale(scale), scale)


@dataclass(frozen=True)
class Piece:
    length: Reading
    horizon: int

    def promised_word(self):
        return self.length.word(self.horizon)


@dataclass(frozen=True)
class NativeCertificate:
    first: Q
    last: Q
    word: str
    remainder: Q

    def valid(self):
        if self.first <= 0 or not self.first <= self.last < 2*self.first:
            return False
        if any(bit not in "01" for bit in self.word):
            return False
        address = int(self.word or "0", 2)
        power = (self.last / self.first) ** (1 << len(self.word))
        return 1 <= self.remainder < 2 and power == 2**address * self.remainder

    @classmethod
    def certify(cls, first, last, issued):
        first, last = Q(first), Q(last)
        if first <= 0 or not first <= last < 2*first:
            raise ValueError("native comparison requires a normalized positive ratio")
        word = issued.promised_word()
        ratio = last / first
        remainder = ratio ** (1 << len(word)) / 2**int(word or "0", 2)
        cert = cls(first, last, word, remainder)
        if not cert.valid():
            raise ValueError("issued word fails the native endpoint comparison")
        return cert

    def extends(self, earlier):
        return (self.first == earlier.first and self.last == earlier.last
                and self.word.startswith(earlier.word) and earlier.valid() and self.valid())

    def extend(self, horizon):
        if not self.valid() or horizon < len(self.word):
            raise ValueError("invalid native certificate or shorter requested horizon")
        word, remainder = self.word, self.remainder
        while len(word) < horizon:
            remainder *= remainder
            carry = remainder >= 2
            word += "1" if carry else "0"
            if carry:
                remainder /= 2
        extended = NativeCertificate(self.first, self.last, word, remainder)
        if not extended.extends(self):
            raise ArithmeticError("native extension failed verification")
        return extended


@dataclass(frozen=True)
class Issue:
    """The producer's retained knots and partition accompany two distinct handoffs."""

    partition: Tuple[Q, ...]
    knots: Release
    piece: Piece
    native: NativeCertificate


def issue_01():
    fit = MidpointFit(P0)
    knots = first_release(fit, "01", 3)
    piece = Piece(knots.measured(), knots.horizon)
    native = NativeCertificate.certify(knots.first.x, knots.last.x, piece)
    return Issue(P0, knots, piece, native)


def midpoint_factor(a, b):
    return ((a+b)/2)**2 / (a*b)


@dataclass(frozen=True)
class CorrectedPiece:
    original: Piece
    correction: Reading
    total: Reading


def correct_midpoint(piece, cell_ratio):
    """Given provenance that the old piece traversed half of this cell."""
    if cell_ratio <= 1 or piece.length.minus(Reading(cell_ratio**2, 4)).power != 1:
        raise ValueError("old displacement disagrees with the indicated half-cell")
    factor = midpoint_factor(Q(1), cell_ratio)
    delta = Reading(factor**2, 4)
    return CorrectedPiece(piece, delta, add_lengths(piece.length, delta))


def recover_cell_ratio(piece):
    """Given the left-half provenance, extract r from a visible scale-four r²."""
    if piece.length.scale != 4 or piece.length.power <= 1:
        raise ValueError("expected a positive half-cell displacement at scale four")
    power = piece.length.power
    ratio = Q(isqrt(power.numerator), isqrt(power.denominator))
    if ratio**2 != power:
        raise ValueError("stored power is not a rational square")
    return ratio


@dataclass(frozen=True)
class Refinement:
    issued: Issue
    partition: Tuple[Q, ...]
    corrected: CorrectedPiece
    bias_change: Reading
    new_root: Reading
    new_endpoint: Reading
    observed_word: str


def insert_released_midpoint(issued, vertices, horizon):
    """A later partition event at the same two physical coordinates."""
    if horizon < 0:
        raise ValueError("negative pulse horizon")
    vertices = tuple(Q(x) for x in vertices)
    old = issued.partition
    if (vertices != tuple(sorted(set(vertices))) or not set(old) <= set(vertices)
            or vertices[0] != old[0] or vertices[-1] != old[-1]):
        raise ValueError("expected a nested refinement on the same binade")
    first, last = issued.knots.first, issued.knots.last
    a, b = old[:2]
    if first.x != a or 2*last.x != a+b or last.x not in vertices:
        raise ValueError("the tied root-to-midpoint interval must end at an inserted vertex")
    if issued.knots.measured().minus(issued.piece.length).power != 1:
        raise ValueError("saved raw knots disagree with the issued displacement")
    corrected = correct_midpoint(issued.piece, b/a)
    new_bias = max(midpoint_factor(u, v) for u, v in zip(vertices, vertices[1:]))
    bias_change = Reading(new_bias, 4).minus(first.reading)
    root = add_lengths(first.reading, bias_change)
    endpoint = add_lengths(add_lengths(last.reading, corrected.correction), bias_change)
    observed = endpoint.minus(root).word(horizon)
    return Refinement(issued, vertices, corrected, bias_change, root, endpoint, observed)


def registered_bit(length, peg):
    """Registered.read 1 4 peg, with the peg explicitly supplied."""
    if not 0 <= peg < 16:
        raise ValueError("peg outside the 16-cell grid")
    shift = Reading(Q(2)**peg, 16)
    return add_lengths(length, shift).word(1)


def main():
    issued = issue_01()
    print(f"issued 01: raw {issued.knots.first.reading.power} -> {issued.knots.last.reading.power}, "
          f"piece={issued.piece.length.power}, promise={issued.piece.promised_word()}, "
          f"native remainder={issued.native.remainder}")

    native = issued.native.extend(4)
    update = insert_released_midpoint(issued, P1, 4)
    print(f"native extension: target {native.first} -> {native.last}, "
          f"word={native.word}, remainder={native.remainder}")
    print(f"relative correction={update.corrected.correction.power}, "
          f"bias transport={update.bias_change.power}, "
          f"new raw {update.new_root.power} -> {update.new_endpoint.power}, word={update.observed_word}")
    mixed = update.new_endpoint.minus(issued.knots.first.reading)
    print(f"new endpoint / old root={mixed.power}, words={mixed.word(3)}, {mixed.word(4)}")
    fixed_bias = add_lengths(issued.knots.last.reading, update.corrected.correction)
    relative = fixed_bias.minus(issued.knots.first.reading)
    print(f"old bias throughout: raw endpoint={fixed_bias.power}, relative={relative.power}, "
          f"words={relative.word(3)}, {relative.word(4)}")
    for name, length in (("frozen", issued.piece.length), ("corrected", update.corrected.total)):
        two = add_lengths(length, length)
        print(f"{name}={length.power}, words={length.word(3)}, {length.word(4)}, "
              f"two-copy words={two.word(2)}, {two.word(3)}, peg 3/16={registered_bit(length, 3)}")


if __name__ == "__main__":
    main()
