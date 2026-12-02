"""Exact terminal translations and continuous sweep verdicts after the original 01 issue."""

from dataclasses import dataclass
from fractions import Fraction as Q
from math import isqrt

from pulse_feedback import knots, measured_peg
from rational_fit import Cursor, MidpointFit, Reading
from refinement import Piece, add_lengths, issue_01


MID = Q(5, 4)
PARENT = Q(3, 2)


def pair(a, b):
    """Mathlib Nat.pair on nonnegative integers."""
    return b*b + a if a < b else a*a + a + b


def unpair(n):
    side = isqrt(n)
    offset = n - side*side
    return (offset, side) if offset < side else (side, offset-side)


def frame(n):
    """Tag each low-to-high payload bit with 1. A 0 tag terminates the packet."""
    bits = format(n, "b")[::-1] if n else ""
    return "".join("1"+bit for bit in bits) + "0"


def read_frame(bits):
    payload = 0
    for i in range(0, len(bits), 2):
        if bits[i] == "0":
            return payload, bits[i+1:]
        if bits[i] != "1" or i+1 == len(bits) or bits[i+1] not in "01":
            break
        payload |= int(bits[i+1]) << (i//2)
    raise ValueError("incomplete or invalid binary frame")


def encode_bracket(a, b):
    """One self-delimiting bit string encoding two reduced positive rationals."""
    left = pair(a.numerator, a.denominator)
    right = pair(b.numerator, b.denominator)
    return frame(pair(left, right))


def decode(wire):
    """Set a translation from the packet alone. The frozen issue and geometry are fixed."""
    n, tail = read_frame(wire)
    if tail:
        raise ValueError("expected one motion message")
    left, right = unpair(n)
    an, ad = unpair(left)
    bn, bd = unpair(right)
    if not ad or not bd:
        raise ValueError("zero denominator in motion description")
    a, b = Q(an, ad), Q(bn, bd)
    if encode_bracket(a, b) != wire:
        raise ValueError("expected a canonical message with reduced knots")
    if a == b == MID:
        share = Q(0)
    elif 1 <= a < MID < b <= PARENT:
        share = (MID-a)/(b-a)
    else:
        raise ValueError("packet does not bracket the issued endpoint")
    m, n = share.numerator, share.denominator
    return Reading(a**(2*(n-m)) * b**(2*m) / PARENT**n, 2*n)


def performed_motion(piece, vertices):
    """The same installed cells move the marker and supply the transmitted description."""
    fit = MidpointFit(vertices)
    if not any(b == PARENT for _, b in fit.cells):
        raise ValueError("the motion must retain the parent endpoint")
    arrival = fit.move(Cursor(MID, piece.length), PARENT-MID).reading
    a, b = next((a, b) for a, b in fit.cells if a <= MID <= b)
    if MID in (a, b):
        a = b = MID
    return arrival, encode_bracket(a, b)


@dataclass(frozen=True)
class Trip:
    piece: Piece
    arrival: Reading
    wire: str
    correction: Reading
    position: Reading


def symbolic_trip(piece, vertices):
    arrival, wire = performed_motion(piece, vertices)
    correction = decode(wire)
    return Trip(piece, arrival, wire, correction, add_lengths(arrival, correction))


def same_value(left, right):
    """Lifted equality on valid symbolic registers, using a rational power comparison."""
    return left.power**right.scale == right.power**left.scale


def sweep_verdicts(arrival, peg, displacement):
    """Score the stipulated continuous forward path and its endpoint in the same lift."""
    endpoint = add_lengths(arrival, displacement)
    crosses = peg.minus(arrival).power >= 1 and endpoint.minus(peg).power >= 1
    return crosses, same_value(endpoint, peg)


def zero_prefix_witness(piece, depth):
    """Verification search among dyadic knots descending to 1, with positive gap."""
    if depth < 0:
        raise ValueError("negative observation depth")
    peg, _ = measured_peg(piece)
    t = MID
    while True:
        arrival, _ = performed_motion(piece, knots(t))
        gap = peg.minus(arrival)
        if gap.word(depth) == "0"*depth:
            return t, gap
        t = (1+t)/2


def calibrate_finite_family(candidates):
    """Offline only. The known finite list supplies exact scalar settings.
    Online the only observation needed for lookup is an ordinary pulse word.
    """
    candidates = tuple(candidates)
    if any(r.scale <= 0 or not 1 <= r.power < (1 << r.scale) for r in candidates):
        raise ValueError("candidate gaps must lie in the normalized turn")
    depth = 0
    while True:
        menu = {}
        for candidate in candidates:
            word = candidate.word(depth)
            if word in menu and not same_value(candidate, menu[word]):
                break
            menu[word] = candidate
        else:
            return depth, menu
        depth += 1


def main():
    piece = issue_01().piece
    peg, _ = measured_peg(piece)
    sweep = decode(encode_bracket(MID, MID))
    for t in (Q(1), Q(9, 8), MID):
        trip = symbolic_trip(piece, knots(t))
        crosses, final = sweep_verdicts(trip.arrival, peg, sweep)
        payload, _ = read_frame(trip.wire)
        print(f"t={t} payload={payload} bits={len(trip.wire)} correction={trip.correction.power} "
              f"scale={trip.correction.scale} terminal={same_value(trip.position, peg)} "
              f"sweep crosses={crosses} sweep final={final}")
    t, gap = zero_prefix_witness(piece, 8)
    print(f"8 zero pulses on the coarse gap and on t={t}, positive gap={gap.power > 1}")
    # Every dyadic t in [1,5/4] on this announced grid is legal.
    grid = [Q(i, 16) for i in range(16, 21)]
    settings = [decode(performed_motion(piece, knots(t))[1]) for t in grid]
    depth, menu = calibrate_finite_family(settings)
    print(f"known sixteenth-grid family: {len(grid)} knots, separating depth {depth}, "
          f"{len(menu)} exact settings; original piece={piece.length.word(4)}")


if __name__ == "__main__":
    main()
