"""Exact endpoint and gap certificates for repeated copies of the measured 01 piece."""

from bisect import bisect_right
from dataclasses import dataclass
from fractions import Fraction as Q
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "benford-extract"))
from pulse_feedback import execute_motion, measured_peg
from rational_fit import Reading
from refinement import issue_01


def inserted_run():
    issue = issue_01()
    peg, _ = measured_peg(issue.piece)
    partition = tuple(sorted((*issue.partition, Q(9, 8), issue.knots.last.x)))
    arrival = execute_motion(issue.piece, partition)
    return issue.piece, arrival, peg


@dataclass(frozen=True)
class GapCertificate:
    """Bounds for this step and endpoint window, with the two encoded gap lengths."""

    step: Reading
    count: int
    lower: Q
    upper: Q
    forward: Q
    backward: Q
    comparisons: int

    @property
    def determinant(self):
        return (self.lower.denominator * self.upper.numerator
                - self.lower.numerator * self.upper.denominator)

    def gaps(self):
        b, d = self.lower.denominator, self.upper.denominator
        return ((self.forward, self.count - b),
                (self.backward, self.count - d),
                (self.forward * self.backward, b + d - self.count))

    def successor(self, k):
        b, d = self.lower.denominator, self.upper.denominator
        if k + b < self.count:
            return k + b
        if k >= d:
            return k - d
        return k + b - d


def gap_certificate(reading, count):
    """Return a certificate for distinct endpoints. A repeat inside the window is rejected."""
    step, turn = reading.power, 2**reading.scale
    if count < 2 or not 1 < step < turn:
        raise ValueError("expected a positive step below one turn and at least two points")
    lower, upper = Q(0), Q(1)
    comparisons = 0
    while lower.denominator + upper.denominator < count:
        p = lower.numerator + upper.numerator
        q = lower.denominator + upper.denominator
        powered, boundary = step**q, turn**p
        comparisons += 1
        if powered == boundary:
            raise ValueError("orbit repeats within this window")
        if powered > boundary:
            lower = Q(p, q)
        else:
            upper = Q(p, q)
    forward = step**lower.denominator / turn**lower.numerator
    backward = turn**upper.numerator / step**upper.denominator
    return GapCertificate(reading, count, lower, upper, forward, backward, comparisons)


def sorted_endpoints(reading, count):
    """Independent replay. Each pair is a normalized power and its number of copies."""
    if count < 1:
        raise ValueError("the window must include the origin")
    turn = 2**reading.scale
    power = Q(1)
    points = [(power, 0)]
    for k in range(1, count):
        power *= reading.power
        if power >= turn:
            power /= turn
        points.append((power, k))
    return sorted(points)


def target_bracket(points, target, turn):
    """Enclose a power in [1, turn). The lifted right endpoint can be the next origin."""
    powers = [power for power, _ in points]
    index = bisect_right(powers, target)
    right = points[index] if index < len(points) else (turn, 0)
    return points[index - 1], right


def main():
    piece, arrival, peg = inserted_run()
    step = piece.length
    turn = 2**step.scale
    target = peg.minus(arrival).at_scale(step.scale)  # used only in scoring
    count = 100  # zero through 99 copies
    cert = gap_certificate(step, count)
    points = sorted_endpoints(step, count)
    (lo, i), (hi, j) = target_bracket(points, target, turn)
    print(f"issue {piece.promised_word()}, scale {step.scale}, step {step.power}, "
          f"arrival {arrival.power}, peg {peg.power}, required {target}")
    a, b = cert.lower.as_integer_ratio()
    c, d = cert.upper.as_integer_ratio()
    print(f"{cert.count} endpoints, {cert.comparisons} mediant comparisons, "
          f"Farey neighbours {cert.lower}, {cert.upper}")
    print(f"determinant {b}*{c} - {a}*{d} = {cert.determinant}")
    print(f"both denominators < {cert.count} <= {b+d} = {b}+{d}")
    print(f"step bounds: ({cert.step.power})^{b} > {turn}^{a} "
          f"and ({cert.step.power})^{d} < {turn}^{c}")
    print("multiplicities A, B, A+B:", *(n for _, n in cert.gaps()))
    largest = max(power for power, n in cert.gaps() if n)
    assert largest**32 < turn < largest**64
    print(f"largest gap power M satisfies M^32 < {turn} < M^64. "
          "Largest gap strictly between 1/64 and 1/32 turn.")
    assert 1 < hi/target < target/lo
    assert (hi/target)**512 < turn < (hi/target)**1024
    assert step.power**j == turn**26 * hi
    print(f"target lies between copies {i} and {j}. Copy {j} is nearest, "
          "above by strictly between 1/1024 and 1/512 turn after 26 complete turns.")
    print(f"error power E = (power of copy {j} modulo one)/({target}) "
          f"satisfies E^512 < {turn} < E^1024")


if __name__ == "__main__":
    main()
