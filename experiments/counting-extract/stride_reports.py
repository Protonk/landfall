"""Score a finite walk from ordered integer reports of one installed cursor."""

from dataclasses import dataclass
from fractions import Fraction as Q

from carry_clock import FACTOR, plus, turn, walk_ticks
from contact_interfaces import same_value
from rational_fit import MidpointFit, Reading, first_release
from refinement import P0, P1


def native_address(x):
    """Shortest terminating binary address of x in [1, 2)."""
    offset = x - 1
    denominator = offset.denominator
    if not 0 <= offset < 1 or denominator & (denominator - 1):
        raise ValueError("expected a dyadic position in the half-open binade")
    if not offset:
        return ""
    return format(offset.numerator, f"0{denominator.bit_length() - 1}b")


def measurements(vertices, ticks):
    """Producer only. Keep one installation and root across all scored arrivals."""
    if type(ticks) is not int or ticks <= 0:
        raise ValueError("a scored window needs at least one tick")
    fit = MidpointFit(vertices)
    root = fit.root
    for k, (position, carry) in enumerate(walk_ticks(FACTOR, ticks)):
        address = native_address(position)
        if k == 0:
            release = first_release(fit, address, 3)
            if release is None or release.first != root or release.last.x != position:
                raise ValueError("first arrival requires the root-tied issue")
            yield carry, release.measured()
        else:
            cursor = root
            for layer, bit in enumerate(address):
                cursor = fit.native_tick(cursor, layer, bit)
            if cursor.x != position:
                raise ValueError("replay missed the scored arrival")
            yield carry, cursor.reading.minus(root.reading)


def register_report(samples):
    """Producer projection to the four integer fields of each exact report."""
    return tuple((carry, r.power.numerator, r.power.denominator, r.scale)
                 for carry, r in samples)


def cell_report(samples, depth):
    """Producer projection to lifted cells. Only the index and carry leave here."""
    if type(depth) is not int or depth < 0:
        raise ValueError("expected a nonnegative integer cell depth")
    return depth, tuple((carry, r.lifted_cell(depth)) for carry, r in samples)


def check_carry(carry):
    if type(carry) is not int or carry not in (0, 1):
        raise ValueError("expected an observed halving bit")


def exact_verdict(records):
    """Decode (carry, numerator, denominator, scale) rows. All strides must agree."""
    previous = Reading(Q(1), 1)
    first = None
    equal = True
    for carry, numerator, denominator, scale in records:
        check_carry(carry)
        if any(type(v) is not int or v <= 0 for v in (numerator, denominator, scale)):
            raise ValueError("expected a positive rational power and positive integer scale")
        current = Reading(Q(numerator, denominator), scale)
        stride = current.minus(previous)
        if carry:
            stride = plus(stride, turn(1))
        if first is None:
            first = stride
        elif not same_value(stride, first):
            equal = False
        previous = current
    if first is None:
        raise ValueError("empty register report")
    return "equal" if equal else "unequal"


@dataclass(frozen=True)
class CellDiagnostic:
    variance_of_lower_edges: Q
    width: Q
    verdict: str


def cell_diagnostic(report):
    """Decode only (depth, (carry, signed cell index) rows), with root index zero."""
    depth, rows = report
    if type(depth) is not int or depth < 0:
        raise ValueError("expected a nonnegative integer cell depth")
    bins = 1 << depth
    previous = total = squares = count = 0
    for carry, index in rows:
        check_carry(carry)
        if type(index) is not int:
            raise ValueError("expected a lifted integer cell index")
        stride = index - previous + bins * carry
        total += stride
        squares += stride * stride
        count += 1
        previous = index
    if not count:
        raise ValueError("empty cell report")
    # Strides were accumulated in cell units. Center and convert back to turns squared.
    variance = Q(count * squares - total**2, (count * bins)**2)
    width = Q(1, bins)
    if count == 1:
        verdict = "equal"
    elif variance > width**2:
        verdict = "unequal"
    else:
        verdict = "unresolved"
    return CellDiagnostic(variance, width, verdict)


if __name__ == "__main__":
    for name, partition in (("coarse", P0), ("refined", P1),
                            ("refined with 9/8", sorted((*P1, Q(9, 8))))):
        samples = tuple(measurements(partition, 2))
        exact = register_report(samples)
        print(name, exact, exact_verdict(exact))
        for p in (3, 9):
            cells = cell_report(samples, p)
            print(" ", cells, cell_diagnostic(cells))
