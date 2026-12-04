"""A finite certificate for I = integral over [0, 1] of log2(1+x) dQ(x).

Run from the repository root with Python 3.9+:

    python3 -B experiments/gauss-minkowski/stieltjes.py            # exact through 18, streaming through 20
    python3 -B experiments/gauss-minkowski/stieltjes.py 20 20      # the exact certificate at depth 20
    python3 -B experiments/gauss-minkowski/stieltjes.py 26         # a deeper streaming run

Q is the question-mark function. Its depth-n cells [x_i, x_(i+1)] each carry
mass 2^-n, and log2(1+x) increases, so

    2^-n sum_{i < 2^n} log2(1+x_i)  <=  I  <=  2^-n sum_{0 < i <= 2^n} log2(1+x_i).

The two sums differ by exactly 2^-n. The left sum is 2^-n log2 P_n with the
rational P_n = prod_{i < 2^n} (1 + x_i). No logarithm is evaluated: the integer
part of a logarithm is a count of halvings, found by comparing integers.

Two certificates are produced.

* `exact`: P_n^2 = D_(n+1) / (2 D_n^2), where D_n is the product of the Stern
  numbers s(m), 2^n <= m < 2^(n+1). The integers are exact and grow with n.
* `streaming`: the same products kept as integer enclosures of fixed width with
  directed rounding and a counter of halvings. The stream also tracks its row
  index, two consecutive Stern numbers, the largest factor and a row-sum checksum.

The printed ends of every bracket are decimals rounded outward by integer
arithmetic. Floating point appears only in the timing column and in the two
lines marked as displays.
"""

from fractions import Fraction as Q
import sys
import time

from farey_dyadic import cell, stern_prefix, stern_row, stern_stream, words
from measures import log2_floor

# Published values compared with the certificate. They are not certified here.
DIMENSION_ALKAUSKAS = "0.874716305108211142215152904219159757"   # quoted by Mantica, section 7.2
EXPECTATION_KS = "0.571612"                                       # Kesseboehmer-Stratmann, Remark 4.3,
                                                                  # printed as 0.571612... (see main)
ALPHA_BDS = "0.396212"                                            # Bettin-Drappeau-Spiegelhofer, Theorem 1.1


def product(values):
    """Product of positive integers by pairing neighbours, so that the factors stay balanced."""
    values = list(values)
    if not values:
        return 1
    while len(values) > 1:
        if len(values) % 2:
            values.append(1)
        values = [values[k] * values[k + 1] for k in range(0, len(values), 2)]
    return values[0]


def row_product(n):
    """D_n: the product of s(m) over 2^n <= m < 2^(n+1)."""
    return product(stern_row(n)[:-1])


def lower_product_from_cells(n):
    """P_n from the binade form (a+b)/b of every depth-n left endpoint."""
    numerator = denominator = 1
    for word in words(n):
        c = cell(word)
        numerator *= c.a + c.b
        denominator *= c.b
    return Q(numerator, denominator)


def lower_product_from_rows(n):
    """P_n from 1 + s(i)/s(2^n + i) = s(2^(n+1) + i)/s(2^n + i)."""
    return Q(product(stern_row(n + 1)[:2**n]), row_product(n))


def bracket(n, floor_scaled, fraction_bits):
    """The bracket for I from m = floor(2^f log2 P_n): the left sum is at least m / 2^(n+f)
    and the right sum is below (m+1)/2^(n+f) + 2^-n."""
    scale = 2**(n + fraction_bits)
    return Q(floor_scaled, scale), Q(floor_scaled + 1, scale) + Q(1, 2**n)


def check_rows(n):
    """Entry-by-entry checks of what both certificates assume about rows n and n+1.

    (a) s(2^(n+1) + i) = s(2^n + i) + s(i) for 0 <= i <= 2^n, so that
        1 + s(i)/s(2^n + i) = s(2^(n+1) + i)/s(2^n + i).
    (b) Row n+1 reads the same in both directions and its middle entry is 2. With (a),
        D_(n+1) = 2 (first half of row n+1)^2 = 2 (P_n D_n)^2.
    (c) The two-register stream reproduces both rows.
    (d) The entries of row n before its last add up to 3^n.

    Returns the number of comparisons made.
    """
    numerators, row, next_row = stern_prefix(n), stern_row(n), stern_row(n + 1)
    half = 2**n
    assert len(numerators) == len(row) == half + 1 and len(next_row) == 2 * half + 1
    assert all(next_row[i] == row[i] + numerators[i] for i in range(half + 1))
    assert next_row == next_row[::-1] and next_row[half] == 2
    assert list(stern_stream(n)) == row and list(stern_stream(n + 1)) == next_row
    assert sum(row[:-1]) == 3**n
    return (half + 1) + (2 * half + 1) + (half + 1) + (2 * half + 1) + 1


def exact_certificate(n, row=None, next_row=None):
    """Certificate from exact integers. Returns the bracket and what had to be kept."""
    started = time.perf_counter()
    row = row_product(n) if row is None else row
    next_row = row_product(n + 1) if next_row is None else next_row
    square = row * row
    halvings = log2_floor(next_row, square)        # floor(log2(D_(n+1) / D_n^2)) = floor(2 log2 P_n) + 1
    low, high = bracket(n, halvings - 1, 1)
    return {
        "n": n,
        "cells": 2**n,
        "halvings": halvings,
        "low": low,
        "high": high,
        "row_bits": row.bit_length(),
        "next_row_bits": next_row.bit_length(),
        "seconds": time.perf_counter() - started,
    }


def verify_exact(n, halvings, row, next_row):
    """The two integer comparisons that the exact certificate asserts."""
    square = row * row
    return (square << halvings) <= next_row < (square << (halvings + 1))


# Fixed-width enclosures with directed rounding.

class Enclosure:
    """Enclose a product of positive integers between low and high times 2^exponent."""

    def __init__(self, precision):
        if not isinstance(precision, int) or precision < 1:
            raise ValueError("precision must be a positive integer")
        self.precision = precision
        self.low = 1
        self.high = 1
        self.exponent = 0            # halvings counted so far
        self.widest = 1

    def multiply(self, factor):
        self.low *= factor
        self.high *= factor
        self.widest = max(self.widest, self.high.bit_length())   # before it is cut back
        excess = self.high.bit_length() - 2 * self.precision
        if excess > 0:
            shift = excess + self.precision
            self.low >>= shift                           # rounds down
            self.high = -((-self.high) >> shift)         # rounds up
            self.exponent += shift

    def log2_bounds(self, fraction_bits):
        """Rationals below and above log2 of the enclosed value."""
        # A shared shift can round the lower mantissa to zero. The unscaled
        # integer product is still at least one, irrespective of the shift.
        low = (self.exponent + _log2_below(self.low, self.precision, fraction_bits)
               if self.low else Q(0))
        high = self.exponent + _log2_above(self.high, self.precision, fraction_bits)
        return low, high


def _mantissa(value, precision, round_up):
    """Normalize a positive integer, rounding the scaled mantissa in the requested direction."""
    if value <= 0:
        raise ValueError("a logarithm bound needs a positive integer")
    exponent = value.bit_length() - 1
    if exponent <= precision:
        return value << (precision - exponent), exponent
    shift = exponent - precision
    mantissa = -((-value) >> shift) if round_up else value >> shift
    return mantissa, exponent


def _log2_below(value, precision, fraction_bits):
    mantissa, exponent = _mantissa(value, precision, round_up=False)
    one, digits = 1 << precision, 0
    for _ in range(fraction_bits):
        mantissa = (mantissa * mantissa) >> precision
        digits <<= 1
        if mantissa >= 2 * one:
            mantissa >>= 1
            digits |= 1
    return exponent + Q(digits, 2**fraction_bits)


def _log2_above(value, precision, fraction_bits):
    mantissa, exponent = _mantissa(value, precision, round_up=True)
    one, digits = 1 << precision, 0
    for _ in range(fraction_bits):
        mantissa = -((-(mantissa * mantissa)) >> precision)
        digits <<= 1
        if mantissa >= 2 * one:
            mantissa = -((-mantissa) >> 1)
            digits |= 1
    return exponent + Q(digits + 1, 2**fraction_bits)


def row_enclosure(n, precision):
    enclosure = Enclosure(precision)
    largest = 1
    count = total = 0
    for value in stern_stream(n):
        count += 1
        if count > 2**n:                 # the stream ends with s(2^(n+1)), which belongs to the next row
            if value != 1:
                raise ArithmeticError("the stream did not close the row at 1")
            break
        enclosure.multiply(value)
        total += value
        if value > largest:
            largest = value
    if total != 3**n:                    # a checksum on the stream: the row adds up to 3^n
        raise ArithmeticError("the stream failed its row sum")
    return enclosure, largest


def streaming_certificate(n, precision=192, fraction_bits=48):
    """Certificate from fixed-width enclosures: log2 P_n = (log2 D_(n+1) - 1)/2 - log2 D_n."""
    if not isinstance(fraction_bits, int) or fraction_bits < 0:
        raise ValueError("fraction_bits must be a nonnegative integer")
    started = time.perf_counter()
    row, largest = row_enclosure(n, precision)
    next_row, next_largest = row_enclosure(n + 1, precision)
    row_low, row_high = row.log2_bounds(fraction_bits)
    next_low, next_high = next_row.log2_bounds(fraction_bits)
    sum_low = (next_low - 1) / 2 - row_high
    sum_high = (next_high - 1) / 2 - row_low
    return {
        "n": n,
        "cells": 2**n,
        "factors": 2**n + 2**(n + 1),
        "low": sum_low / 2**n,
        "high": (sum_high + 1) / 2**n,
        "sum_low": sum_low,
        "sum_high": sum_high,
        "halvings": (row.exponent, next_row.exponent),
        "register_bits": max(row.widest, next_row.widest),
        "stern_bits": max(largest, next_largest).bit_length(),
        "counter_bits": max(n + 2, row.exponent.bit_length(), next_row.exponent.bit_length(),
                            (3**(n + 1)).bit_length()),
        "seconds": time.perf_counter() - started,
    }


def _decimal(scaled, digits):
    if digits == 0:
        return str(scaled)
    whole, fraction = divmod(abs(scaled), 10**digits)
    return f"{'-' if scaled < 0 else ''}{whole}.{fraction:0{digits}d}"


def below(value, digits=12):
    """The rational rounded down to the requested number of decimal places."""
    value = Q(value)
    scaled = (value.numerator * 10**digits) // value.denominator
    return _decimal(scaled, digits)


def above(value, digits=12):
    """The rational rounded up to the requested number of decimal places."""
    value = Q(value)
    scaled = -((-value.numerator * 10**digits) // value.denominator)
    return _decimal(scaled, digits)


def dimension_bracket(low, high):
    """Apply Kinney's identity to an ordered, strictly positive integral bracket."""
    if not 0 < low <= high:
        raise ValueError("a two-sided reciprocal needs positive ordered bounds")
    return 1 / (2 * high), 1 / (2 * low)


def contains(low, high, decimal):
    """Whether a published decimal, read as an interval of its last printed digit, meets [low, high]."""
    digits = len(decimal.split(".")[1])
    value = Q(decimal)
    return value - Q(1, 10**digits) <= high and low <= value + Q(1, 10**digits)


def main(argv):
    deepest = int(argv[1]) if len(argv) > 1 else 20
    exact_through = int(argv[2]) if len(argv) > 2 else min(deepest, 18)
    print("Exact certificate: floor(log2(D_(n+1)/D_n^2)) by integer comparison")
    print("  n   cells    halvings      low            high           bits of D_n, D_(n+1)   seconds")
    row = row_product(1)
    for n in range(1, exact_through + 1):
        started = time.perf_counter()
        check_rows(n)
        next_row = row_product(n + 1)
        result = exact_certificate(n, row, next_row)
        assert verify_exact(n, result["halvings"], row, next_row)
        seconds = time.perf_counter() - started      # row checks, the new row product, the comparison
        if n <= 4 or n % 2 == 0:
            print(f"  {n:2} {result['cells']:7} {result['halvings']:9}     {below(result['low'], 10)}"
                  f"   {above(result['high'], 10)}   {result['row_bits']:9} {result['next_row_bits']:9}"
                  f"   {seconds:.2f}")
        row = next_row
    print()
    print("Streaming certificate: 192-bit enclosures, directed rounding, counted halvings")
    print("  n    factors     low               high              register bits  Stern bits  seconds")
    for n in sorted({8, 12, 16, min(deepest, 20), deepest}):
        if n > deepest:
            continue
        result = streaming_certificate(n)
        low, high = result["low"], result["high"]
        print(f"  {n:2} {result['factors']:10}   {below(low)}    {above(high)}"
              f"    {result['register_bits']:6}        {result['stern_bits']:4}      {result['seconds']:.1f}")
        best = (low, high, n)
    low, high, n = best
    print()
    print(f"At n = {n}: {below(low)} <= I <= {above(high)}, width below {above(high - low, 15)}")
    print(f"  integral of log2(1+x) - x against dQ lies in"
          f" [{below(low - Q(1, 2))}, {above(high - Q(1, 2))}]")
    if low > 0:
        d_low, d_high = dimension_bracket(low, high)
        print(f"  1/(2I) lies in [{below(d_low)}, {above(d_high)}]")
        print("  the published dimension lies in that bracket:",
              d_low <= Q(DIMENSION_ALKAUSKAS) <= d_high)
    else:
        print(f"  the positive integral gives 1/(2I) >= {below(1 / (2 * high))}")
    implied = 1 / (2 * Q(DIMENSION_ALKAUSKAS))
    print(f"  I implied by the published dimension (display): {float(implied):.13f}; inside the"
          " bracket:", low <= implied <= high)
    printed = Q(EXPECTATION_KS)
    if low >= printed + Q(1, 10**6):
        print(f"  the printed expectation {EXPECTATION_KS}... is excluded: the lower end exceeds"
              f" 0.571613 by more than {below(low - printed - Q(1, 10**6), 9)}")
    else:
        print(f"  the bracket still meets the printed expectation {EXPECTATION_KS}...:",
              contains(low, high, EXPECTATION_KS))


if __name__ == "__main__":
    main(sys.argv)
