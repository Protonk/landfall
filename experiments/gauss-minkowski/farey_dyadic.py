"""Paired Stern-Brocot and dyadic subdivisions from finite binary words.

Run from the repository root with Python 3.9+:

    python3 -B experiments/gauss-minkowski/farey_dyadic.py

A word of `0`s and `1`s is read from its first letter. Each letter keeps the
left (`0`) or right (`1`) child of the current cell on both sides at once:
the Stern-Brocot side splits at the mediant and the dyadic side at the
midpoint. Every quantity is an integer, a rational or a finite word. Nothing
here evaluates a logarithm or uses floating point.

Three coordinates are kept apart:

* the dyadic value j/2^n of a word, which is also Landfall's native mantissa;
* the native binade point 1 + j/2^n that the word names for Landfall's reader;
* the Stern-Brocot endpoint a/b that the same word names on the other side.
"""

from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import product


@dataclass(frozen=True)
class Cell:
    """[a/b, c/d] on the Stern-Brocot side and [j/2^n, (j+1)/2^n] on the dyadic side."""

    a: int
    b: int
    c: int
    d: int
    j: int
    n: int

    @property
    def left(self):
        return Q(self.a, self.b)

    @property
    def right(self):
        return Q(self.c, self.d)

    @property
    def mediant(self):
        return Q(self.a + self.c, self.b + self.d)

    @property
    def width(self):
        return self.right - self.left

    @property
    def determinant(self):
        return self.b * self.c - self.a * self.d

    @property
    def dyadic_left(self):
        return Q(self.j, 2**self.n)

    @property
    def dyadic_right(self):
        return Q(self.j + 1, 2**self.n)

    @property
    def dyadic_width(self):
        return Q(1, 2**self.n)

    def child(self, bit):
        """Keep the left child on `0` and the right child on `1`, on both sides."""
        if bit == "0":
            return Cell(self.a, self.b, self.a + self.c, self.b + self.d, 2 * self.j, self.n + 1)
        if bit == "1":
            return Cell(self.a + self.c, self.b + self.d, self.c, self.d, 2 * self.j + 1, self.n + 1)
        raise ValueError("a word consists of the letters 0 and 1")

    def bits(self):
        """Binary sizes of the retained integers: the four endpoints, the address and the depth."""
        return {
            "endpoint": max(self.a.bit_length(), self.b.bit_length(),
                            self.c.bit_length(), self.d.bit_length()),
            "address": self.j.bit_length(),
            "depth": self.n.bit_length(),
        }


ROOT = Cell(0, 1, 1, 1, 0, 0)


def cell(word):
    """The cell reached from [0/1, 1/1] and [0, 1] by reading `word` from its first letter."""
    current = ROOT
    for bit in word:
        current = current.child(bit)
    return current


def words(n):
    """All words of length n in address order."""
    return ("".join(letters) for letters in product("01", repeat=n))


def native_point(word):
    """The binade point Landfall's reader assigns to the word: 1 + j/2^n."""
    return 1 + cell(word).dyadic_left


def binade_endpoints(word):
    """The Stern-Brocot endpoints moved to the binade [1, 2] by adding one."""
    c = cell(word)
    return Q(c.a + c.b, c.b), Q(c.c + c.d, c.d)


# The Stern sequence gives the same endpoints without the tree.

def stern(m):
    """Stern's diatomic sequence: s(0)=0, s(1)=1, s(2k)=s(k), s(2k+1)=s(k)+s(k+1)."""
    if m < 0:
        raise ValueError("defined for nonnegative integers")
    low, high = 0, 1                      # (s(k), s(k+1)) with k = 0
    for bit in bin(m)[2:]:
        if bit == "0":
            high = low + high             # k -> 2k
        else:
            low = low + high              # k -> 2k+1
    return low


def _insert_sums(row, n):
    """Insert the sum of each pair of neighbours, n times over."""
    for _ in range(n):
        longer = []
        for left, right in zip(row, row[1:]):
            longer.append(left)
            longer.append(left + right)
        longer.append(row[-1])
        row = longer
    return row


def stern_row(n):
    """[s(m) for 2^n <= m <= 2^(n+1)]: the denominators of the depth-n endpoints, in order."""
    return _insert_sums([1, 1], n)


def stern_prefix(n):
    """[s(i) for 0 <= i <= 2^n]: the numerators of the depth-n endpoints, in order."""
    return _insert_sums([0, 1], n)


def stern_stream(n):
    """Yield s(2^n), ..., s(2^(n+1)) keeping two consecutive values and a counter.

    Uses s(m+2) = s(m) + s(m+1) - 2 (s(m) mod s(m+1)) for m >= 0. Proof by induction on m,
    with p = s(k), q = s(k+1), r = s(k+2). For m = 2k the three values are p, p+q, q and
    p mod (p+q) = p. For m = 2k+1 they are p+q, q, q+r, and the claim at k < m gives
    r = p + q - 2 (p mod q), which is the claim at m because (p+q) mod q = p mod q.
    The tests compare the stream with the rows built by inserting sums.
    """
    previous, current = stern(2**n - 1), 1
    for _ in range(2**n + 1):
        yield current
        previous, current = current, previous + current - 2 * (previous % current)


def endpoint_from_stern(j, n):
    """The depth-n endpoint with dyadic value j/2^n, as s(j)/s(2^n + j)."""
    return Q(stern(j), stern(2**n + j))


# Continued fractions of rationals, in both terminating forms.

def cf_floor(x):
    """Digits [a1, ..., ak] of a rational 0 < x <= 1 by a = floor(1/x). The last digit is
    at least two unless x = 1."""
    x = Q(x)
    if not 0 < x <= 1:
        raise ValueError("expected 0 < x <= 1")
    digits = []
    while x:
        digit = x.denominator // x.numerator
        digits.append(digit)
        x = 1 / x - digit
    return digits


def cf_long(x):
    """The other terminating form: the last digit of `cf_floor` lowered by one, then a 1."""
    digits = cf_floor(x)
    if digits == [1]:
        return [1]
    return digits[:-1] + [digits[-1] - 1, 1]


def cf_value(digits):
    """[0; a1, ..., ak] as a rational. The empty list is 0, the limit of 1/t as t grows."""
    value = Q(0)
    for digit in reversed(digits):
        value = 1 / (digit + value)
    return value


def minkowski(x):
    """The question-mark value of a rational 0 <= x <= 1 from its continued fraction:
    Q([0; a1, ..., ak]) = sum over i of (-1)^(i+1) 2^(1 - (a1 + ... + ai))."""
    x = Q(x)
    if x == 0:
        return Q(0)
    total, depth, sign = Q(0), 0, 1
    for digit in cf_floor(x):
        depth += digit
        total += sign * Q(2, 2**depth)
        sign = -sign
    return total


def minkowski_from(digits):
    """The same alternating sum on any list of digits, to compare the two terminating forms."""
    total, depth, sign = Q(0), 0, 1
    for digit in digits:
        depth += digit
        total += sign * Q(2, 2**depth)
        sign = -sign
    return total


# Blocks. Put one extra 0 in front of the word. The runs of the longer word are
# the continued-fraction digits of every point of the cell, except that the last
# run is still open: its digit is at least the run length.

@dataclass(frozen=True)
class Blocks:
    """What a prefix determines about the continued fraction of its completions."""

    depth: int          # letters received, the elementary count
    completed: tuple    # digits closed by a change of letter
    run: int            # length of the open block, counting the extra leading 0 when it is the first
    side: str           # the letter being repeated in the open block

    def step(self, bit):
        if bit not in "01" or len(bit) != 1:
            raise ValueError("a word consists of the letters 0 and 1")
        if bit == self.side:
            return Blocks(self.depth + 1, self.completed, self.run + 1, self.side)
        return Blocks(self.depth + 1, self.completed + (self.run,), 1, bit)

    @property
    def ticks(self):
        """Completed accelerated steps."""
        return len(self.completed)


START = Blocks(0, (), 1, "0")


def blocks(word):
    state = START
    for bit in word:
        state = state.step(bit)
    return state


def word_from_blocks(completed, run):
    """Inverse of `blocks`: the word whose extended runs are the completed digits and the open run."""
    if run < 1 or any(digit < 1 for digit in completed):
        raise ValueError("every block has at least one letter")
    runs = list(completed) + [run]
    extended = "".join(("0" if index % 2 == 0 else "1") * length
                       for index, length in enumerate(runs))
    return extended[1:]


def cell_from_blocks(completed, run):
    """The Stern-Brocot endpoints of the cell from its digits alone: the open digit ranges
    from the run length to infinity."""
    near = cf_value(list(completed) + [run])
    far = cf_value(list(completed))
    return (min(near, far), max(near, far))


def zero_padded_digits(word):
    """Digits of the infinite path `word` followed by 0s, which names the left endpoint.

    After the last 1 the path never changes letter again, so the final block is infinite
    and contributes nothing. This is the terminating form that ends in the open run of 1s.
    """
    state = blocks(word)
    return list(state.completed) + ([state.run] if state.side == "1" else [])


def one_padded_digits(word):
    """Digits of the infinite path `word` followed by 1s, which names the right endpoint."""
    state = blocks(word)
    return list(state.completed) + ([state.run] if state.side == "0" else [])


# Two codings of the same cell. The address says which child was kept in the
# order of the line. The itinerary says which branch of the Farey map (or of the
# tent map) each forward image falls in. The second branch reverses order.

def itinerary(word):
    """Forward branches L/R of the Farey map and of the tent map for a point inside the cell.

    Letter i of the itinerary is the change between letters i-1 and i of the address,
    with a 0 before the first letter.
    """
    symbols, previous = [], "0"
    for bit in word:
        symbols.append("L" if bit == previous else "R")
        previous = bit
    return "".join(symbols)


def address(symbols):
    """Inverse of `itinerary`: letter i is the parity of the R's among the first i symbols."""
    word, current = [], "0"
    for symbol in symbols:
        if symbol == "R":
            current = "1" if current == "0" else "0"
        elif symbol != "L":
            raise ValueError("an itinerary consists of the letters L and R")
        word.append(current)
    return "".join(word)


def orientation(word, steps):
    """After `steps` forward steps the image of the cell is reversed exactly when the
    address letter at that position is 1."""
    if steps == 0:
        return "kept"
    return "reversed" if word[steps - 1] == "1" else "kept"


def complement(word):
    return "".join("1" if bit == "0" else "0" for bit in word)


def forward(word):
    """The address of the image cell under one Farey step or one tent step."""
    if not word:
        raise ValueError("the root cell has no first letter to remove")
    return word[1:] if word[0] == "0" else complement(word[1:])


def main():
    print("word  dyadic cell      Stern-Brocot cell   width    native point  binade endpoints")
    for word in ("", "0", "1", "01", "011", "010", "0110"):
        c = cell(word)
        low, high = binade_endpoints(word)
        print(f"{word or '(empty)':7} [{c.dyadic_left}, {c.dyadic_right}]".ljust(24),
              f"[{c.left}, {c.right}]".ljust(18), f"1/{c.b * c.d}".ljust(8),
              f"{native_point(word)}".ljust(13), f"[{low}, {high}]")
    print()
    print("word   address  itinerary  completed digits  open run  zero-padded  one-padded")
    for word in ("0", "00", "01", "011", "010", "0110", "1", "10"):
        state = blocks(word)
        print(f"{word:6} {word:8} {itinerary(word):10} {str(state.completed):17}"
              f" {state.run} of {state.side}'s  {zero_padded_digits(word)!s:12}"
              f" {one_padded_digits(word)}")
    print()
    for n in (8, 16, 32, 64):
        run, alternating = cell("0" * n), cell("01" * (n // 2))
        print(f"depth {n}: one-sided width 1/{run.b * run.d}, endpoint bits {run.bits()['endpoint']};"
              f" alternating endpoint bits {alternating.bits()['endpoint']},"
              f" width bits {(alternating.b * alternating.d).bit_length()}")


if __name__ == "__main__":
    main()
