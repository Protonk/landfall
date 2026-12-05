"""One walk, and what each receiver of it is given.

The recorded runs are in rows.py. Run them from the repository root with Python 3.9+:

    python3 -B experiments/unbroken-count/rows.py

Eve multiplies a coordinate on [1, 2) by a fixed rational figure and halves it on
leaving. A receiver is described by two functions of a history. `holds` is what
reaches her without Alice's record. `answers` is the table of answers she can still
be asked for, one entry per request. `owed` groups the histories with one holding and
counts the different tables inside each group. Alice's record has to tell the tables
of one group apart, so the largest count, as a number of bits, is what her record
must add. Two histories of one group with different tables are the witness the owner
questions ask for: one record so far, and a request on which the answers differ.

Every comparison is exact. The families below are the histories of one walk seen at
a tick, at a handoff of a completed head, between two halvings, and as a carry tape
whose figure the receiver does not know.
"""

import itertools
import sys
from dataclasses import dataclass
from fractions import Fraction as Q
from math import factorial
from pathlib import Path

EXPERIMENTS = Path(__file__).resolve().parents[1]
for name in ("counting-extract", "gauss-minkowski"):
    sys.path.insert(0, str(EXPERIMENTS / name))
from carry_bracket import word_of_digits  # noqa: E402
from carry_clock import walk  # noqa: E402


# Grouping.

@dataclass(frozen=True)
class Owed:
    groups: int      # sets of histories the receiver cannot tell apart unaided
    most: int        # the largest number of different answer tables in one group
    witness: tuple   # (history, history, request) inside that group, or None

    @property
    def bits(self):
        """Bits that name one table among `most`."""
        return (self.most - 1).bit_length()


def owed(histories, holds, answers):
    """Group `histories` by `holds` and count the answer tables in each group."""
    groups = {}
    for history in histories:
        groups.setdefault(holds(history), {}).setdefault(answers(history), history)
    worst = max(groups.values(), key=len)
    witness = None
    if len(worst) > 1:
        (table, one), (other, two) = itertools.islice(worst.items(), 2)
        request = next(i for i, (x, y) in enumerate(zip(table, other)) if x != y)
        witness = (one, two, request)
    return Owed(len(groups), len(worst), witness)


# One walk seen at a tick. The figure is public.

@dataclass(frozen=True)
class Tick:
    count: int     # Eve's multiplications from the root
    turns: int     # her halvings from the root
    since: int     # multiplications since the last halving, or since the root
    ahead: tuple   # the carries of the following ticks


def ticks(figure, last, horizon):
    """The walk by `figure` at each tick through `last`, with `horizon` carries ahead."""
    _, carries, totals = walk(figure, last + horizon)
    since, out = 0, []
    for n in range(last + 1):
        if n:
            since = 0 if carries[n - 1] else since + 1
        out.append(Tick(n, totals[n], since, tuple(carries[n:n + horizon])))
    return out


def next_carries(length):
    """The request for the carries of the next `length` ticks."""
    return lambda tick: tick.ahead[:length]


# One walk between two halvings.

@dataclass(frozen=True)
class Span:
    opening: int           # index, from the root, of the halving at which the receiver joins
    later: int             # she names this many later halvings as her deadline
    tags: tuple            # for each of them, whether the multiplication before it also halved
    multiplications: int   # Eve's multiplications in between


def spans(figure, last, later):
    """Every interval of the walk from one halving to the `later`-th halving after it."""
    _, carries, _ = walk(figure, last)
    at = [n for n, carry in enumerate(carries, start=1) if carry]
    out = []
    for i in range(len(at) - later):
        tags = tuple(int(at[j] - at[j - 1] == 1) for j in range(i + 1, i + later + 1))
        out.append(Span(i + 1, later, tags, at[i + later] - at[i]))
    return out


# A completed head handed on. The receiver is told the digit sum and that the next digit is 2.

@dataclass(frozen=True)
class Head:
    digits: tuple
    k0: int        # the reading of the empty continuation, scaled by 2^(S+1)
    k1: int        # the reading after the digit 2, on the same scale
    closes: int    # tick, from Eve's start, at which the last digit of the head closes
    reports: int   # tick at which the following digit 2 is reported
    carry: int     # whether Eve halved on the multiplication that issued that digit 2


def continuants(digits):
    """Denominators of the last two convergents of [0; digits]."""
    older, last = 0, 1
    for digit in digits:
        older, last = last, older + digit * last
    return last, older


def reading(digits, total):
    """2^(total+1) times the question-mark reading of [0; digits], as an integer."""
    value, depth, sign = 0, 0, 1
    for digit in digits:
        depth += digit
        value += sign * (1 << (total + 2 - depth))
        sign = -sign
    return value


def heads(total):
    """Every list of positive digits with sum `total`, with its readings and its ticks."""
    for cuts in itertools.product((0, 1), repeat=total - 1):
        ends = [0] + [i for i, cut in enumerate(cuts, start=1) if cut] + [total]
        digits = tuple(b - a for a, b in zip(ends, ends[1:]))
        last, older = continuants(digits)
        yield Head(digits, reading(digits, total), reading(digits + (2,), total),
                   last + older, 3 * last + older, (len(digits) + 1) % 2)


def word_bits(head):
    """Every bit of the word after the digit 2, least significant first."""
    return tuple((head.k1 >> j) & 1 for j in range(sum(head.digits) + 2))


# A carry tape whose figure the receiver does not know.

@dataclass(frozen=True)
class Tape:
    count: int   # ticks on the tape
    low: Q       # the constant strides low <= stride < high produce this tape
    high: Q
    turns: int   # ones on the tape


def extend(tape):
    """The tapes one tick longer that some stride still produces, by their last carry."""
    n, out = tape.count + 1, {}
    for carry in (0, 1):
        turns = tape.turns + carry
        low, high = max(tape.low, Q(turns, n)), min(tape.high, Q(turns + 1, n))
        if low < high:
            out[carry] = Tape(n, low, high, turns)
    return out


def tapes(last):
    """Every tape of at most `last` ticks that some stride in [0, 1) produces."""
    level, out = [Tape(0, Q(0), Q(1), 0)], []
    for _ in range(last + 1):
        out.extend(level)
        level = [child for tape in level for child in extend(tape).values()]
    return out


def continued(depth):
    """The request to keep reading: every extension by `depth` carries and the strides it leaves."""
    def table(tape):
        rows = []

        def visit(node, word):
            if len(word) == depth:
                rows.append((word, node.low, node.high))
                return
            for carry, child in extend(node).items():
                visit(child, word + (carry,))

        visit(tape, ())
        return tuple(rows)
    return table


# Figures that survive a count of copies.

def unbroken(totals, tick):
    """Constant strides that stay within Eve's turn at every tick from the root through `tick`."""
    low = max(Q(totals[n], n) for n in range(1, tick + 1))
    high = min(Q(totals[n] + 1, n) for n in range(1, tick + 1))
    return low, high


def restarted(totals, span):
    """Constant strides that stay within one turn of Eve on every stretch of at most `span`
    ticks, wherever on the recorded walk the count is started afresh."""
    low, high = Q(0), Q(1)
    for d in range(1, span + 1):
        moved = [totals[i + d] - totals[i] for i in range(len(totals) - d)]
        low, high = max(low, Q(max(moved) - 1, d)), min(high, Q(min(moved) + 1, d))
    return low, high


# The digits of the stride, from exact powers alone.

def _above_one(figure, i, j):
    """Whether figure^i * 2^j exceeds one."""
    a, b = figure.numerator, figure.denominator
    left, right = (a ** i, b ** i) if i >= 0 else (b ** -i, a ** -i)
    if j >= 0:
        left <<= j
    else:
        right <<= -j
    return left > right


def stride_digits(figure, count):
    """Continued-fraction digits of log2(figure) for 1 < figure < 2. A number of the walk
    is figure^i * 2^j and is kept as the pair (i, j). Each digit counts how many times
    the smaller of two such numbers divides into the larger before the quotient drops
    below one."""
    big, small, digits = (0, 1), (1, 0), []
    for _ in range(count):
        digit, rest = 0, big
        while True:
            lower = (rest[0] - small[0], rest[1] - small[1])
            if not _above_one(figure, *lower):
                break
            digit, rest = digit + 1, lower
        digits.append(digit)
        big, small = small, rest
    return digits


def ln2_bounds(terms):
    """Rationals low < ln 2 < high, from the series of 1 / (k 2^k) with its tail bounded by a
    geometric series."""
    low = sum(Q(1, k << k) for k in range(1, terms + 1))
    return low, low + Q(1, (terms + 1) << terms)


def e_bounds(terms):
    """Rationals low < e < high, from the series of 1 / k! with its tail bounded by twice
    the next term."""
    low = sum(Q(1, factorial(k)) for k in range(terms + 1))
    return low, low + Q(2, factorial(terms + 1))


def letters(digits):
    """The receiver's rate letters for a stride whose digits begin with `digits`."""
    return tuple(int(letter) for letter in word_of_digits(digits))


def situations(stream, length):
    """Different stretches of `length` consecutive entries of `stream`."""
    return len({tuple(stream[i:i + length]) for i in range(len(stream) - length + 1)})


# Binary digits of a held mark.

def _digits_for(numerator, denominator):
    """Least p with 2^-p <= numerator / denominator."""
    return (-(-denominator // numerator) - 1).bit_length()


def walk_mark_digits(positions, last):
    """Binary digits at which the cell of a logarithmic mark is no wider than the narrowest
    of the `last + 1` stretches. The stretches of `last` carries are the arcs between the
    marks of ticks 0 to `last`, reflected. Two neighbouring marks differ by the logarithm
    of the ratio of their positions, so the least difference is found by squaring the
    least ratio until it reaches two."""
    points = sorted(positions[:last + 1])
    ratio = min([b / a for a, b in zip(points, points[1:])] + [2 * points[0] / points[-1]])
    digits = 0
    while ratio < 2:
        ratio, digits = ratio * ratio, digits + 1
    return digits


def rotation_least_gap(numerator, modulus, last):
    """Least gap, in units of 1 / modulus, between the marks j * numerator / modulus taken
    modulo one, j from 0 to `last`."""
    points = sorted(j * numerator % modulus for j in range(last + 1))
    return min([b - a for a, b in zip(points, points[1:])] + [modulus - points[-1] + points[0]])


def rotation_mark_digits(numerator, modulus, last):
    """The count of walk_mark_digits for those marks."""
    return _digits_for(rotation_least_gap(numerator, modulus, last), modulus)


def rotation_carries(numerator, modulus, last):
    """Carries of a marker advancing by numerator / modulus of a turn at each tick."""
    return [k * numerator // modulus - (k - 1) * numerator // modulus for k in range(1, last + 1)]
