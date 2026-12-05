"""A root clock and a handoff stopwatch on completed heads that share an empty reading.

Run from the repository root after the README Lean passes, with Python 3.9+:

    python3 -B audits/circuit-probes-6e5ee59/clock_comparison.py

Eve multiplies a rational coordinate on [1, 2) by a fixed rational multiplier and halves it
on leaving (carry_clock.walk_ticks). Alice is the carry-only receiver: one carry per
tick and the elapsed tick (carry_bracket.digit_arrivals). A head of public digit sum S
closes on the tick its S-th rate letter arrives. Alice then holds the scaled empty
reading K0 = 2^(S+1) H_D(0). Dido holds S and K0, is told that the next digit is 2, and
owes bit 2 of K1 = 2^(S+1) H_D(1/2). The six timing trials hide all carries. A separate
trial sends the carry that accompanied the issuing of the next digit.
"""

import itertools
import subprocess
import sys
from dataclasses import dataclass
from fractions import Fraction as Q
from pathlib import Path

REPO = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO / "experiments/gauss-minkowski"))
sys.path.insert(0, str(REPO / "experiments/counting-extract"))
from carry_bracket import counted_fits, digit_arrivals, stride_sign  # noqa: E402
from carry_clock import walk_ticks  # noqa: E402
from farey_dyadic import cf_value, minkowski_from  # noqa: E402


def lean_words():
    """(S, mask, selector) -> the word Lean's `answer` prints, for S <= 8."""
    run = subprocess.run(
        ["lake", "env", "lean", "-DwarningAsError=true", "--run",
         str(REPO / "experiments/circuit-interface/Queries.lean")],
        cwd=REPO / "formal", stdout=subprocess.PIPE, text=True, check=True)
    words = {}
    for line in run.stdout.splitlines():
        s, mask, e, word = map(int, line.split())
        words[(s, mask, e)] = word
    return words


def heads(s):
    """Every list of positive digits with sum s, from its gap mask."""
    for x in itertools.product((0, 1), repeat=s - 1):
        ends = [0] + [i for i, cut in enumerate(x, start=1) if cut] + [s]
        yield tuple(b - a for a, b in zip(ends, ends[1:]))


def mask_of(head):
    """Leftmost gap most significant, as Queries.lean prints it."""
    s, cuts, total = sum(head), set(), 0
    for digit in head[:-1]:
        total += digit
        cuts.add(total)
    value = 0
    for position in range(1, s):
        value = 2 * value + int(position in cuts)
    return value


def scaled(head, selector):
    value = (1 << (sum(head) + 1)) * minkowski_from(list(head) + ([2] if selector else []))
    assert value.denominator == 1
    return value.numerator


def continuants(head):
    """Denominators q, r of the last two convergents of [0; head]."""
    older, fixed = 0, 1
    for digit in head:
        older, fixed = fixed, older + digit * fixed
    return fixed, older


def alias(head):
    """The other positive digit list with the same empty reading and digit sum."""
    if head[-1] > 1:
        return head[:-1] + (head[-1] - 1, 1)
    return head[:-2] + (head[-2] + 1,)


def mirror(head):
    """The head of the stride 1 - theta, reached by the multiplier 2/m."""
    if head[0] > 1:
        return (1, head[0] - 1) + head[1:]
    return (head[1] + 1,) + head[2:]


def simplest_multiplier(head):
    """The fraction of least denominator in (1, 2) whose stride has digits head, 2, ..."""
    ends = sorted((cf_value(list(head) + [2]), cf_value(list(head) + [3])))
    a, b, c, d = 1, 1, 2, 1
    while True:
        multiplier = Q(a + c, b + d)
        if stride_sign(multiplier, ends[0]) <= 0:
            a, b = multiplier.numerator, multiplier.denominator
        elif stride_sign(multiplier, ends[1]) >= 0:
            c, d = multiplier.numerator, multiplier.denominator
        else:
            return multiplier


@dataclass(frozen=True)
class Play:
    multiplier: Q
    head: tuple
    carries: tuple        # every carry through the tick on which the digit 2 closes
    letters: tuple        # (tick, rate letter) at each strict refinement
    closures: tuple       # (tick, digit) at each closure
    close_tick: int       # the head's last digit closes
    digit_tick: int       # the following digit 2 closes

    @property
    def s(self):
        return sum(self.head)

    @property
    def k0(self):
        return scaled(self.head, 0)

    @property
    def k1(self):
        return scaled(self.head, 1)

    @property
    def owed(self):
        return (self.k1 >> 2) & 1


def play(multiplier, s, horizon=64):
    """Walk exactly, issue digits by the repository's rule, stop at the digit after the head."""
    multiplier = Q(multiplier)
    while True:
        carries = [bit for _, bit in walk_ticks(multiplier, horizon)]
        completed, letters, closures, close_tick = [], [], [], None
        for tick, letter, digit in digit_arrivals(carries):
            if letter is not None:
                letters.append((tick, letter))
            if digit is None:
                continue
            closures.append((tick, digit))
            if close_tick is not None:
                head = tuple(completed)
                if digit != 2:
                    raise ValueError(f"{multiplier}: the digit after {head} is {digit}")
                assert list(head) + [2] == counted_fits(multiplier, len(head) + 1)[0]
                return Play(multiplier, head, tuple(carries[:tick]), tuple(letters),
                            tuple(closures), close_tick, tick)
            completed.append(digit)
            if sum(completed) == s:
                close_tick = tick
            elif sum(completed) > s:
                raise ValueError(f"{multiplier}: no completed head has digit sum {s}")
        horizon *= 2


# What reaches Dido beyond S, K0 and the report "the next digit is 2".
# h is a handoff tick fixed in advance and n an inspection tick fixed in advance.
OBSERVATIONS = [
    ("no observation of time",
     lambda close, digit, h, n: ()),
    ("root clock; the digit report carries its tick",
     lambda close, digit, h, n: (("digit 2 at tick", digit),)),
    ("root clock; the handoff at closure carries its tick",
     lambda close, digit, h, n: (("handed on at tick", close),)),
    ("stopwatch started by the handoff at closure",
     lambda close, digit, h, n: (("digit 2 after", digit - close),)),
    ("stopwatch started by a handoff at the scheduled tick h",
     lambda close, digit, h, n: (("handed on at tick", h), ("digit 2 after", digit - h))),
    ("root clock; asked at the scheduled tick n; no report carries a tick",
     lambda close, digit, h, n: (("asked at tick", n),)),
]


def closures_through(multiplier, ticks):
    carries = [bit for _, bit in walk_ticks(multiplier, ticks)]
    return tuple((tick, digit) for tick, _, digit in digit_arrivals(carries) if digit is not None)


def schedule(ticks):
    """Choose the handoff and inspection ticks for the specified pair of heads."""
    h = max(close for close, _ in ticks)
    n = max(digit for _, digit in ticks)
    assert all(close <= h < digit <= n for close, digit in ticks)
    return h, n


def describe(packet):
    return ", ".join(f"{label} {value}" for label, value in packet) or "nothing more"


def compare(title, first, second):
    assert (first.s, first.k0) == (second.s, second.k0) and first.owed != second.owed
    h, n = schedule([(p.close_tick, p.digit_tick) for p in (first, second)])
    for p in (first, second):
        # At h the head is complete and nothing follows it. At n the digit 2 has closed
        # and no later digit has.
        assert closures_through(p.multiplier, h) == p.closures[:-1]
        assert closures_through(p.multiplier, n) == p.closures
    print(f"{title}: S = {first.s}, K0 = {first.k0}; scheduled handoff h = {h},"
          f" scheduled inspection n = {n}")
    for p in (first, second):
        print(f"  Eve multiplies by {p.multiplier}: carries {''.join(map(str, p.carries))};"
              f" rate letters {' '.join(f'{b}@{t}' for t, b in p.letters)};"
              f" closures {' '.join(f'{d}@{t}' for t, d in p.closures)}")
        print(f"    head {p.head} closes at tick {p.close_tick}; digit 2 closes at tick"
              f" {p.digit_tick}; wait {p.digit_tick - p.close_tick}; K1 = {p.k1};"
              f" bit 2 owed = {p.owed}, carry on the digit report = {p.carries[-1]}")
    for name, observe in OBSERVATIONS:
        packets = [observe(p.close_tick, p.digit_tick, h, n) for p in (first, second)]
        verdict = ("packets differ: both plays answered" if packets[0] != packets[1]
                   else "same packet, opposite bits owed: one play lost")
        print(f"  {name}")
        print(f"    {first.head}: {describe(packets[0])} | {second.head}:"
              f" {describe(packets[1])} -> {verdict}")
    print()


def check_lean(words, plays):
    for p in plays:
        for selector, value in ((0, p.k0), (1, p.k1)):
            assert words[(p.s, mask_of(p.head), selector)] == value
    print(f"Lean's answer words agree with K0 and K1 on all {len(plays)} plays listed above")


def exact_walks(limit, words):
    """Check the closure ticks and use the issuing carry to recover Lean's digit-2 word."""
    checked = pairs = 0
    for s in range(2, limit + 1):
        for head in heads(s):
            p = play(simplest_multiplier(head), s)
            q, r = continuants(head)
            assert p.head == head
            assert (p.close_tick, p.digit_tick) == (q + r, 3 * q + r)
            assert p.owed == (len(head) + 1) % 2     # 1 exactly for an even number of digits
            # The last multiplication issued the digit. Dido receives its flag on that report.
            issuing_carry = p.carries[-1]
            expected_word = words[(s, mask_of(head), 1)]
            assert issuing_carry == ((expected_word >> 2) & 1)
            assert p.k0 + (1 if issuing_carry else -1) == expected_word == p.k1
            checked += 1
            if head < alias(head):
                other = play(simplest_multiplier(alias(head)), s)
                assert p.k0 == other.k0 and p.owed != other.owed
                assert p.digit_tick - p.close_tick == other.digit_tick - other.close_tick
                same = (p.close_tick, p.digit_tick) == (other.close_tick, other.digit_tick)
                assert same == (s == 2)
                pairs += 1
    print(f"exact walks: {checked} heads with digit sum 2..{limit} close at q + r and get"
          f" their digit 2 at 3q + r; in all {pairs} pairs with one empty reading the waits"
          f" agree, and the ticks agree only at S = 2")
    print(f"On all {checked} heads the issuing carry gives bit 2. The old word"
          " and that flag recover Lean's entire digit-2 word.")


def all_lengths(limit):
    """The paired-head deduction on continuants, and each observation's verdict."""
    pairs = 0
    separated = [0] * len(OBSERVATIONS)
    for s in range(2, limit + 1):
        seen = set()
        for head in heads(s):
            other = alias(head)
            assert sum(other) == s and alias(other) == head
            assert minkowski_from(list(head)) == minkowski_from(list(other))
            q, r = continuants(head)
            assert continuants(mirror(head)) == (q, r)
            key = (minkowski_from(list(head)), q + r)
            assert key not in seen or s == 2     # (K0, closure tick) names the head
            seen.add(key)
            if head[-1] == 1:
                continue
            assert continuants(other) == (q, q - r)
            ticks = [(q + r, 3 * q + r), (2 * q - r, 4 * q - r)]
            assert (ticks[0] == ticks[1]) == (head == (2,))
            h, n = schedule(ticks)
            # A third digit closes no earlier than 5q + 2r on one play, 7q - 2r on the other.
            assert n < min(5 * q + 2 * r, 7 * q - 2 * r)
            for index, (_, observe) in enumerate(OBSERVATIONS):
                packets = [observe(close, digit, h, n) for close, digit in ticks]
                separated[index] += packets[0] != packets[1]
            pairs += 1
    print(f"continuants: {pairs} pairs with one empty reading, digit sums 2..{limit};"
          " mirror heads share both denominators")
    for (name, _), count in zip(OBSERVATIONS, separated):
        print(f"  {count:6} pairs separated: {name}")


def check_six_position_schedule():
    """Both heads have S=6. A handoff must fall at or after closure and before the next digit."""
    early = play(Q(29, 26), 6)
    late = play(Q(112, 73), 6)
    assert (early.head, early.k0, early.close_tick, early.digit_tick) == ((6,), 4, 7, 19)
    assert (late.head, late.k0, late.close_tick, late.digit_tick) == ((1,) * 6, 84, 21, 47)
    assert early.digit_tick < late.close_tick
    print(f"S=6: {early.head} receives digit 2 at {early.digit_tick}, before"
          f" {late.head} closes at {late.close_tick}. No handoff tick serves both.")


def main():
    three = [play(Q(11, 9), 3), play(Q(22, 17), 3)]
    two = [play(Q(4, 3), 2), play(Q(3, 2), 2)]
    assert [p.head for p in three] == [(3,), (2, 1)] and [p.head for p in two] == [(2,), (1, 1)]
    assert all(p.multiplier == simplest_multiplier(p.head) for p in three + two)
    compare("The pair at digit sum three", *three)
    compare("The control at digit sum two", *two)
    mirrors = [play(2 / p.multiplier, 3) for p in three]
    assert [p.head for p in mirrors] == [mirror(p.head) for p in three]
    # On the walks by m and 2/m the carries agree at tick 1 and are complementary from
    # tick 2 on, and each rate letter arrives on the same tick, complemented.
    for p, m in list(zip(three, mirrors)) + [tuple(two)]:
        assert p.multiplier * m.multiplier == 2
        assert p.carries[0] == m.carries[0] == 0
        assert all(a + b == 1 for a, b in zip(p.carries[1:], m.carries[1:]))
        assert [(t, 1 - b) for t, b in p.letters] == list(m.letters)
    # At tick 10 the walk by 11/9 has issued its digit 2 and the walk by 22/17 has not,
    # so an inspection scheduled then would find the report on one play only.
    assert closures_through(three[0].multiplier, 10) == three[0].closures
    assert closures_through(three[1].multiplier, 10) == three[1].closures[:-1]
    print("The four heads of digit sum three")
    for p in three + mirrors:
        print(f"  multiplier {str(p.multiplier):6} head {str(p.head):10} K0 {p.k0:2}  K1 {p.k1:2}"
              f"  closes at {p.close_tick}  digit 2 at {p.digit_tick}")
    print()
    words = lean_words()
    check_lean(words, three + two + mirrors)
    exact_walks(8, words)
    check_six_position_schedule()
    all_lengths(18)


if __name__ == "__main__":
    main()
