"""At which tick of Eve's walk does a completed head close? Main's carry receiver is the judge.

Run from the repository root with Python 3.9+ (no Lean needed):

    python3 -B audits/circuit-probes-6e5ee59/ticks.py

Three statements about a head D and a tick N are kept apart. D closes exactly at N when
N = q + r for the last two convergent denominators. D has closed by N when q + r <= N.
D is still the complete head at N on a given walk when no later digit has closed by N.
"""

import itertools
import math
import sys
from collections import Counter, defaultdict
from fractions import Fraction as Q
from pathlib import Path

REPO = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO / "experiments/gauss-minkowski"))
sys.path.insert(0, str(REPO / "experiments/counting-extract"))
from carry_bracket import CarryReceiver, counted_fits, digit_arrivals  # noqa: E402
from carry_clock import walk_ticks  # noqa: E402
from farey_dyadic import cf_value, minkowski_from  # noqa: E402


def heads(s):
    for x in itertools.product((0, 1), repeat=s - 1):
        ends = [0] + [i for i, cut in enumerate(x, start=1) if cut] + [s]
        yield tuple(b - a for a, b in zip(ends, ends[1:]))


def continuants(d):
    older, fixed = 0, 1
    for a in d:
        older, fixed = fixed, older + a * fixed
    return fixed, older            # q_k, q_(k-1)


def closure(d):                    # tick at which the last digit of d closes
    qk, qp = continuants(d)
    return qk + qp


def arrival2(d):                   # tick at which a following digit 2 closes
    qk, qp = continuants(d)
    return 3 * qk + qp


def alias(d):                      # (..., a+1) <-> (..., a, 1): same empty reading
    return d[:-1] + (d[-1] - 1, 1) if d[-1] > 1 else d[:-2] + (d[-2] + 1,)


def mirror(d):                     # stride theta <-> 1 - theta: flips the FIRST gap
    return (1, d[0] - 1) + d[1:] if d[0] > 1 else (d[1] + 1,) + d[2:]


def closure_ticks_from_receiver(carries, count):
    ticks = [tick for tick, _, digit in digit_arrivals(carries) if digit is not None]
    return ticks[:count]


def check_formula_with_receiver():
    checked = 0
    for s in range(1, 8):
        for d in heads(s):
            full = list(d) + [2, 3, 5, 7, 11]
            theta = cf_value(full)
            horizon = arrival2(d) + 3
            assert horizon < theta.denominator
            carries = [(n * theta.numerator) // theta.denominator
                       - ((n - 1) * theta.numerator) // theta.denominator
                       for n in range(1, horizon + 1)]
            got = closure_ticks_from_receiver(carries, len(d) + 1)
            want = [closure(d[:i]) for i in range(1, len(d) + 1)] + [arrival2(d)]
            assert got == want, (d, got, want)
            checked += 1
    print(f"receiver: closure ticks q_k + q_(k-1) and digit-2 arrival 3q_k + q_(k-1) "
          f"match CarryReceiver on {checked} heads (S <= 7, synthetic slopes)")
    # Real rational multipliers for every head with S <= 4.
    found = {}
    want = {d for s in range(1, 5) for d in heads(s)}
    for den in range(2, 400):
        for num in range(den + 1, 2 * den):
            if math.gcd(num, den) != 1:
                continue
            m = Q(num, den)
            try:
                digits, _ = counted_fits(m, 5)
            except ValueError:
                continue
            for k in range(1, 5):
                d = tuple(digits[:k])
                if d in want and d not in found and digits[k] == 2:
                    found[d] = m
        if len(found) == len(want):
            break
    assert len(found) == len(want), sorted(want - set(found))
    for d, m in sorted(found.items()):
        horizon = arrival2(d)
        carries = [bit for _, bit in walk_ticks(m, horizon)]
        got = closure_ticks_from_receiver(carries, len(d) + 1)
        assert got[len(d) - 1] == closure(d) and got[len(d)] == arrival2(d), (d, m, got)
    print(f"          and on real multiply-and-halve walks for all {len(found)} heads with S <= 4, e.g. "
          + ", ".join(f"{d}:{m}" for d, m in sorted(found.items())[:6]))


def totient_sum(n):
    return sum(sum(1 for a in range(1, k + 1) if math.gcd(a, k) == 1) for k in range(1, n + 1))


def tables():
    fib = [0, 1]
    while len(fib) < 40:
        fib.append(fib[-1] + fib[-2])
    print()
    print("  S  masks  first..last closure tick  F(S+2)  most heads closing at one tick"
          "  closed by tick 2S, S^2 (label bits)   cells at tick F(S+2) (label bits)")
    for s in range(1, 19):
        hs = list(heads(s))
        taus = Counter(closure(d) for d in hs)
        lo, hi = min(taus), max(taus)
        assert lo == s + 1 and hi == fib[s + 2]
        a2 = sum(1 for d in hs if closure(d) <= 2 * s)
        asq = sum(1 for d in hs if closure(d) <= s * s)
        cells = totient_sum(hi) if hi <= 3000 else None
        print(f" {s:2} {len(hs):6}  {lo:4}..{hi:<6} {fib[s + 2]:6}  {max(taus.values()):6}"
              f"                    {a2:6} ({math.log2(max(a2,1)):4.1f})  {asq:6} ({math.log2(max(asq,1)):4.1f})"
              f"      " + (f"{cells} ({math.log2(cells):.1f})" if cells else "-"))
    print()
    same_tau = same_arrival = 0
    alias_examples, mirror_fail = [], 0
    timed_classes = Counter()
    by_s_arrival = defaultdict(Counter)
    by_s_wait = defaultdict(Counter)
    by_s_closure_arrival = defaultdict(Counter)
    for s in range(2, 19):
        for d in heads(s):
            o = alias(d)
            assert minkowski_from(list(d)) == minkowski_from(list(o)) and sum(o) == s
            if d < o:
                if closure(d) == closure(o):
                    same_tau += 1
                    alias_examples.append((d, o))
                if arrival2(d) == arrival2(o):
                    same_arrival += 1
            mr = mirror(d)
            assert sum(mr) == s and mirror(mr) == d
            if continuants(d) != continuants(mr):
                mirror_fail += 1
            by_s_arrival[s][arrival2(d)] += 1
            by_s_closure_arrival[s][continuants(d)] += 1
            by_s_wait[s][continuants(d)[0]] += 1
    print(f"alias pairs (same empty reading), S = 2..18: equal closure tick in {same_tau} case(s) "
          f"{alias_examples}; equal digit-2 arrival tick in {same_arrival} case(s)")
    print(f"mirror pairs (first gap flipped): continuants differ in {mirror_fail} cases")
    print()
    print("  S  heads sharing (q_k, q_(k-1)): max   heads sharing digit-2 arrival tick: max"
          "   heads sharing q_k, the wait 2 q_k: max (distinct waits)")
    for s in range(2, 19):
        print(f" {s:2}   {max(by_s_closure_arrival[s].values()):3}"
              f"                                 {max(by_s_arrival[s].values()):3}"
              f"                                       {max(by_s_wait[s].values()):5}"
              f" ({len(by_s_wait[s])})")


def closed_by(n):
    """Every head, the empty one included, whose last digit has closed by tick n."""
    stack = [((), 0, 1)]
    while stack:
        head, older, fixed = stack.pop()
        yield head
        digit = 1
        while older + digit * fixed + fixed <= n:
            stack.append((head + (digit,), fixed, older + digit * fixed))
            digit += 1


def receiver_states(limit):
    """At a public tick the receiver's cells are the heads closed by then, one cell each."""
    for n in range(1, limit + 1):
        found = list(closed_by(n))
        cells = set()
        for head in found:
            c = CarryReceiver.from_completed(n, head).rate_cell
            assert c.b <= n and c.d <= n < c.b + c.d
            cells.add((c.a, c.b, c.c, c.d))
        assert len(cells) == len(found) == totient_sum(n)
        exact = sum(1 for head in found if closure(head) == n)
        assert n == 1 or exact == totient_sum(n) - totient_sum(n - 1)
    n = 33
    count = sum(1 for _ in closed_by(n))
    assert (32,) in set(closed_by(n))
    print()
    print(f"receiver states: for every tick 1..{limit} the heads closed by that tick, the empty"
          " head included, give distinct receiver cells and exhaust them")
    print(f"  at tick {n} there are {count} such heads ({math.log2(count):.1f} label bits);"
          " one of them is (32), whose mask has 31 gaps")


if __name__ == "__main__":
    check_formula_with_receiver()
    tables()
    receiver_states(60)
