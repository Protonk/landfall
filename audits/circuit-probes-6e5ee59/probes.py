"""Adversarial pattern counts against the Lean-emitted answers of the circuit branch.

Oracle: rows printed by experiments/circuit-interface/Queries.lean (Lean's `answer`),
re-checked here against the exact digit evaluator. n = S - 1 gaps, 0 <= n <= 7.
"""

import itertools
import math
import random
import subprocess
import sys
from collections import defaultdict
from fractions import Fraction as Q
from pathlib import Path

REPO = Path("/Users/raccoon/Desktop/Math/landfall")
sys.path.insert(0, str(REPO / "experiments/gauss-minkowski"))
from farey_dyadic import minkowski_from  # noqa: E402

HERE = Path(__file__).resolve().parent


def lean_rows():
    cache = HERE / "rows.txt"
    if not cache.exists():
        run = subprocess.run(
            ["lake", "env", "lean", "-DwarningAsError=true", "--run",
             str(REPO / "experiments/circuit-interface/Queries.lean")],
            cwd=REPO / "formal", stdout=subprocess.PIPE, text=True, check=True)
        cache.write_text(run.stdout)
    rows = {}
    for line in cache.read_text().splitlines():
        s, mask, e, row = map(int, line.split())
        rows[(s, mask, e)] = row
    return rows


ROWS = lean_rows()
NS = range(0, 8)


def masks(n):
    return list(itertools.product((0, 1), repeat=n))


def mask_int(x):
    v = 0
    for b in x:
        v = 2 * v + b
    return v


def word(x, e):
    return ROWS[(len(x) + 1, mask_int(x), e)]


def ans(x, e, j):
    return (word(x, e) >> j) & 1


def q_of(n):
    return (n + 2).bit_length()


def digits_of(x):
    s = len(x) + 1
    ends = [0] + [i for i, cut in enumerate(x, start=1) if cut] + [s]
    return [b - a for a, b in zip(ends, ends[1:])]


def P(x, k):
    return sum(x[:k]) % 2


def subsets(items):
    items = list(items)
    for r in range(len(items) + 1):
        yield from itertools.combinations(items, r)


def m_cut(T, t):
    return len({min(k, t) for k in T} - {0})


def check_oracle():
    count = 0
    for n in NS:
        s = n + 1
        for x in masks(n):
            d = digits_of(x)
            for e in (0, 1):
                exact = (1 << (s + 1)) * minkowski_from(d + ([2] if e else []))
                assert exact.denominator == 1 and word(x, e) == exact.numerator
                count += 1
    print(f"oracle: {count} Lean words equal the exact digit evaluation")


def q1_menus():
    menus = pairs = 0
    for n in NS:
        s = n + 1
        for T in subsets(range(1, n + 1)):
            pats = {tuple(ans(x, 1, s + 1 - k) for k in T) for x in masks(n)}
            assert len(pats) == 2 ** len(T)
            menus += 1
            pairs += 2 ** n
        # A private singleton: one sender must serve every k.
        full = {tuple(ans(x, 1, s + 1 - k) for k in range(1, n + 1)) for x in masks(n)}
        assert len(full) == 2 ** n
        empties = {word(x, 0) for x in masks(n)}
        assert len(empties) == 2 ** max(n - 1, 0)
    print(f"Q1: {menus} public menus, {pairs} menu/mask pairs, each menu has 2^|T| patterns;"
          " private singleton needs 2^n records; empty words 2^max(n-1,0)")


def q2_upgrade():
    for n in NS:
        s = n + 1
        groups = defaultdict(list)
        for x in masks(n):
            groups[word(x, 0)].append(x)
        sizes = {len({word(x, 1) for x in g}) for g in groups.values()}
        assert sizes == ({2} if n >= 1 else {1}), (n, sizes)
        for g in groups.values():
            # the two members differ exactly in the last gap
            if n >= 1:
                assert len(g) == 2 and g[0][:-1] == g[1][:-1] and g[0][-1] != g[1][-1]
                assert {word(x, 1) - word(x, 0) for x in g} == {-1, 1}
        for T in subsets(range(1, n + 1)):
            worst = max(len({tuple(ans(x, 1, s + 1 - k) for k in T) for x in g})
                        for g in groups.values())
            assert worst == (2 if n in T else 1)
    print("Q2: given the empty word, the digit-2 word has 2 candidates (n>=1), K1 = K0 +/- 1,"
          " and a menu T costs [n in T] further bits")


def q3_promise():
    cases = 0
    for n in range(1, 8):
        s = n + 1
        for d in range(0, n + 1):          # last d gaps promised zero
            keep = [x for x in masks(n) if not any(x[n - d:])]
            for T in subsets(range(1, n + 1)):
                pats = {tuple(ans(x, 1, s + 1 - k) for k in T) for x in keep}
                assert len(pats) == 2 ** m_cut(T, n - d), (n, d, T)
                cases += 1
        if n >= 2:
            keep = [x for x in masks(n) if x[-1] == 0]
            for k in range(1, n + 1):
                assert {ans(x, 1, s + 1 - k) for x in keep} == {0, 1}
    print(f"Q3: {cases} (length, zero-suffix promise, menu) cases: patterns = 2^m_T(n-d);"
          " with last gap zero every single state still takes both values")


def q4_cut():
    combos = through6 = 0
    for n in NS:
        s = n + 1
        for T in subsets(range(1, n + 1)):
            for t in range(n + 1):
                classes = set()
                for u in masks(t):
                    sig = tuple(ans(u + v, 1, s + 1 - k) for v in masks(n - t) for k in T)
                    classes.add(sig)
                assert len(classes) == 2 ** m_cut(T, t), (n, T, t)
                combos += 1
                through6 += n <= 6
    print(f"Q4: {combos} (length, menu, cut) cases ({through6} through six gaps):"
          " future-behaviour classes = 2^m_T(t)")


def state_key(n, e, j):
    """Which prefix state the encoded query reads (None for a constant)."""
    if e == 1 and j in (1, 2):
        k = n
    elif j >= 3:
        k = n + 2 - j
        if e == 0 and k > n - 1:
            k = 0
    else:
        k = 0
    return k if k >= 1 else None


def q5_selector():
    for n in NS:
        qn = q_of(n)
        per_index = []
        for j in range(1 << qn):
            pats = {(ans(x, 0, j), ans(x, 1, j)) for x in masks(n)}
            per_index.append(len(pats))
        both = len({(word(x, 0), word(x, 1)) for x in masks(n)})
        only1 = len({word(x, 1) for x in masks(n)})
        only0 = len({word(x, 0) for x in masks(n)})
        assert max(per_index) == (2 if n >= 1 else 1)
        assert (both, only1, only0) == (2 ** n, 2 ** n, 2 ** max(n - 1, 0))
    print("Q5: late selector at any one public index: at most 2 patterns (1 bit);"
          " late index: 2^n (digit 2 or both), 2^max(n-1,0) (empty)")
    # Arbitrary public sets of (selector, index) pairs.
    rng = random.Random(1)
    tested = 0
    for n in NS:
        qn = q_of(n)
        queries = [(e, j) for e in (0, 1) for j in range(1 << qn)]
        if n <= 2:
            family = subsets(queries)
        else:
            family = (tuple(q for q in queries if rng.random() < rng.choice((0.1, 0.3, 0.6)))
                      for _ in range(3000))
        for Qs in family:
            pats = {tuple(ans(x, e, j) for e, j in Qs) for x in masks(n)}
            states = {state_key(n, e, j) for e, j in Qs} - {None}
            assert len(pats) == 2 ** len(states), (n, Qs)
            tested += 1
    print(f"    {tested} mixed public query sets: patterns = 2^(distinct nonconstant states)")


def q7_error():
    n, s = 3, 4
    xs = masks(n)
    states = {x: tuple(ans(x, 1, s + 1 - k) for k in (1, 2, 3)) for x in xs}
    best = Q(0)
    for send in itertools.product((0, 1), repeat=len(xs)):
        total = 0
        for k in range(3):
            for r in (0, 1):
                col = [states[x][k] for x, rec in zip(xs, send) if rec == r]
                total += max(col.count(0), col.count(1))
        best = max(best, Q(total, 3 * len(xs)))
    print(f"Q7: n=3, full menu, ONE record bit, uniform mask and request:"
          f" best deterministic success {best} (one stored state gives 2/3)")
    # shared coins: every play succeeds with probability 3/4
    worst = Q(1)
    for x in xs:
        y = states[x]
        for k in range(3):
            good = 0
            for c in itertools.product((0, 1), repeat=3):
                z = [a ^ b for a, b in zip(y, c)]
                rec = int(sum(z) >= 2)
                good += (rec ^ c[k]) == y[k]
            worst = min(worst, Q(good, 8))
    print(f"    with three shared coins the same one bit answers EVERY play with probability {worst}")


def q8_counts():
    instances = 0
    hist = defaultdict(int)
    for n in NS:
        for plen in range(n + 1):
            m = n - plen
            for p in masks(plen):
                for e in (0, 1):
                    for j in range(1 << q_of(n)):
                        c = sum(ans(p + z, e, j) for z in masks(m))
                        if m == 0:
                            kind = "decided"
                        elif c in (0, 2 ** m):
                            kind = "decided"
                        elif c == 2 ** (m - 1):
                            kind = "exactly half"
                        else:
                            kind = "other"
                        hist[kind] += 1
                        instances += 1
    print(f"Q8: {instances} counting instances (1^S, p, e, j): {dict(hist)}")


def q10_probe():
    seen0, seen1 = defaultdict(list), defaultdict(list)
    heads = [()]
    for s in range(1, 13):
        for x in masks(s - 1):
            heads.append(tuple(digits_of(x)))
    for d in heads:
        seen0[minkowski_from(list(d))].append(d)
        seen1[minkowski_from(list(d) + [2])].append(d)
    assert all(len(v) == 1 for v in seen1.values())
    clash = [v for v in seen0.values() if len(v) > 1]
    assert all(len(v) == 2 and sum(v[0]) == sum(v[1]) for v in clash)
    print(f"Q10: {len(heads)} heads of every digit sum 0..12: the digit-2 reading alone is"
          f" injective; the empty reading has {len(clash)} collisions, all pairs of equal digit sum")


if __name__ == "__main__":
    check_oracle()
    q1_menus()
    q2_upgrade()
    q3_promise()
    q4_cut()
    q5_selector()
    q7_error()
    q8_counts()
    q10_probe()
