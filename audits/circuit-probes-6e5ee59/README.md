# Probes of the circuit branch at `6e5ee59`

These files questioned `circuit-complexity-handoff` at `6e5ee59`. They are outside the library and the kernel replay, and nothing on the circuit branch depends on them. Commit `c789ba2` holds the five scratch files byte for byte as they were run for the report of 2026-12-04. The commit after it makes the scripts find the repository from their own location, removes the cache `rows.txt`, and adds the clock comparison. `git diff c789ba2 HEAD -- audits/circuit-probes-6e5ee59` shows every change, and the last section lists them. [Clock comparison](../HANDOFF-CLOCK-COMPARISON.md)

## What each file checks

| File | What it checks | Support |
| --- | --- | --- |
| `clock_comparison.py` | Six timing observations on pairs with one empty reading, the carry on the move issuing digit 2, and the window for a scheduled handoff | Exact walks on main’s receiver through $S=8$, checked against Lean’s answer words. Enumeration of continuants through $S=18$. |
| `ClockControls.lean` | The heads and readings of those walks at digit sums two and three | Lean, by `decide` |
| `Probe.lean` | Four record-width statements and one statement about a common future, listed below | Lean, standard axioms |
| `probes.py` | Pattern counts for the four questions of the review and four further ones. The oracle is Lean’s words for $S\le8$, checked against the exact digit evaluator. | Enumeration |
| `ticks.py` | Closure ticks against main’s receiver, how many heads share a tick or a wait, and the receiver’s cells at a public tick | Enumeration |
| `gates.py` | Gate count and depth of the two emitted netlists against the stated bounds | Measurement of the generated netlists |

## Run

Run these from the repository root after the README Lean passes. The two Python commands marked `# Lean` call `lake` for the words Lean’s `answer` prints. [Build and kernel replay](../../README.md#reproduce-the-lean-passes)

```sh
python3 -B audits/circuit-probes-6e5ee59/clock_comparison.py   # Lean
python3 -B audits/circuit-probes-6e5ee59/probes.py             # Lean
python3 -B audits/circuit-probes-6e5ee59/ticks.py
python3 -B audits/circuit-probes-6e5ee59/gates.py
(cd formal && lake env lean -DwarningAsError=true ../audits/circuit-probes-6e5ee59/ClockControls.lean)
(cd formal && lake env lean -DwarningAsError=true ../audits/circuit-probes-6e5ee59/Probe.lean)
```

## The statements in `Probe.lean`

Write $n=S-1$ for the number of gaps, `answer x e j` for bit $j$ of the word with selector $e$, and `state x k` for the parity of the first $k$ gaps. A record is a function into `Fin b → Bool`.

- **`upgrade_iff`.** Dido already holds the whole word of the empty continuation. A record of $b$ bits lets her return every bit of the digit-2 word exactly when $\min(n,1)\le b$. [Statement](Probe.lean#L25)
- **`selector_one_bit`.** At any one public index, one bit answers both selectors. The record is the digit-2 bit at that index. [Statement](Probe.lean#L84)
- **`cutCount`.** For a menu $T$ of gap positions and a cut $t$, the number of distinct nonzero values of $\min(k,t)$ over the positions $k\in T$, counted from one. This is $m_T(t)$ of the review. [Definition](Probe.lean#L109)
- **`same_future`.** If two masks agree from gap $t$ on, then at every position $k\ge t$ their states differ exactly as they did at $t$. The all-zero future therefore shows every distinction that a common future can show. [Statement](Probe.lean#L170)
- **`promise_iff`.** On masks whose gaps from position $t$ on are all zero, a record of $b$ bits answers every state on the menu exactly when `cutCount T t` $\le b$. [Statement](Probe.lean#L275)
- **`cut_iff`.** Alice’s record may depend only on the gaps below $t$. The reader sees the record, the gaps from $t$ on and the request. Such a pair exists exactly when `cutCount T t` $\le b$. The lower bound never uses the restriction on Alice, and both theorems use one lower bound and one construction. [Statement](Probe.lean#L292)

The file compiles with warnings as errors. `same_future` depends on `propext` and `Quot.sound`, and the other four also on `Classical.choice`.

## Recorded output

`probes.py`. The labels Q1 to Q4 are the four questions of the review. Q5, Q7, Q8 and Q10 are the further ones: a late selector at a public index, one record bit with error allowed, the counts of completions, and the digit-2 reading as a single probe.

```text
oracle: 510 Lean words equal the exact digit evaluation
Q1: 255 public menus, 21845 menu/mask pairs, each menu has 2^|T| patterns; private singleton needs 2^n records; empty words 2^max(n-1,0)
Q2: given the empty word, the digit-2 word has 2 candidates (n>=1), K1 = K0 +/- 1, and a menu T costs [n in T] further bits
Q3: 1792 (length, zero-suffix promise, menu) cases: patterns = 2^m_T(n-d); with last gap zero every single state still takes both values
Q4: 1793 (length, menu, cut) cases (769 through six gaps): future-behaviour classes = 2^m_T(t)
Q5: late selector at any one public index: at most 2 patterns (1 bit); late index: 2^n (digit 2 or both), 2^max(n-1,0) (empty)
    81048 mixed public query sets: patterns = 2^(distinct nonconstant states)
Q7: n=3, full menu, ONE record bit, uniform mask and request: best deterministic success 3/4 (one stored state gives 2/3)
    with three shared coins the same one bit answers EVERY play with probability 3/4
Q8: 14112 counting instances (1^S, p, e, j): {'decided': 13180, 'exactly half': 932}
Q10: 4096 heads of every digit sum 0..12: the digit-2 reading alone is injective; the empty reading has 2047 collisions, all pairs of equal digit sum
```

`clock_comparison.py`, after the two plays and their packets:

```text
Lean's answer words agree with K0 and K1 on all 6 plays listed above
exact walks: 254 heads with digit sum 2..8 close at q + r and get their digit 2 at 3q + r; in all 127 pairs with one empty reading the waits agree, and the ticks agree only at S = 2
On all 254 heads the issuing carry gives bit 2. The old word and that flag recover Lean's entire digit-2 word.
S=6: (6,) receives digit 2 at 19, before (1, 1, 1, 1, 1, 1) closes at 21. No handoff tick serves both.
continuants: 131071 pairs with one empty reading, digit sums 2..18; mirror heads share both denominators
       0 pairs separated: no observation of time
  131070 pairs separated: root clock; the digit report carries its tick
  131070 pairs separated: root clock; the handoff at closure carries its tick
       0 pairs separated: stopwatch started by the handoff at closure
  131070 pairs separated: stopwatch started by a handoff at the scheduled tick h
       0 pairs separated: root clock; asked at the scheduled tick n; no report carries a tick
```

`ticks.py`, the rows at digit sum 18 and the closing lines. The 131,072 heads close between ticks 19 and 6,765.

| Heads of digit sum 18 that share | At most |
| --- | ---: |
| a closure tick $q+r$ | 124 |
| the tick $3q+r$ of a following digit 2 | 60 |
| the wait $2q$ | 204, among 2,803 distinct waits |
| both ticks, that is $q$ and $r$ | 2 |

```text
alias pairs (same empty reading), S = 2..18: equal closure tick in 1 case(s) [((1, 1), (2,))]; equal digit-2 arrival tick in 1 case(s)
mirror pairs (first gap flipped): continuants differ in 0 cases
receiver states: for every tick 1..60 the heads closed by that tick, the empty head included, give distinct receiver cells and exhaust them
  at tick 33 there are 344 such heads (8.4 label bits); one of them is (32), whose mask has 31 gaps
```

`gates.py` at $S=200$, with $W=S+2$ and $q=\lceil\log_2W\rceil$: the ripple netlist has 322,805 gates, which is $2+(8W+1)(S-1)+4(2^q-1)$ exactly, against a stated bound of 362,804. Its depth is 1,411 against a stated bound of 361,807. The shared netlist has 2,608 gates and depth 58 against a stated bound of 75.

## Three statements about a head and a tick

Let $q$ and $r$ be the denominators of the last two convergents of a head $D$, and $N$ a tick of Eve’s walk.

- $D$ **closes exactly at** $N$ when $q+r=N$. For $2\le N\le60$ there are $\varphi(N)$ such heads over all digit sums.
- $D$ **has closed by** $N$ when $q+r\le N$. Counting the empty head, there are $\sum_{k\le N}\varphi(k)$ of these, about $0.3N^2$, and they correspond one to one with the receiver’s cells at tick $N$. `receiver_states` checks this against main’s `CarryReceiver.from_completed` for $N\le60$.
- $D$ **is still the complete head at** $N$ on a given walk when it has closed by $N$ and no later digit has.

The report of 2026-12-04 inferred from the cell count that $S-1$ never exceeds about $2\log_2N$ for a head observed by tick $N$. **That inference was wrong.** The cell count bounds the bits that label a reachable receiver state at a public tick. It does not bound the length of a mask represented there. The head $(32)$ closes at tick 33 and has 31 gaps, while 344 heads have closed by tick 33 and 9 bits label them. The tick bounds the mask only through $S\le N-1$, which the head $(S)$ attains. The logarithmic bound $S\le\log_2N/\log_2\frac{1+\sqrt5}{2}$, about $1.44\log_2N$, holds for a digit sum all of whose heads have closed by $N$, that is for $N\ge F_{S+2}$.

## Changes after `c789ba2`

- All three scripts take the repository root from their own path. Each docstring gives its command.
- `probes.py` asks Lean for the rows on every run and no longer writes `rows.txt`. The file is removed.
- `ticks.py` labels the two counts of heads “closed by tick” where it said “admissible by tick”, adds the column of heads sharing a wait, and adds `receiver_states`.
- `Probe.lean` gains `same_future` and its axiom report, and a header with the command.
- `clock_comparison.py`, `ClockControls.lean` and this file are new.
- On integration into main, the clock comparison also checks the issuing carry against Lean’s digit-2 word for all heads with $2\le S\le8$. Two exact walks at $S=6$ demonstrate that choosing one handoff tick for every head of a given sum can fail. [Timing audit](../HANDOFF-CLOCK-COMPARISON.md#when-can-the-handoff-be-scheduled)
