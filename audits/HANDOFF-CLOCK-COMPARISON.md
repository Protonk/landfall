# A root clock and a handoff stopwatch on a completed head

Eve multiplies by $11/9$ on one play and by $22/17$ on another, halving whenever the product reaches two. Alice receives one carry per tick and the elapsed tick. On the walk by $11/9$ the head $(3)$ closes at tick 4. On the walk by $22/17$ the head $(2,1)$ closes at tick 5. Both heads have digit sum $S=3$ and the same scaled reading of the empty continuation, $K_0=2^{S+1}H_D(0)=4$. Each walk issues the digit 2 next. The readings $K_1=2^{S+1}H_D(1/2)$ are then 3 and 5, so at bit 2 Dido owes 0 on the walk by $11/9$ and 1 on the walk by $22/17$. The walks are exact, main’s rule issues the digits, and Lean checks the heads and their readings. [The plays](circuit-probes-6e5ee59/clock_comparison.py#L132) · [Heads and readings at digit sum three](circuit-probes-6e5ee59/ClockControls.lean#L12) · [Main’s digit issuer](../experiments/gauss-minkowski/carry_bracket.py#L108)

**Result.** A tick read on a clock that runs from Eve’s start separates the two plays. The heads close at ticks 4 and 5 and their digits 2 at ticks 10 and 11. The wait from the head’s closure to the digit is 6 ticks on both, so a stopwatch started by the handoff at closure does not separate them. At $S=2$ the heads $(2)$ and $(1,1)$ close at tick 3 and receive their digit 2 at tick 7, and no observation of time below separates them.

| Eve multiplies by | Carries to the head’s closure | Carries from there to the digit 2 | Head | Head closes | Digit 2 closes | Wait | $K_0$ | $K_1$ | Bit 2 owed |
| --- | --- | --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| $11/9$ | `0001` | `001000` | $(3)$ | tick 4 | tick 10 | 6 | 4 | 3 | 0 |
| $22/17$ | `00100` | `100101` | $(2,1)$ | tick 5 | tick 11 | 6 | 4 | 5 | 1 |
| $4/3$ | `001` | `0100` | $(2)$ | tick 3 | tick 7 | 4 | 4 | 3 | 0 |
| $3/2$ | `010` | `1011` | $(1,1)$ | tick 3 | tick 7 | 4 | 4 | 5 | 1 |

The last two rows are the control, main’s encounter at tick three on the walks by $4/3$ and $3/2$. [Common-suffix encounter](../CHANGE-EVALUATION.md#which-pieces-compose) · [Its Boolean form](../CIRCUIT-INTERFACE.md#the-play-at-the-cut) · [Readings at digit sum two](../formal/Arithmetic/CircuitInterface.lean#L194)

## Who holds what

- **Alice** receives one carry per tick and the elapsed tick, as main’s carry-only receiver does. At the head’s closure she knows the head, the tick and $K_0$. [Receiver interface](../CARRY-CELLS.md#what-arrives)
- **The handoff** gives Dido $K_0$ and nothing else from Alice. The digit sum $S$ and the rules of the walk are public. A tick or a wait reaches Dido only where a row of the next table says so.
- **Dido** holds $S$ and $K_0$. She is later told that the next digit is 2. She sees no carry and no rate letter, and she is not told how many digits the head has. Any of the three would settle her answer. After closure the carries differ. The rate letter that closes the head is 1 on $(3)$ and 0 on $(2,1)$. The bit owed is 1 exactly when the number of digits is even. [`answer_bits`](../formal/Arithmetic/PrefixParity.lean#L130)
- **Success** is the correct bit 2 of $K_1$ on both plays of a pair. The two bits owed differ, so Dido has a rule exactly when what she holds differs between the two plays.

## Six observations of time

A **root clock** counts Eve’s ticks from her start at $x_0=1$. A **stopwatch** counts ticks from the moment a packet reaches Dido. A **scheduled** tick is fixed before the play and is the same on both plays. Main’s *duration* is a digit’s length in binary positions, and $S$ is the sum of those. The **wait** here is counted in Eve’s ticks, from the head’s closure to the closure of the next digit. Each row lists what Dido holds beyond $S$, $K_0$ and the report of the digit 2. [The six observations](circuit-probes-6e5ee59/clock_comparison.py#L161) · [Comparison of a pair](circuit-probes-6e5ee59/clock_comparison.py#L194)

| | What reaches Dido about time | When she must answer | On the walk by $11/9$ | On the walk by $22/17$ | Pair at $S=3$ | Control at $S=2$ |
| ---: | --- | --- | --- | --- | --- | --- |
| 1 | Nothing | when the digit report arrives | nothing more | nothing more | one play lost | one play lost |
| 2 | The digit report carries its tick on the root clock | at that tick | digit 2 at tick 10 | digit 2 at tick 11 | **both answered** | tick 7 on both, one play lost |
| 3 | The handoff at closure carries its tick on the root clock | when the digit report arrives | handed on at tick 4 | handed on at tick 5 | **both answered** | tick 3 on both, one play lost |
| 4 | A stopwatch started by the handoff at closure | when the digit report arrives | digit 2 after 6 ticks | digit 2 after 6 ticks | one play lost | 4 ticks on both, one play lost |
| 5 | A stopwatch started by a handoff at scheduled tick 5 | when the digit report arrives | digit 2 after 5 ticks | digit 2 after 6 ticks | **both answered** | handoff at tick 3, then 4 ticks on both, one play lost |
| 6 | The root clock, read at scheduled tick 11. The digit report carries no tick | at tick 11 | asked at tick 11 | asked at tick 11 | one play lost | asked at tick 7 on both, one play lost |

**Replacing a tick by a wait changes the answer at digit sum three and leaves it unchanged at digit sum two.** Rows 2 and 4 differ only in that replacement. At digit sum three the ticks 10 and 11 become the waits 6 and 6, and Dido loses one play. At digit sum two the ticks are 7 and 7 and the waits are 4 and 4, so she loses one play with either.

Rows 5 and 6 need a tick that is the same on both plays. Both heads are complete, with no later digit issued, from tick 5 through tick 9. At tick 11 both walks have issued the digit 2 and no later digit. The script asserts both conditions on the exact walks. Tick 10 would not serve for row 6. The walk by $11/9$ has issued its digit 2 by then and the walk by $22/17$ has not, so the presence of the report would itself tell Dido the tick. [Schedule conditions](circuit-probes-6e5ee59/clock_comparison.py#L182)

## Why the wait says nothing

Let $q$ be the denominator of $[0;D]$ and $r$ the denominator of the convergent before it. A head of one digit has $r=1$, from $0/1$. The rate letter that closes the head arrives at tick $q+r$. A next digit $a$ makes the two denominators $aq+r$ and $q$, and closes at tick $(a+1)q+r$. **The wait is $aq$**, here $2q$. Main proves the closure tick of each digit for a valid stage and a producing stream. The wait then follows from the recurrence for the denominators, a derivation here. The script confirms both ticks on exact walks for all 30 heads with $2\le S\le5$ followed by the digit 2. [`digit_closure`](../formal/Arithmetic/CarryRateDigits.lean#L123) · [Main’s account of closure](../CARRY-CELLS.md#issuing-and-resuming-continued-fraction-digits) · [Exact walks](circuit-probes-6e5ee59/clock_comparison.py#L228)

Since $K_0/2^{S+1}$ is the question-mark reading of $[0;D]$, Dido can compute $q$ from $S$ and $K_0$ before she starts a stopwatch. The wait then tells her the digit she is told anyway.

The two heads with one empty reading end in $(\ldots,a)$ and $(\ldots,a-1,1)$ with $a\ge2$. They have the same $q$, and the denominators before it are $r$ and $q-r$. The waits therefore always agree. The closure ticks are $q+r$ and $2q-r$, and the ticks of the digit 2 are $3q+r$ and $4q-r$. Each pair of ticks differs by $q-2r$. Since $q$ and $r$ are coprime, that is zero only for $q=2$, $r=1$, the heads $(2)$ and $(1,1)$. So a tick on the handoff at closure separates exactly the pairs that a tick on the digit report separates. This is a derivation here. The script checks it on denominators for all 131,071 such pairs with $2\le S\le18$. Rows 2, 3 and 5 separate 131,070 of them, and rows 1, 4 and 6 separate none. [All lengths](circuit-probes-6e5ee59/clock_comparison.py#L251)

A stopwatch helps when Dido knows in advance the tick of the event that starts it. Started at scheduled tick 5 it reads 5 and 6. Started at the head’s own closure it reads $2q$ on both plays.

**The control.** Since $4/3\cdot3/2=2$, the two strides are $\theta$ and $1-\theta$. On two such walks the carries agree at tick 1 and are complementary from tick 2 on, the receiver’s cells are mirror images with the same denominators, and every rate letter arrives at the same tick on both, complemented. The script asserts the carries and the letters on the control and on the two mirror pairs at digit sum three. It finds that mirror heads share $q$ and $r$ for $2\le S\le18$. At digit sum three the mirror of $(3)$ is $(1,2)$, on the walk by $18/11$. It closes at tick 4 and receives its digit 2 at tick 10, as $(3)$ does, and its empty reading is $K_0=12$. The empty reading separates mirror heads. The root clock separates heads with one empty reading. For $S\ge3$ the reading $K_0$ and the closure tick together name the head, by the derivation above and by enumeration through $S=18$. At $S=2$ the two relations pick out the same pair, so every tick in the table agrees on its two plays. [Mirror walks and the four heads](circuit-probes-6e5ee59/clock_comparison.py#L284) · [Mirror readings](circuit-probes-6e5ee59/ClockControls.lean#L19)

**Main’s record.** In main’s account of the encounter a receiver keeps $(A,S,N)$ at tick three and then receives the next digit. With $N$ the tick of closure, that record is $(1/4,3,4)$ on $(3)$ and $(1/4,3,5)$ on $(2,1)$, and it separates them. Among heads with one empty reading, $(2)$ and $(1,1)$ at tick three are the only two it leaves together. The circuit interface begins after digit discovery and passes no tick. It is row 1 at every digit sum. [Record kept at tick three](../CHANGE-EVALUATION.md#which-pieces-compose) · [Start of the Boolean input](../CIRCUIT-INTERFACE.md#the-play-at-the-cut)

## The decision for the owner

**Which observation of time does the chase pay for?** The comparison isolates one bit, the orientation of the head, for a Dido who already holds $K_0$.

- **No clock, a stopwatch started at the head’s own closure, or a clock she reads only at a scheduled tick after the digit** (rows 1, 4 and 6). The orientation stays open at every digit sum $S\ge2$, and one bit must cross in Alice’s record. That is the cost in the scratch theorem `upgrade_iff`. [`upgrade_iff`](circuit-probes-6e5ee59/Probe.lean#L25)
- **A tick of the closure or of the digit report on a clock that runs from Eve’s start, by stamp or by schedule** (rows 2, 3 and 5). For every $S\ge3$ the reading $K_0$ and that tick settle the answer. The bit is owed only on $(2)$ and $(1,1)$.

**What the answer changes in the circuit branch.** Its counts give Dido Alice’s record and no observation of time, and they are exact for that receiver. Each other row gives Dido a function of the head that Alice did not send. With $K_0$ in hand the wait is redundant. Without $K_0$ it reports $q$. Of the 131,072 heads of digit sum 18, at most 204 share a wait, at most 124 share a closure tick, at most 60 share the tick of a following digit 2, and at most 2 share both ticks. The word $K_1$ determines the head, so a record that answers every index must name the head among those left together. That takes 8, 7, 6 or 1 bits where the branch counts 17. The counts are enumerations, the bit widths are a derivation here, and none of this is in Lean. So the answer decides whether the count of $S-1$ bits or a count that includes a clock describes the chase’s handoff. [Tick tables](circuit-probes-6e5ee59/ticks.py#L112) · [`fixed_handoff_iff`](../formal/Arithmetic/PrefixParity.lean#L205)

A tick that Alice must put in her record costs at least the bit it replaces. The saving exists only when the tick reaches Dido outside the record, because she reads the root clock herself or because the handoff happens on a schedule. [Existing question about a public tick](../OPEN-QUESTIONS.md#is-the-tick-public-to-the-next-receiver)

**Not done.** There is no Lean statement of the paired-head timing or of any count under a clock. `circuit-complexity-handoff` is unchanged. [Preserved probes](circuit-probes-6e5ee59/README.md)

## Reproduce

The comparison was run on `review/circuit-clock-comparison`, whose base is the circuit branch at `6e5ee59`. After the README Lean passes, run these from the repository root. The Python command walks the six plays exactly, prints each play and each packet Dido holds, compares its readings with the words Lean’s `answer` prints, and runs both sweeps. The Lean command checks the heads and readings in the kernel. [Build and kernel replay](../README.md#reproduce-the-lean-passes)

```sh
python3 -B audits/circuit-probes-6e5ee59/clock_comparison.py
(cd formal && lake env lean -DwarningAsError=true ../audits/circuit-probes-6e5ee59/ClockControls.lean)
```
