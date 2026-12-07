# A root clock and a handoff stopwatch on a completed head

Eve multiplies by $11/9$ on one play and by $22/17$ on another, halving whenever the product reaches two. Alice receives one carry per tick and the elapsed tick. On the walk by $11/9$ the head $(3)$ closes at tick 4. On the walk by $22/17$ the head $(2,1)$ closes at tick 5. Both heads have digit sum $S=3$ and the same scaled reading of the empty continuation, $K_0=2^{S+1}H_D(0)=4$. Each walk issues the digit 2 next. The readings $K_1=2^{S+1}H_D(1/2)$ are then 3 and 5, so at bit 2 Dido owes 0 on the walk by $11/9$ and 1 on the walk by $22/17$. The walks are exact, main’s rule issues the digits, and Lean checks the heads and their readings. [The plays](circuit-probes-6e5ee59/clock_comparison.py#L132) · [Heads and readings at digit sum three](circuit-probes-6e5ee59/ClockControls.lean#L12) · [Main’s digit issuer](../experiments/gauss-minkowski/carry_bracket.py#L108)

**Result.** A tick read on a clock that runs from Eve’s start separates the two plays. The heads close at ticks 4 and 5 and their digits 2 at ticks 10 and 11. The wait from the head’s closure to the digit is 6 ticks on both, so a stopwatch started by the handoff at closure does not separate them. At $S=2$ the heads $(2)$ and $(1,1)$ close at tick 3 and receive their digit 2 at tick 7, and no observation of time below separates them.

| Eve multiplies by | Carries to the head’s closure | Carries from there to the digit 2 | Head | Head closes | Digit 2 closes | Wait | $K_0$ | $K_1$ | Bit 2 owed |
| --- | --- | --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| $11/9$ | `0001` | `001000` | $(3)$ | tick 4 | tick 10 | 6 | 4 | 3 | 0 |
| $22/17$ | `00100` | `100101` | $(2,1)$ | tick 5 | tick 11 | 6 | 4 | 5 | 1 |
| $4/3$ | `001` | `0100` | $(2)$ | tick 3 | tick 7 | 4 | 4 | 3 | 0 |
| $3/2$ | `010` | `1011` | $(1,1)$ | tick 3 | tick 7 | 4 | 4 | 5 | 1 |

The last two rows are the control, main’s encounter at tick three on the walks by $4/3$ and $3/2$. [Common-suffix encounter](../CHANGE-EVALUATION.md#which-pieces-compose) · [Its Boolean form](../CIRCUIT-INTERFACE.md#the-play-at-the-cut) · [Readings at digit sum two](../formal/Arithmetic/CircuitInterface.lean#L53)

## Who holds what

- **Alice** receives one carry per tick and the elapsed tick, as main’s carry-only receiver does. At the head’s closure she knows the head, the tick and $K_0$. [Receiver interface](../CARRY-CELLS.md#what-arrives)
- **The handoff** gives Dido $K_0$ and nothing else from Alice. The digit sum $S$ and the rules of the walk are public. A tick or a wait reaches Dido only where a row of the next table says so.
- **Dido** holds $S$ and $K_0$. She is later told that the next digit is 2. The six timing trials give her no carries, rate letters or count of digits in the head. The bit owed is 1 exactly when the head has an even number of digits. One further trial gives her the carry on the multiplication that issued the digit 2. [Bit formula](../formal/Arithmetic/Continuation/FirstGap.lean#L124) · [The carry on the digit report](#the-carry-on-the-digit-report)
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

### When can the handoff be scheduled?

Row 5 chooses $h$ for a specified pair before either play. It requires both heads to have closed by $h$ and both following digits to arrive strictly later. Choosing $h$ from the digit sum $S$ alone can fail. At $S=6$, the walk by $29/26$ closes $(6)$ at tick 7 and issues its digit 2 at tick 19. The walk by $112/73$ closes $(1,1,1,1,1,1)$ at tick 21 and issues its digit 2 at tick 47. These heads have different empty readings, $K_0=4$ and $84$. A tick common to every head of this sum would have to satisfy $21\le h<19$. A protocol that selects a candidate pair using $K_0$ needs that information when it sets the schedule. In the original handoff Dido first receives $K_0$ in the packet itself. Rows 2 and 3 can instead stamp an event whenever it occurs. [Two exact walks at digit sum six](circuit-probes-6e5ee59/clock_comparison.py#L291)

## Why the wait says nothing

Let $q$ be the denominator of $[0;D]$ and $r$ the denominator of the convergent before it. A head of one digit has $r=1$, from $0/1$. The rate letter that closes the head arrives at tick $q+r$. A next digit $a$ makes the two denominators $aq+r$ and $q$, and closes at tick $(a+1)q+r$. **The wait is $aq$**, here $2q$. Main proves the closure tick of each digit for a valid stage and a producing stream. The wait then follows from the recurrence for the denominators, a derivation here. The script confirms both ticks on exact walks for all 254 heads with $2\le S\le8$ followed by the digit 2. [`digit_closure`](../formal/Arithmetic/CarryRateDigits.lean#L123) · [Main’s account of closure](../CARRY-CELLS.md#issuing-and-resuming-continued-fraction-digits) · [Exact walks](circuit-probes-6e5ee59/clock_comparison.py#L228)

Since $K_0/2^{S+1}$ is the question-mark reading of $[0;D]$, Dido can compute $q$ from $S$ and $K_0$ before she starts a stopwatch. The wait then tells her the digit she is told anyway.

The two heads with one empty reading end in $(\ldots,a)$ and $(\ldots,a-1,1)$ with $a\ge2$. They have the same $q$, and the denominators before it are $r$ and $q-r$. The waits therefore always agree. The closure ticks are $q+r$ and $2q-r$, and the ticks of the digit 2 are $3q+r$ and $4q-r$. Each pair of ticks differs by $q-2r$ up to sign. Since $q$ and $r$ are coprime, that is zero only for $q=2$, $r=1$, the heads $(2)$ and $(1,1)$. So a tick on the handoff at closure separates exactly the pairs that a tick on the digit report separates. This is a derivation here. The script checks it on denominators for all 131,071 such pairs with $2\le S\le18$. With the scheduled ticks selected separately for each pair, rows 2, 3 and 5 separate 131,070 pairs, and rows 1, 4 and 6 separate none. [Sweep over pairs](circuit-probes-6e5ee59/clock_comparison.py#L258)

A stopwatch helps when Dido knows in advance the tick of the event that starts it. Started at scheduled tick 5 it reads 5 and 6. Started at the head’s own closure it reads $2q$ on both plays.

**The control.** Since $4/3\cdot3/2=2$, the two strides are $\theta$ and $1-\theta$. On two such walks the carries agree at tick 1 and are complementary from tick 2 on, the receiver’s cells are mirror images with the same denominators, and every rate letter arrives at the same tick on both, complemented. The script asserts the carries and the letters on the control and on the two mirror pairs at digit sum three. It finds that mirror heads share $q$ and $r$ for $2\le S\le18$. At digit sum three the mirror of $(3)$ is $(1,2)$, on the walk by $18/11$. It closes at tick 4 and receives its digit 2 at tick 10, as $(3)$ does, and its empty reading is $K_0=12$. For $S\ge3$ the reading $K_0$ and the closure tick together name the head, by the derivation above and by enumeration through $S=18$. At $S=2$ the two relations pick out the same pair, so every tick in the table agrees on its two plays. [Mirror walks and the four heads](circuit-probes-6e5ee59/clock_comparison.py#L302) · [Mirror readings](circuit-probes-6e5ee59/ClockControls.lean#L19)

**Main’s record.** In main’s account of the encounter a receiver keeps $(A,S,N)$ at tick three and then receives the next digit. With $N$ the tick of closure, that record is $(1/4,3,4)$ on $(3)$ and $(1/4,3,5)$ on $(2,1)$, and it separates them. Among heads with one empty reading, $(2)$ and $(1,1)$ at tick three are the only two it leaves together. The circuit handoff begins after digit discovery and gives Dido no tick. Row 1 uses that timing rule with the particular record $K_0$. [Record kept at tick three](../CHANGE-EVALUATION.md#which-pieces-compose) · [Start of the Boolean input](../CIRCUIT-INTERFACE.md#the-play-at-the-cut)

## The carry on the digit report

Suppose the issuer adds one flag to the existing digit-2 report. A 1 means Eve halved on the multiplication that issued this digit. A 0 says the product stayed below two. Both values arrive on a witnessed digit report. The issuer still receives the carry stream and counts Eve’s moves. Dido needs only the flag to answer bit 2. In the opening table the last carry is 0 for $(3)$ and 1 for $(2,1)$. It is also 0 for $(2)$ and 1 for $(1,1)$, the pair that shares every time observation in the table. [Carry and digit on the same act](../experiments/gauss-minkowski/carry_bracket.py#L108)

Let the old head have $k$ digits. Its mask contains $k-1$ cuts, and bit 2 of the digit-2 word is the parity of those cuts. The issuer starts in direction 0 and closes each digit on the first letter in the other direction. At a refinement that letter is the current carry. The following digit 2 is the $(k+1)$-st closure, so its carry is $(k+1)\bmod 2$, exactly the requested parity. With the empty word $K_0$ already in hand, Dido can recover the entire next word. Lean gives $K_0\equiv4\pmod8$ and $K_1=K_0\pm1$. Carry 0 selects $K_0-1$ and carry 1 selects $K_0+1$. This identification of the physical flag is a derivation from the issuer and the circuit bit formula. The experiment checks both the bit and the decoded word against Lean’s evaluator on one exact walk for every head of digit sum 2 through 8. [Parity of all cuts](../formal/Arithmetic/Continuation/FirstGap.lean#L124) · [Residue and adjacent words](../formal/Arithmetic/Continuation/FirstGap.lean#L19) · [254 exact checks](circuit-probes-6e5ee59/clock_comparison.py#L228)

If Alice supplies the flag, it costs a communicated bit. If Dido can independently witness whether Eve halved at the issuing act, she gets the orientation at that event. The chase still has to grant the joint observation. This is the same access question as crediting one or two multiplications from a tagged halving. Neither count determines whether Alice completed a correction before Eve closed a peg. [Tagged halving reports](../SILENT-MOVES.md#counting-between-two-encounters) · [Race at a shared peg](../SPEND-AND-TIME.md#what-a-race-would-establish)

## The decision for the owner

**Which observation of time does the chase pay for?** The comparison isolates one bit, the orientation of the head, for a Dido who already holds $K_0$.

- **No clock, a stopwatch started at the head’s own closure, or a clock she reads only at a scheduled tick after the digit** (rows 1, 4 and 6). The orientation stays open at every digit sum $S\ge2$, and one bit must cross in Alice’s record. That is the cost in the scratch theorem `upgrade_iff`. [`upgrade_iff`](circuit-probes-6e5ee59/Probe.lean#L25)
- **A root-clock stamp on the closure or on the digit report** (rows 2 and 3). For $S\ge3$ the reading $K_0$ and the stamp settle the answer. The pair $(2)$ and $(1,1)$ still needs the orientation. Row 5 reproduces the digit stamp when Dido knows the scheduled start of her stopwatch and that start lies in the window for the specified pair. [Scope of a scheduled handoff](#when-can-the-handoff-be-scheduled)
- **The carry on the digit report.** With this extra observation, even the pair at $S=2$ can be answered. Who supplies that bit determines whether it belongs in Alice’s communication budget. [Handoff question](../OPEN-QUESTIONS.md#what-can-alice-forget-about-a-computation-and-still-answer-for-it-later)

**The record for a late index.** When every framed mask is admissible and Dido receives all information about the head through Alice’s record, Lean gives the exact width $S-1$. A head-dependent observation supplied outside that record changes which heads Dido still has to distinguish. For instance, the wait for digit 2 reveals $q$. Dido can already recover $q$ if she has $K_0$. [`fixed_handoff_iff`](../formal/Arithmetic/Continuation/FirstGap.lean#L218) · [Old word and one further bit](circuit-probes-6e5ee59/Probe.lean#L25)

To price the record when Dido starts **without** $K_0$, group the 131,072 heads of digit sum 18 by the timing observation she receives separately. The largest group has 204 heads for the wait, 124 for the closure tick, 60 for the tick of the following digit 2, and 2 for both ticks. Since the full word $K_1$ determines the head and the index is late, Alice must distinguish every member of each group. She can compute the group from the head for this fixed continuation and send its member’s index. Rounding the logarithms of the four group sizes up gives 8, 7, 6 and 1 record bits, respectively. The group sizes come from enumeration and the bit widths from this counting argument. A tick that Alice must transmit belongs in her record. [Tick tables](circuit-probes-6e5ee59/ticks.py#L112) · [Who holds a public tick](../OPEN-QUESTIONS.md)

The paired-head timing is a paper derivation with finite checks. The framed-mask record theorem is in the maintained library. The Lean checks of the sample readings and the one-bit upgrade are standalone audit files. [Preserved probes and verification scope](circuit-probes-6e5ee59/README.md)

## Reproduce

The original comparison was run on `review/circuit-clock-comparison` against the circuit branch at `6e5ee59`. After the README Lean passes, run these from the repository root. The Python command prints the example plays and timing observations, checks the carry on each digit report through $S=8$, exercises the incompatible handoff windows at $S=6$, and enumerates the pairs through $S=18$. The two standalone Lean files check the sample readings and the record-width controls, respectively. [Build and kernel replay](../README.md#reproduce-the-lean-passes)

```sh
python3 -B audits/circuit-probes-6e5ee59/clock_comparison.py
(cd formal && lake env lean -DwarningAsError=true ../audits/circuit-probes-6e5ee59/ClockControls.lean)
(cd formal && lake env lean -DwarningAsError=true ../audits/circuit-probes-6e5ee59/Probe.lean)
```
