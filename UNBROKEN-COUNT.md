# What does a count of Eve’s moves buy?

For each of the three owner questions this repository holds two results that point opposite ways. Alice’s record for a late index must hold $S-1$ bits, and a receiver who witnesses two stamps and one carry needs none of them. One installation off the exponential catches Eve at every gate, and every wrong figure is exposed at a finite tick. A stopwatch cannot tell two heads apart, and a clock that runs from Eve’s start can. In each pair the second result assumes **one count of Eve’s multiplications that runs unbroken from her start**. The first lets a count restart at a handoff or a gate. This note states that decision and computes what each weaker observation of time buys in each question. The numbers are a **recorded experiment** in exact integers and fractions, and the program asserts every one it prints. A line that is also a Lean theorem, an earlier audit or a derivation written here says so. [The decision as the owner’s question](OPEN-QUESTIONS.md) · [Recorded rows](experiments/unbroken-count/rows.py) · [The game and the grouping routine](experiments/unbroken-count/game.py)

## One decision under three questions

| | A count that restarts at each handoff or gate | One count from Eve’s start |
| --- | --- | --- |
| **What can Alice forget?** | To answer for the next $L$ carries of a walk whose figure is public, her record names one of $L+1$ stretches. For a completed head of digit sum $S$ and a late index it holds $S-1$ bits. | The tick names the stretch and the record is empty. Beside the old word, one stamp names every head with $S\ge3$. |
| **Is the curve forced?** | Every constant figure in a fixed interval around Eve’s stride passes for ever. One installation off the exponential makes two exact catches after every double halving. | The interval shrinks onto the stride, and the figure $p/q$ on the walk by $a/b$ fails at every tick after $q(a^q+1)$. If every tick must answer, every arrival is logarithmic. |
| **What binds the clock?** | Between a halving and the third halving after it Eve makes five or six multiplications. A stopwatch from closure reads six on two heads that owe different answers. | The count supplies the ticks that the timed form of Dido’s equality needs. Where Eve stands inside one move is still unobserved. |

The three questions pull against one another through this count. Forgetting is cheapest when a count may restart. The curve is forced only when one never does. The clock question asks who pays to keep it. A receiver who witnesses every multiplication holds the count for nothing. A receiver who witnesses only the halvings knows the number of multiplications to within one and no better. If Alice alone holds it, naming the tick among ticks 0 to $n$ takes $\lceil\log_2(n+1)\rceil$ bits of her record, and a machine with finitely many states that advances once per tick cannot keep it. Lean proves that such a machine reaches one state after two different tick counts, and that the carries owed after them differ. [`finite_machine_merges`](formal/Arithmetic/CarryClock.lean#L573) · [Computed rows for each observation](experiments/unbroken-count/rows.py)

## How a row is computed

Eve multiplies a coordinate on $[1,2)$ by a fixed rational figure and halves it on leaving. A **history** is that walk seen in one of four ways: at a tick, between two halvings, at the handoff of a completed head, or as a carry tape whose figure is unknown. A **receiver** is described by what reaches her without Alice’s record. A **request** is the table of answers she can still be asked for. The routine groups the histories that give the receiver the same holdings and counts the different answer tables inside each group. Alice knows the history, so she knows the group. Her record has to tell the tables of one group apart, and naming the table does that. The largest count is therefore the exact number of messages a record of fixed width needs, and its logarithm, rounded up, is the width in bits. Two histories of one group with different tables are the witness the owner asks for: one record so far, and a request on which the answers differ. [`owed`](experiments/unbroken-count/game.py#L49) · [What the owner asks of a witness](OPEN-QUESTIONS.md#what-can-alice-forget-about-a-computation-and-still-answer-for-it-later)

## What Alice may forget

### At a tick of a walk whose figure is public

The histories are ticks 0 to 3,000 of the walk by $3/2$. The request is the carries of the next $L$ ticks, a carry being 1 for a halving and 0 otherwise. Each entry counts the answer tables that the receiver cannot tell apart.

| The receiver holds | $L=5$ | $L=12$ | $L=41$ | $L=89$ |
| --- | ---: | ---: | ---: | ---: |
| nothing | 6 | 13 | 42 | 90 |
| a stopwatch started at Eve’s last halving | 4 | 8 | 25 | 53 |
| the count of halvings from the root | 2 | 2 | 2 | 2 |
| that count and the stopwatch | 1 | 1 | 1 | 1 |
| the count of multiplications from the root | 1 | 1 | 1 | 1 |

With nothing held the program finds exactly $L+1$ stretches of $L$ carries at each of the four lengths, so Alice’s record needs $\lceil\log_2(L+1)\rceil$ bits, here 3, 4, 6 and 7. That count at every length is the classical theorem on Sturmian words, which this note does not use beyond the four lengths. Ticks 0 and 1 are a witness: the next carry is 0 after one and 1 after the other. A stopwatch from the last halving saves one bit at each of these lengths. The count of halvings leaves two ticks together. The stride exceeds one half, so at most two consecutive ticks share a count, and the stopwatch then separates them. That last step is a derivation here, and the fourth row is its check. [`at_a_tick`](experiments/unbroken-count/rows.py#L42) · [The carry stream under its classical name](CLASSICAL-NAMES.md#the-carry-stream-is-a-sturmian-word)

### The stretch is cheap to name and the mark is not

A receiver could hold Eve’s mark in place of a count. The mark is her reading on the circle, $n\log_2m$ modulo one. On a walk by a rational figure no mark recurs, so the exact mark determines the tick. Lean has the case of the root. Cut to $p$ binary digits the mark no longer determines it. The stretches of $L$ carries correspond, in mirror image, to the arcs between the marks of ticks 0 to $L$. A mark cut to $p$ digits confirms a stretch only when its cell of width $2^{-p}$ lies inside that arc. The last column gives the least number of digits at which a cell is no wider than the narrowest arc. With fewer digits no cell confirms the stretch that arc carries. The correspondence is a derivation here. [`never_returns`](formal/Arithmetic/CarryClock.lean#L514) · [`rational_factor`](formal/Arithmetic/CarryClock.lean#L263) · [`walk_mark_digits`](experiments/unbroken-count/game.py#L283)

| Walk | $L$ | Stretches | Bits that name one | Digits of the mark at the narrowest arc |
| --- | ---: | ---: | ---: | ---: |
| by $3/2$ | 5 | 6 | 3 | 4 |
| | 12 | 13 | 4 | 6 |
| | 41 | 42 | 6 | 6 |
| | 53 | 54 | 6 | 9 |
| | 89 | 90 | 7 | 9 |
| BIDDER’s stride | 49,004 | 49,005 | 16 | 16 |
| | 49,005 | 49,006 | 16 | 144 |

BIDDER’s stride is the first 100 digits of its concatenation of $2,6,10,14,\ldots$ over $10^{100}$, the rational that the owner’s comparison already uses. Its stretch counts at the two large lengths are the rule $L+1$. The program checks that rule on this stride at $L=5,12,41,89$ over 60,000 ticks and does not enumerate the larger lengths. At tick 49,005 Eve’s mark stands $4.55\times10^{-44}$ of a turn short of her start. That one near return makes an arc so narrow that no cell of fewer than 144 digits confirms the stretch it carries, while 16 bits name it. A marker advanced by the convergent $12791/49005$ of the stride halves at that tick and Eve does not, and through tick 49,004 their halvings agree. The one carry of tick 49,005 settles what the mark settles only at 144 digits. In each of the seven sets of marks the gaps take two or three sizes, and the largest of three is the other two together, as the three-gap theorem says of every such set. So when the figure is public and the horizon $L$ is fixed before the handoff, Alice may forget the mark and keep the name of the stretch. [`stretches_and_digits`](experiments/unbroken-count/rows.py#L271) · [Two verdicts on a BIDDER convergent](CARRY-CELLS.md#when-a-wrong-rate-is-first-exposed) · [The three-gap theorem](CLASSICAL-NAMES.md#the-marks-leave-arcs-of-two-or-three-lengths)

### With the figure unknown

The histories are the carry tapes of at most 16 ticks that some constant stride in $[0,1)$ produces. Of the 8,191 tapes through tick 12, 224 are such. At each tick $n$ from 1 to 16 their number is $\sum_{k\le n}\varphi(k)$, with $\varphi$ Euler’s totient. The request is to keep reading: every extension by 17 carries, with the strides it leaves. A receiver who holds the cell of strides and not the tick cannot tell as many as 8 continuations apart, for the cell from $1/9$ to $1/8$ at ticks 9 to 16. With the tick she tells them all apart. Each of the 94 proper cells whose ends have denominators $b$ and $d$ with $b+d\le17$ is held at exactly the ticks from $\max(b,d)$ to $b+d-1$, with a different continuation at each. The cell alone therefore leaves $\min(b,d)$ continuations. The cell from $7/12$ to $3/5$ is held at ticks 12 to 16, which is the hand-over of the optimal-recovery account. Lean proves there that the report omits the tick. [`with_the_figure_unknown`](experiments/unbroken-count/rows.py#L170) · [`report_omits_tick`](formal/Arithmetic/CellMidpoint.lean#L976) · [Is the tick public?](OPEN-QUESTIONS.md)

### At the handoff of a completed head

The histories are all $2^{S-1}$ completed heads of digit sum $S$, each followed by the digit 2. The digit sum, the rules of the walk and the report of that digit are public. The request is any bit of the word after the digit 2. The old word $K_0$ is the reading of the empty continuation. A **root stamp** is a tick counted from Eve’s start. The **stopwatch** runs from the head’s closure to the report.

| The receiver holds | $S=2$ | $S=3$ | $S=8$ | $S=18$ |
| --- | ---: | ---: | ---: | ---: |
| nothing | 2 | 4 | 128 | 131,072 |
| the old word $K_0$ | 2 | 2 | 2 | 2 |
| $K_0$ and the stopwatch | 2 | 2 | 2 | 2 |
| $K_0$ and a root stamp on the closure | 2 | 1 | 1 | 1 |
| $K_0$ and a root stamp on the report | 2 | 1 | 1 | 1 |
| $K_0$ and the carry on the issuing multiplication | 1 | 1 | 1 | 1 |
| only the stopwatch | 2 | 4 | 16 | 204 |
| only the root stamp on the closure | 2 | 2 | 12 | 124 |
| only the root stamp on the report | 2 | 2 | 8 | 60 |
| only the two root stamps | 2 | 2 | 2 | 2 |
| only that carry | 1 | 2 | 64 | 65,536 |
| the two root stamps and that carry | 1 | 1 | 1 | 1 |

The first row is Lean’s width of $S-1$ bits for a late index. That theorem assumes that every framed mask is possible and that Alice’s record is the receiver’s only information about the head. Every later row changes the second assumption. The rows with $K_0$, and the group sizes 204, 124, 60 and 2 without it, repeat the handoff audit through the general routine. The audit derives why the stopwatch reads the same on the two heads that share $K_0$ and why a stamp separates them unless they are $(2)$ and $(1,1)$. [`fixed_handoff_iff`](formal/Arithmetic/Continuation/FirstGap.lean#L218) · [Why the wait says nothing](audits/HANDOFF-CLOCK-COMPARISON.md#why-the-wait-says-nothing) · [`at_a_handoff`](experiments/unbroken-count/rows.py#L68)

**Two stamps and one carry name the head with no word from Alice.** The two root stamps leave exactly two heads together at each of the four digit sums. The stamps are $q+r$ and $3q+r$, where $q$ and $r$ are the last two denominators of the head. They give $q$ and $r$, and those give the digits of the head in reverse order up to the two ways of ending a list. For $S$ from 2 to 12 the program finds the two heads to be $(a,\ldots)$ and $(1,a-1,\ldots)$. Those are the digits of a stride $\theta$ and of $1-\theta$, since $1-1/(a+t)=1/(1+1/(a-1+t))$. They belong to the walks by $m$ and by $2/m$, which exchange halvings with the other multiplications from tick 2 on. At $S=3$ the heads $(3)$ and $(1,2)$ both close at tick 4 and are both reported at tick 10. A count from the root therefore knows everything about the head except which of Eve’s acts are the halvings. The carry on any one multiplication from the second to the report settles that. The carry alone leaves $2^{S-2}$ heads together. The identification with $\theta$ and $1-\theta$ and the remark on any one carry are derivations here, and the audit records the same mirror on its controls. [The carry on the digit report](audits/HANDOFF-CLOCK-COMPARISON.md#the-carry-on-the-digit-report)

A handoff tick fixed before play would have to follow every closure and precede every report. At $S=6$ that needs $21\le h<19$. On 41 closures of 8 exact walks each digit closes at the sum of two denominators, and the carry there is the parity of the closure. [`digit_closure`](formal/Arithmetic/CarryRateDigits.lean#L123) · [When can the handoff be scheduled?](audits/HANDOFF-CLOCK-COMPARISON.md#when-can-the-handoff-be-scheduled)

## Is the curve forced?

### A count that restarts leaves an interval of figures for ever

Alice enters one constant figure $\rho$ against the walk by $3/2$, whose stride is $\theta=\log_2(3/2)$. A receiver starts a fresh count at a tick $i$ of her choosing, holds no mark of Eve’s at that tick, and compares after $d\le W$ ticks. Write $C_n$ for the number of Eve’s halvings through tick $n$. Some starting reading in $[0,1]$ puts a marker advanced by $\rho$ per tick within Eve’s turn at the comparison exactly when $\lvert d\rho-(C_{i+d}-C_i)\rvert\le1$. The program applies that test to every stretch of at most $W$ ticks on the 3,000 recorded. These figures pass all of them.

| Longest run $W$ of the count | Figures that pass every window |
| ---: | --- |
| 2 | $1/2$ to $1$ |
| 5 | $1/2$ to $3/5$ |
| 12 | $7/12$ to $3/5$ |
| 41 | $7/12$ to $24/41$ |
| 53 | $31/53$ to $24/41$ |

Each interval is the bracket that one count from the root reaches at tick $W$, and it never shrinks further. Over $d$ ticks Eve halves $\lfloor d\theta\rfloor$ or $\lceil d\theta\rceil$ times wherever the window starts, so a restarted count never tests a product longer than $W$. For irrational stride, both counts occur for every positive $d$. Lean identifies the closed Farey cell for all such independently restarted endpoint comparisons. The table gives the rational endpoints on this walk. [Restarted-window theorem](formal/Arithmetic/FreshWindows.lean#L30) With a longest run of 12 the figures $7/12$, $10/17$ and $3/5$ pass for ever. [`restarted`](experiments/unbroken-count/game.py#L211) · [`surviving_figures`](experiments/unbroken-count/rows.py#L210)

### One count from the root shrinks the interval onto the stride

| Count from the root through tick | Figures still passing | Width |
| ---: | --- | ---: |
| 12 | $7/12$ to $3/5$ | $1/60$ |
| 53 | $31/53$ to $24/41$ | $1/2173$ |
| 306 | $31/53$ to $179/306$ | $1/16218$ |
| 3,000 | $389/665$ to $1735/2966$ | $1/1972390$ |

The figures $7/12$, $24/41$, $31/53$ and $179/306$ are exposed at ticks 53, 94, 359 and 971. Lean proves that every wrong figure is exposed at some tick and gives that tick for a convergent of the stride. It now also bounds the tick for any rational figure on a walk by a rational factor: $p/q$ on the walk by $a/b$ fails at every tick after $q(a^q+1)$. For $1/2$, $3/5$ and $7/12$ on the walk by $3/2$ the bound is 20, 1,220 and 6,377,304, against exposures at ticks 7, 17 and 53. [`wrong_figure_exposed`](formal/Arithmetic/CarryClock.lean#L249) · [`convergent_exposure`](formal/Arithmetic/CarryRateDigits.lean#L151) · [`figure_deadline`](formal/Arithmetic/ExposureDeadline.lean#L132)

### One installation under three counts

The installation of the chase witnesses has first piece $4825/8192$, which is not Eve’s stride $\log_2(3/2)$. The program replays it under three counts of that piece.

- One copy and two copies, counted from the mark held at each of the 50 gates through tick 300, never miss.
- One copy per tick counted from the root and compared at the same 100 deadlines misses every time, at tick 8 before any other.
- One copy at every tick gives an unequal stride by tick 5.

The earlier account proves that comparisons over arbitrarily long spans force the rate, wherever each span starts. The silent-move account lets a count run from a witnessed halving through unreported ticks and finds the old piece defeated at the twentieth later double halving. [Two catches after two halvings](CHASE-WITNESSES.md#two-catches-after-two-halvings) · [Keeping count from the root](CHASE-WITNESSES.md#keeping-count-from-the-root) · [A standing demand that can actually fail](SILENT-MOVES.md#a-standing-demand-that-can-actually-fail)

## What can the clock read?

### Between two halvings

A receiver joins at a halving and names the $K$-th halving after it as her deadline. Over every such interval in 3,000 ticks of the walk by $3/2$, Eve makes five or six multiplications for $K=3$ and 34 or 35 for $K=20$. A receiver who holds only $K$ cannot tell the two apart. If each halving is tagged with whether the multiplication before it also halved, the number is $2K$ less the number of tagged halvings. The root index of the opening halving settles it as well. The interval bound and the tags are the earlier accounts’ results, repeated here over every interval. [A deadline set by Eve](SPEND-AND-TIME.md#a-deadline-set-by-eve) · [Counting between two encounters](SILENT-MOVES.md#counting-between-two-encounters) · [`between_halvings`](experiments/unbroken-count/rows.py#L147)

### At a digit report

The table of completed heads is also a table of clocks. The stopwatch from closure to the report reads six on $(3)$ and on $(2,1)$, which owe different bits. The root stamps read 4 and 5 at closure and 10 and 11 at the report. No tick fixed before play serves every head of digit sum six. The carry on the issuing multiplication is an event and not a time, and it is the one observation that completes two stamps. [Six observations of time](audits/HANDOFF-CLOCK-COMPARISON.md#six-observations-of-time)

### What a count does not read

A count of Eve’s completed multiplications says nothing about a position inside one of them. Two traversals give Dido the same exact advance, endpoints and carry at every tick and cross her retained root at different fractions of one slot. Nor does it order Alice’s acts against Eve’s: five dependent squares by Alice can finish on either side of a closure that the count places five moves away. [Same observations, different timed verdicts](CHASE-WITNESSES.md#same-observations-different-timed-verdicts) · [What a race would establish](SPEND-AND-TIME.md#what-a-race-would-establish)

## Reproduce

Run from the repository root with Python 3.9 or later, without `-O`. The run takes about four seconds, prints 148 lines and stops at the first failed assertion. The last ten lines, headed `Rungs`, belong to the note on the arithmetic question.

```sh
python3 -B experiments/unbroken-count/rows.py
```

The program takes the exact walk from the carry-clock trace, the digit issuer from the carry receiver and the installation from the chase witnesses. It imports nothing from the handoff audit, whose group sizes it reproduces. [Walk](experiments/counting-extract/carry_clock.py) · [Digit issuer](experiments/gauss-minkowski/carry_bracket.py#L108) · [Installation](experiments/retained-reading/chase_witnesses.py#L86) · [Rungs under the arithmetic question](RELATION-RUNGS.md#reproduce)
