# Does one count of Eve’s multiplications run unbroken from her start through every handoff and gate, and who holds it?

Eve can multiply without halving, and a gate can stay silent. If Alice alone keeps the count, she must spend part of her record to pass it on. Dido might instead witness the count herself or start counting when the piece reaches her. [Comparison of the counting rules](UNBROKEN-COUNT.md#one-decision-under-three-questions)

## What can Alice forget about a computation and still answer for it later?

Forgetting is safe if the surviving record answers every legal later request. On the $11/9$ and $22/17$ walks, the heads $(3)$ and $(2,1)$ give Dido the same reading and wait six multiplications for digit 2. Asked for bit 2 of the new reading, she owes 0 and 1 respectively. Their closure ticks, 4 and 5 from Eve’s start, distinguish them. [Exact handoff comparison](audits/HANDOFF-CLOCK-COMPARISON.md#six-observations-of-time)

### After Alice refines, may Eve demand a second copy of the original piece?

On `01`, doubling the issued piece reads `100`. Doubling its corrected replacement reads `101`. Which piece Eve can name determines what Dido must keep. [The two measured sums](experiments/benford-extract/REFINEMENT.md#which-later-observations-are-certified)

On the $3/2$ walk, may Eve leave a demand for each of the next $L$ multiplications to pay that same piece, and who must honor the remaining calls after a handoff? The schedule game needs this for one return at a time and no longer, since calls on single returns that open densely serve as well as long runs. At $27/16$ a silent multiplication gives Dido no new mark. The next halving settles the two-move count. If the order can survive, what would witness that middle reading and bind Alice to the same installation through refinement? [The demand at tick 2](CONSECUTIVE-COPY-TESTS.md#carrying-the-demand-through-the-chase) · [Changing the installation](#may-alice-change-the-installation-that-earned-a-pass-before-eves-next-move) · [Single calls](#may-eve-call-one-move-at-a-time-and-what-gives-dido-the-reading-at-a-silent-arrival)

May a standing instruction act when Eve’s multiplication closes at the held marker, even if Dido receives no message? The logarithm and the upper bend give Dido the same piece, the halving marks at $9/8$ and $81/64$, and H. Both reach a peg placed one copy from $9/8$. Of these two, only the logarithm reaches a peg placed one copy from its own middle mark. A local trigger at $27/16$ could finish the first verdict and rearm before departure, then send one “all reached” bit at H. The existing return record leaves these two verdicts indistinguishable. Who can keep the instruction binding across a handoff? [Two receivers on the same return](PASSAGE-AT-A-SILENT-MOVE.md#what-reaches-dido-at-the-silent-mark)

## Does the history of a successful chase force the exponential curve?

On the $3/2$ walk one nonexponential installation hits both targets after every double halving when Dido starts counting copies of the first piece afresh at each gate. Passing the copy test from the root at arbitrarily late deadlines forces the piece’s rate to $\log_2(3/2)$. Requiring equality at every tick then forces $x(t)=2^t$ at every arrival, with $t$ the committed reading in turns. [Successful history](CHASE-WITNESSES.md#two-catches-after-two-halvings) · [What the unbroken count forces](CHASE-WITNESSES.md#keeping-count-from-the-root)

### May Alice change the installation that earned a pass before Eve’s next move?

One installation passes the first two ticks and fails at the third arrival, $27/16$. Inserting that vertex before Eve moves gives a third equal stride with the first two readings already committed. [Replayed cursor](CARRY-CLOCK.md#scoring-a-replayed-cursor) · [Exact register comparison](experiments/counting-extract/stride_reports.py#L63)

### May Eve call one move at a time, and what gives Dido the reading at a silent arrival?

Checks of single moves of one committed reading admit only the logarithm exactly when the checked moves start at positions dense in $[1,2)$. No two calls need be adjacent. A call uses the two readings at the ends of its move, that move’s halving bit and the first piece. Three questions follow. If a call can concern one move, the standing order for the next $L$ multiplications is no longer what the schedule game needs first, and only the piece and Alice’s binding to one installation have to survive a handoff. May the chase use single calls in its place? Tests that see readings at post-halving arrivals alone leave a rival on every walk, so something must act on Alice’s mark at silent arrivals, densely often. May Dido receive the reading there, or may a peg rearmed at the silent closure stand in for it, and who may call a move that starts or ends at a silent arrival? A single-move check uses no count of Eve’s multiplications. Does the test of a committed reading need the unbroken count at all, or is that count wanted for a different observer? The first two answers would fix what the schedule game needs from the chase. The third would say whether the primary question still governs the curve. [Criterion and what it changes](DENSE-CHECKS.md#what-this-changes-in-the-chase) · [The standing order](#after-alice-refines-may-eve-demand-a-second-copy-of-the-original-piece) · [The peg at a silent closure](PASSAGE-AT-A-SILENT-MOVE.md#what-reaches-dido-at-the-silent-mark) · [The count](#does-one-count-of-eves-multiplications-run-unbroken-from-her-start-through-every-handoff-and-gate-and-who-holds-it)

## What binds the clock to the chase?

In the peg trial Eve makes five multiplications and Alice performs five dependent squares. Alice can post her answer before Eve closes the peg or just after. The counts agree on both plays. Using the cost of Alice’s work to predict a catch requires a rule that excludes one of those orders. [Race at the peg](SPEND-AND-TIME.md#what-a-race-would-establish)

### Which event counts as catching Eve?

Two traversals have the same marks and carries at every tick. A crossing test accepts both. Requiring occupancy of Dido’s peg at a specified instant inside the move accepts only one. [Two traversals on the same clock](CHASE-WITNESSES.md#same-observations-different-timed-verdicts)
