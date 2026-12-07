# Does one count of Eve’s multiplications run unbroken from her start through every handoff and gate, and who holds it?

Eve can multiply without halving, and a gate can stay silent. If Alice alone keeps the count, she must spend part of her record to pass it on. Dido might instead witness the count herself or start counting when the piece reaches her. [Comparison of the counting rules](UNBROKEN-COUNT.md#one-decision-under-three-questions)

## What can Alice forget about a computation and still answer for it later?

Forgetting is safe if the surviving record answers every legal later request. On the $11/9$ and $22/17$ walks, the heads $(3)$ and $(2,1)$ give Dido the same reading and wait six multiplications for digit 2. Asked for bit 2 of the new reading, she owes 0 and 1 respectively. Their closure ticks, 4 and 5 from Eve’s start, distinguish them. [Exact handoff comparison](audits/HANDOFF-CLOCK-COMPARISON.md#six-observations-of-time)

### After Alice refines, may Eve demand a second copy of the original piece?

On `01`, doubling the issued piece reads `100`. Doubling its corrected replacement reads `101`. Which piece Eve can name determines what Dido must keep. [The two measured sums](experiments/benford-extract/REFINEMENT.md#which-later-observations-are-certified)

On the $3/2$ walk, may Eve leave a demand for each of the next $L$ multiplications to pay that same piece, and who must honor the remaining calls after a handoff? The append-block game makes each written call binding. In the chase a call covering a single return would suffice if every called return settles and their openings are dense. At $27/16$ a silent multiplication gives Dido no new mark. The next halving settles the two-move count. If the order can survive, what would witness that middle reading and bind Alice to the same installation through refinement? [The demand at tick 2](CONSECUTIVE-COPY-TESTS.md#carrying-the-demand-through-the-chase) · [Changing the installation](#may-alice-change-the-installation-that-earned-a-pass-before-eves-next-move) · [Single calls](#may-eve-call-one-move-at-a-time-and-what-gives-dido-the-reading-at-a-silent-arrival)

During a called return, may completion of each multiplication privately trigger the peg controller once Alice commits her arrival, with the marker held until the controller acknowledges closure and any rearming? The logarithm and the upper bend give Dido the same piece, the halving marks at $9/8$ and $81/64$, and H. Both reach the first peg. The upper bend crosses it before the silent arrival and goes on to a different mark. A strike is too early to rearm there. At the private closure the controller could credit endpoint contact, copy from the held mark and publish one “all reached” bit at H. The existing return record leaves the two verdicts indistinguishable. Who keeps an active call binding across a handoff until that acknowledgement? [Handshake and three readings](PASSAGE-AT-A-SILENT-MOVE.md#the-private-arrival-acknowledgement)

## Does the history of a successful chase force the exponential curve?

On the $3/2$ walk one nonexponential installation hits both targets after every double halving when Dido starts counting copies of the first piece afresh at each gate. Passing the copy test from the root at arbitrarily late deadlines forces the piece’s rate to $\log_2(3/2)$. Requiring equality at every tick then forces $x(t)=2^t$ at every arrival, with $t$ the committed reading in turns. [Successful history](CHASE-WITNESSES.md#two-catches-after-two-halvings) · [What the unbroken count forces](CHASE-WITNESSES.md#keeping-count-from-the-root)

**Independent review for a rotations reader.** What is standard, and what remains after citing it? Please distinguish uniform recurrence of the rotation, the passage from checked differences to the assigned values of a monotone reading, and the strictly increasing rival that preserves the original piece off a missed interval of starts. The answer would determine which steps of the recognition criterion need a local proof. [Claim map](AUDIT-HANDOFF.md#recognition-claim-map) · [Primary question about the successful chase](#does-the-history-of-a-successful-chase-force-the-exponential-curve)

### May Alice change the installation that earned a pass before Eve’s next move?

One installation passes the first two ticks and fails at the third arrival, $27/16$. Inserting that vertex before Eve moves gives a third equal stride with the first two readings already committed. [Replayed cursor](CARRY-CLOCK.md#scoring-a-replayed-cursor) · [Exact register comparison](experiments/counting-extract/stride_reports.py#L63)

### May Eve call one move at a time, and what gives Dido the reading at a silent arrival?

Checks of single moves of one committed reading admit only the logarithm exactly when their starts are dense in $[1,2)$. A direct call uses the two readings at the ends of its move, that move’s halving bit and the first piece. May Eve call such a move, and may Dido receive its silent mark? Tests confined to post-halving endpoints leave a rival. [Criterion and what it changes](DENSE-CHECKS.md#what-this-changes-in-the-chase)

There is now a way to schedule the calls entirely at public encounters. If Eve may call the return about to open, a toggle on each heard halving makes the called openings dense. Between returns her successor need only keep the toggle to continue this schedule. Dido still needs the original piece, and Alice must remain bound to the same reading. Within a called return the opening record, peg and latches must last until the closing report. May Eve bind that one return and may its controller act privately at a silent arrival? On this route an unbroken count of multiplications is unnecessary for identifying the curve. What other observer in the chase needs it? [Toggle and deadline](ALTERNATE-RETURNS.md#a-deadline-in-heard-halvings) · [The standing order](#after-alice-refines-may-eve-demand-a-second-copy-of-the-original-piece) · [The count](#does-one-count-of-eves-multiplications-run-unbroken-from-her-start-through-every-handoff-and-gate-and-who-holds-it)

### Which two advances may Dido compare?

**Resolved for two witnessed halving occurrences on the rooted $3/2$ walk.** Dido may join at the first bookmark, keep both occurrence identities and her calculation across handoffs, and refine the comparison for the same pair with later public G/H reports and finite rational arithmetic. She needs only the reports since joining. The growing integer record belongs to Dido. The permission supplies no absolute tick, native coordinate, silent mark or finer remeasurement of an old Alice mark. The receiver eventually gives a sound verdict for every distinct pair. Consecutive returns also admit the immediate G/H lookup. [Receiver and proof](DAY-ERROR-COMPARISON.md#comparing-any-two-witnessed-halvings) · [Lookup at closure](DAY-ERROR-COMPARISON.md#a-comparison-dido-can-make-at-closure)

For arbitrary silent occurrences, which events let the receiver identify both positions, and which issued data could bound both advances? The five-bit native experiment uses identified dyadic names and a displacement word at its announced precision. Comparing two already witnessed halvings resolves one request in the chase. A general strategy for selecting visits to bracket the maximum is a further question. [Fixed-precision comparison](DAY-ERROR-COMPARISON.md#fixed-precision-marks-and-silent-occurrences) · [Primary question about the successful chase](#does-the-history-of-a-successful-chase-force-the-exponential-curve)

[Accepted paper placement for the G–H–H handoff](PAPER-EXAMPLES.md#what-dido-learns-after-a-handoff)

**Independent review for a chase auditor.** At which move, if any, does the referee first receive information the players did not earn? Follow the opening mark, the silent closure and the subsequent public report. For the Day comparison, trace the first claimed bound on each advance back to a tag, a retained name or a certified displacement word, and check when it became available. [Private closure](PASSAGE-AT-A-SILENT-MOVE.md#the-private-arrival-acknowledgement) · [Two silent moves](DAY-ERROR-COMPARISON.md#two-silent-moves-with-opposite-answers)

### Which title and abstract instructions should the ledger preserve?

The author’s working title is *There and Back Again: Arithmetic Memory and Logarithmic Rigidity in a Game on the Circle*. The two-move cancellation has priority in the abstract. The G–H–H handoff opens the section on comparing Day errors. What further instructions from the earlier discussion should guide the abstract wording? [Working outline](paper/there-and-back-again-outline.md) · [Accepted examples](PAPER-EXAMPLES.md) · [Primary question about the successful chase](#does-the-history-of-a-successful-chase-force-the-exponential-curve)

### How should referees receive the archived Lean supplement?

**Resolved for this manuscript.** The owner chose a ZIP for direct submission. Include the rendered paper and the pinned Lean source in the packet. Give the source revision and archive identification in Appendix A and make the declaration links work after extraction. [Referee-copy requirement](paper/PAPER-MIGRATION-PLAN.md) · [Recognition question the supplement documents](#does-the-history-of-a-successful-chase-force-the-exponential-curve)

### May the reviewed one-lap episode go onto main?

**Resolved.** The owner approved the fast-forward, and `main` advanced from `4c04c39` to the reviewed `d7acb3e`. The fourth-move exercise is on `native-cycle-fourth-move` for separate review. [Reviewed episode](https://github.com/Protonk/landfall/commit/d7acb3e3d659d847afd52f3a530519001f887481) · [Primary question about recognition](#does-the-history-of-a-successful-chase-force-the-exponential-curve)

### What should a reader prove about laps on finer grids?

Two readers reconstructed the seven-point ruler on p. 9 and found the first disagreement with Eve’s exact walk. Both paused at the claim for *any* sequence of cycles as the grid gets finer. Should §6.4 give them a theorem to apply to invariant visit distributions, or teach the compactness argument that proves the limit? The choice determines how much of Appendix B’s limiting argument belongs in the body. The computed fourth move and the even-grid error bound are available under either approach. [Page-ordered review](audits/claim-review/REPORT.md#walking-the-paper-with-a-pencil) · [Primary question about recognition](#does-the-history-of-a-successful-chase-force-the-exponential-curve)

## What binds the clock to the chase?

In the peg trial Eve makes five multiplications and Alice performs five dependent squares. Alice can post her answer before Eve closes the peg or just after. The counts agree on both plays. Using the cost of Alice’s work to predict a catch requires a rule that excludes one of those orders. [Race at the peg](SPEND-AND-TIME.md#what-a-race-would-establish)

### Which event counts as catching Eve?

Two traversals have the same marks and carries at every tick. A crossing test accepts both. Requiring occupancy of Dido’s peg at a specified instant inside the move accepts only one. [Two traversals on the same clock](CHASE-WITNESSES.md#same-observations-different-timed-verdicts)
