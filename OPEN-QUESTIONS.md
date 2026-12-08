# Does one count of Eve’s multiplications run unbroken from her start through every handoff and gate, and who holds it?

Eve can multiply without halving, and a gate can stay silent. If Alice alone keeps the count, she must spend part of her record to pass it on. Dido might instead witness the count herself or start counting when the piece reaches her. [Comparison of the counting rules](UNBROKEN-COUNT.md#one-decision-under-three-questions)

## What can Alice forget about a computation and still answer for it later?

Forgetting is safe if the surviving record answers every legal later request. On the $11/9$ and $22/17$ walks, the heads $(3)$ and $(2,1)$ give Dido the same reading and wait six multiplications for digit 2. Asked for bit 2 of the new reading, she owes 0 and 1 respectively. Their closure ticks, 4 and 5 from Eve’s start, distinguish them. [Exact handoff comparison](audits/HANDOFF-CLOCK-COMPARISON.md#six-observations-of-time)

### Who hears a division close on the strip?

If the cutter is to hand a live instrument to Dido, does it supply its final division count, or can she hear each closure at a known square? The first square closes a division in $(1,1)$ and continues the same division in $(2)$. With the stopped value already held, even the final parity settles every §8.3 bit query. Without that value, $(2,2)$ and $(1,3)$ agree on both final counts and differ on bit 4. For the second trial in §8.3 the counter is set to even at the start, toggles at each completed division, and passes its final parity. The first trial supplies only the public frame. Hearing the square position of every closure would give Dido the entire gap mask. [Review and checked receivers](audits/dido-clock/README.md) · [What Alice can forget](#what-can-alice-forget-about-a-computation-and-still-answer-for-it-later)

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

[Accepted paper placement for the G–H–H handoff](papers/there-and-back-again/PAPER-EXAMPLES.md#what-dido-learns-after-a-handoff)

**Independent review for a chase auditor.** At which move, if any, does the referee first receive information the players did not earn? Follow the opening mark, the silent closure and the subsequent public report. For the Day comparison, trace the first claimed bound on each advance back to a tag, a retained name or a certified displacement word, and check when it became available. [Private closure](PASSAGE-AT-A-SILENT-MOVE.md#the-private-arrival-acknowledgement) · [Two silent moves](DAY-ERROR-COMPARISON.md#two-silent-moves-with-opposite-answers)

### Fable’s three-move replay

Two wraps from notch 12 to notch 6 give Dido a total of 42 spaces. A two-reversal count of 14 fixes the middle payment at 14 and leaves 28 for the outer pair. Lean and Rocq realize both $(14,14,14)$ and $(15,14,13)$ on the same rooted stretch, each with a fixed increasing scale. [Fable’s exercise](papers/there-and-back-again/THERE-AND-BACK-AGAIN.md#135-what-must-we-keep-for-the-next-question) · [Paired proofs](papers/book/library.md#three-move-checks) · [Primary question about the successful chase](#does-the-history-of-a-successful-chase-force-the-exponential-curve)

1. **When Fable takes the chalk, which marks from §13.4 still bind Alice’s scale?** On Fable’s stretch alone the covered halving can occupy any whole notch from 1 through 5. The earlier worked return puts $9/8$ at notch 4. Since the covered label $2187/2048$ is below $9/8$, using one scale for both stretches puts it below notch 4. With the earlier middle mark at 18, notches 1, 2 and 3 all fit, including both of Fable’s original drawings. [Earlier return](papers/there-and-back-again/THERE-AND-BACK-AGAIN.md#the-writers-side-of-the-two-hoops-134) · [Fable’s native labels](papers/there-and-back-again/THERE-AND-BACK-AGAIN.md#the-writers-side-of-fables-question-135) · [Changing an installation](#may-alice-change-the-installation-that-earned-a-pass-before-eves-next-move)

2. **When Alice stops between notches, should the counter measure signed distance or click once per whole notch crossed?** The supplied drawing with covered marks $5/2$ and $33/2$ lifts to $12\to26.5\to40.5\to54$. Its payments are $14.5,14,13.5$. Counting every whole notch reached after departure gives 14 clicks on each move, so either one-reversal lamp would light. With the signed distances used in the proofs, both lamps stay dark. [Fractional drawing](clients/three-move-drawings.tsv#L11) · [The two lamp tests](papers/book/library.md#three-move-checks)

3. **May Fable’s counter use the private arrival signal from §11.2 when Dido plays the chase?** The first replay switches at the public G and again at the silent tick before H. Once Dido has its reading of 14, a further replay that switches only at G and lights at $-14$ settles equality. With just that G switch, $(14,14,14)$ and $(14,15,13)$ both finish at $-14$. The private switch matters even when Dido chooses the public event for her final test. [The proposed controller](papers/there-and-back-again/THERE-AND-BACK-AGAIN.md#112-what-settles-the-silent-move) · [Who can act at a silent arrival](#may-eve-call-one-move-at-a-time-and-what-gives-dido-the-reading-at-a-silent-arrival)

**Conventions on the review branch.** Fable begins a fresh drawing with 1 at 0 and $3/2$ at 14. Alice then keeps one scale for the play and both replays. The board counter measures exact distance, including fractions of a space. On the half-space drawing the two single-reversal readings are $-13$ and $+15$. The board gives the counter a private switch at the silent arrival. Dido gets its final reading. Whether to equip a live chase counter with distance measurement and the peg controller’s arrival signal remains an owner decision. [Board instructions](papers/there-and-back-again/THERE-AND-BACK-AGAIN.md#135-what-must-we-keep-for-the-next-question) · [Worked return on a shared scale](papers/book/library.md#three-move-checks) · [Lean client](clients/ReplayCounter.lean) · [Rocq client](clients/ReplayCounter.v)

#### After Fable hands on the chalk

**If the lamp stays dark, should Dido’s successor be able to name the move that fell short?** No. The record tells them that the middle paid 14 and exactly one outer move fell short. Notch 1 gives $(13,14,15)$ and notch 3 gives $(15,14,13)$. Both hand on 42, 14 and a dark lamp. If the handoff owes the name as well, the counter can keep one more bit on a dark finish. Its G-only reading is $-16$ in the first drawing and $-12$ in the second. Below $-14$ names the first move, above names the last. [Writer’s calculation](papers/there-and-back-again/THERE-AND-BACK-AGAIN.md#the-writers-side-of-fables-question-135) · [Lean client](clients/ReplayCounter.lean#L28) · [Rocq client](clients/ReplayCounter.v#L33) · [What a handoff must remember](#what-can-alice-forget-about-a-computation-and-still-answer-for-it-later)

**You close with “I hope the voyage changes who you are.” Which calculation, conversation, or wrong turn changed you most along the way?** The reader brief describes what someone can do with the chalk by the last page. Your own turning point would give a reader a way to understand what you meant by that closing wish. [The last sum](papers/there-and-back-again/THERE-AND-BACK-AGAIN.md#14-conclusion) · [What the reader takes to the board](papers/there-and-back-again/PAPER-READER.md#the-readers-three-prerequisites) · [The question that started the chase](#does-the-history-of-a-successful-chase-force-the-exponential-curve)

### Which title and abstract instructions should the ledger preserve?

The author’s working title is *There and Back Again: Arithmetic Memory and Logarithmic Rigidity in a Game on the Circle*. The two-move cancellation has priority in the abstract. The G–H–H handoff opens the section on comparing Day errors. What further instructions from the earlier discussion should guide the abstract wording? [Working outline](papers/there-and-back-again/there-and-back-again-outline.md) · [Accepted examples](papers/there-and-back-again/PAPER-EXAMPLES.md) · [Primary question about the successful chase](#does-the-history-of-a-successful-chase-force-the-exponential-curve)

### How should referees receive the archived Lean supplement?

**Resolved for this manuscript.** The owner chose a ZIP for direct submission. Include the rendered paper and the pinned Lean source in the packet. The [shared library guide](papers/book/library.md#there-and-back-again-by-section) now holds the statement-by-statement concordance. The packet includes that excerpt with its source revision, archive identification and working local declaration links. [Referee-copy requirement](papers/there-and-back-again/PAPER-MIGRATION-PLAN.md) · [Recognition question the supplement documents](#does-the-history-of-a-successful-chase-force-the-exponential-curve)

### May the reviewed one-lap episode go onto main?

**Resolved.** The owner approved the fast-forward, and `main` advanced from `4c04c39` to the reviewed `d7acb3e`. The fourth-move exercise is on `native-cycle-fourth-move` for separate review. [Reviewed episode](https://github.com/Protonk/landfall/commit/d7acb3e3d659d847afd52f3a530519001f887481) · [Primary question about recognition](#does-the-history-of-a-successful-chase-force-the-exponential-curve)

### What should a reader prove about laps on finer grids?

**Resolved.** The owner wants the reader to build the seven-point ruler and prove convergence of the lap counts with the arithmetic already on the board. Section 6.5 uses consecutive convergents, the one-step phase error and a block begun at every place on the lap. The resulting estimate holds for every cycle. Appendix A retains the invariant-measure theorem as an alternative. [Counting from every place on a lap](papers/there-and-back-again/THERE-AND-BACK-AGAIN.md#rounded-lap) · [Page-ordered review](papers/there-and-back-again/audits/claim-review/REPORT.md#walking-the-paper-with-a-pencil) · [Primary question about recognition](#does-the-history-of-a-successful-chase-force-the-exponential-curve)

## What binds the clock to the chase?

In the peg trial Eve makes five multiplications and Alice performs five dependent squares. Alice can post her answer before Eve closes the peg or just after. The counts agree on both plays. Using the cost of Alice’s work to predict a catch requires a rule that excludes one of those orders. [Race at the peg](SPEND-AND-TIME.md#what-a-race-would-establish)

### Which event counts as catching Eve?

Two traversals have the same marks and carries at every tick. A crossing test accepts both. Requiring occupancy of Dido’s peg at a specified instant inside the move accepts only one. [Two traversals on the same clock](CHASE-WITNESSES.md#same-observations-different-timed-verdicts)
