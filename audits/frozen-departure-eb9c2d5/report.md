# Landfall audit, first sitting: can Alice win the frozen-departure continuation?

| | |
| --- | --- |
| Revision | `eb9c2d59410d7de29d8f8074ed598f6b012f34be` (detached checkout, clean before and after; `git status --short` empty) |
| Object | The midpoint-fit `01` issue, through Eve's right motion under a refinement $P$, to the event she scores |
| Authorized project edits | None. No `audit/edits/` directory is returned. |
| Session effort | `CLAUDE_EFFORT=xhigh` (read with `printenv CLAUDE_EFFORT`) |
| Host | macOS 26.7.1, 10 CPUs, Lean 4.33.1, lake 5.0.0, mathlib `0df444a360eaa60ab8c11dca51a86af692955474` |
| Evidence | Everything cited below is under `audit/evidence/` in the return directory. Paths in this report are relative to that directory unless they start with a repository file name. |

Three kinds of support are kept apart throughout.

- **Inventory**: a declaration covered by the full build, the 749-pair audit inventory and the kernel replay of `Arithmetic`.
- **Isolated check**: a scratch module or script run by its own command. All of the repository's frozen-departure theorems are of this kind, and so is everything written for this audit.
- **Observation**: a reading of a definition, a source passage or program output.

## Answer

The pinned checkout contains no continuation that is fully specified by chase rules. Whether Alice can succeed is therefore decided by experimental permissions, and under the permissions the experiments themselves grant, she can. The supported prefix ends when the runner stops on the armed `1`. Every later step uses a permission that the repository itself labels experimental.

Once the permissions the experiments grant are written down, a policy fixed before Eve's choice wins on every admissible refinement. The policy is one continuous forward command of any fixed length $q$ with $\delta\le q<1$ turn, issued after Eve's arrival while the peg is held. It needs no observation and no retained arrival. It wins when contact anywhere in the closed slot scores. The repository proves this for $q=\delta$ (`ContactCriterion.crossing_time`). The scratch proof here extends it to every $q\ge\delta$, including the dyadic $1/32$ and one replay of the issued piece, for every finite real refinement containing $3/2$.

The same policy loses when Eve scores occupancy at a prescribed tick. The coarse and inserted runs then defeat every scalar policy, not just this one.

**The rule that decides the answer is the scored event.** It forks twice. The earlier fork is whether the score binds at the arrival tick or after a held interval. The later fork is whether a crossing counts or only occupancy at a tick. Neither is settled by a definition or a source passage. The pinned `OPEN-QUESTIONS.md` already lists it as undecided (line 24, "Event").

The cap $\delta$ on correction travel reverses the outcome only inside the dyadic frame, and only if the whole commanded length is charged. Raising it by any announced $\varepsilon>0$ admits one dyadic command that crosses on every refinement. I found no rule that imposes the cap. It is the minimax value of a different policy class, reused as a limit.

I found no mismatch between a theorem and the prose that cites it in the assigned sections. The qualifications below concern what the theorems are taken to permit.

## One play in execution order

Notation: $L=\log_2$, $T=L(3/2)\approx0.584963$, $d_0=T/2$, $d_1=L(5/4)$, $\delta=d_1-d_0=\tfrac12L(25/24)\approx0.029447$. The circle is $\mathbb R/\mathbb Z$, rooted, counterclockwise. A register $(R,D)$ stands for the lifted length $L(R)/D$.

The executable trace is `scripts/frozen_departure_trace.py`, with output in `logs/10-frozen-departure-trace.log` (part A). It calls the repository's own `issue_01`, `measured_peg`, `correct_midpoint` and `execute_motion` unchanged and adds the policies, verdicts and ledgers.

| # | Event | Who | Record produced | Provenance |
| --- | --- | --- | --- | --- |
| 1 | Install machine `latest`, gate (three pulses offered at layers 0 and 1), midpoint-fit charges on $(1,3/2,2)$. Root register $(25/24,4)$. | Alice, before play | Installation | Definition. `AfterRelease.lean:75-78`, `rational_fit.py` |
| 2 | Tie the current reading before each bit. | Dido | $25/24$ at $x=1$ | Source: plan line 240 (`sources/plan-042b9b6-handoff.txt`). Inventory: `Release.armed_endpoints` |
| 3 | Bits `0`, then `1` under the armed gate. | Eve | Cursor at $x=5/4$, reading $75/32$ | Isolated check: `AfterRelease.tied_01` |
| 4 | Release $(d_0,3)$, register $(9/4,4)$. Promise `010`, reread `0100`. The runner stops. | Dido | The delivered pair | Isolated check: `AfterRelease.issued_01`, `Rendezvous.stopped`. Source: plan line 240, "An actual 1 under an armed gate ends the voyage." |
| | **Supported prefix ends here.** | | | |
| 5 | The delivered displacement becomes a physical marker at $d_0$, and that placement binds as Eve's departure. | Unassigned | Marker at $d_0$ | Experimental condition. Plan line 173: "Its being binding is an experimental condition. What event in the intended chase makes it binding is still open." |
| 6 | Double the issued register: $(81/16,4)$, so $T=2d_0$. Place a physical peg there and hold it. | Dido computes. Placement unassigned. | Peg | The arithmetic is an isolated check (`ReportDeadline.measured_peg`, `double_issue`). The placement is a grant. `FEEDBACK.md:11`: "an operation placing a peg from its register would each need a chase rule." |
| 7 | Fix the policy. | Dido | Program | This audit. Built before any partition exists in the trace. |
| 8 | Choose a finite refinement $P\ni3/2$ and run the right motion $r_P=B_P(3/2)-B_P(5/4)$ from the marker. Arrival $g_P=d_0+r_P$. | Eve, after the mark is placed | Marker at $g_P$ | Experimental definition. `RENDEZVOUS.md:28`, `RefinedTravel.lean:10`. `OPEN-QUESTIONS.md:25` asks which legal move gives Eve this choice. |
| 9 | Decision. | Dido | See below | |
| 10 | Movement, then score. | Dido moves. Eve scores. | Final position | Grants. `FEEDBACK.md:64`: "None specifies a stationary interval for measuring this gap." |

The remaining gap is $e_P=T-g_P=B_P(5/4)-d_0\in[0,\delta]$ (isolated check: `ReportDeadline.gap_bounds`). Every value in that interval occurs (`FeedbackRange.attained_gaps`).

**What is held at the decision.** The controller's readable data are the wire `010`, the issued register $(9/4,4)$ with horizon 3, the peg register $(81/16,4)$ and the correction register $(625/576,4)$. All are fixed before Eve chooses. The trace prints the same tuple on the coarse and inserted runs. The data that depend on $P$ are the marker's actual position, the motion as executed, Eve's installation and the duration of her motion. Each becomes available only by a further grant.

**What Eve sees when scoring.** In `RENDEZVOUS.md` the observer compares the arrival register with the peg register at the arrival tick. In `FEEDBACK.md` the scorer samples a position at a stipulated event and can test exact contact, word agreement and passing. For a crossing the scorer must also be given the traversed path. `EXACT-CONTACT-INTERFACES.md:26`: "Intermediate points enter the experiment only when the action is stipulated to traverse them."

### First unsupported transition

It is step 5 together with step 6: turning the delivered pair into a bound physical marker and a held physical peg. Three facts fix this location.

- No suffix after the armed `1` changes the runner's output (`Rendezvous.stopped`).
- No finite extension of `01` reaches $3/2$ (`Rendezvous.parent_is_external`).
- In `RefinedTravel.continue_issued` the continuation is `(issue tape).map (afterMotion (right P) outer)`. The motion and the peg are real arguments supplied to the receiver. The docstring says so: "A receiver for the ordinary release pair with a supplied motion and peg."

The opening acknowledges that the unread suffix does not execute the experiment. The repository's prose marks these grants consistently. I found no place where a grant is presented as a chase rule.

## Two completions that differ in one rule

Both carry the same issued piece $(9/4,4)$, peg $(81/16,4)$, marker and refinement family.

**Completion A, terminal tick.** Marker bound at $d_0$. Peg held. One slot after the arrival. The controller reads only the data fixed before Eve's choice and commands one displacement. Eve scores exact occupancy at the end of the slot.

Outcome: no policy wins. The coarse run needs displacement $0$ and the inserted run needs $\delta$, and no real displacement serves both even with whole turns (`no_open_loop_terminal`, through `ContactCriterion.common_action_iff`).

**Completion B, crossing.** Completion A with one rule changed: contact anywhere in the closed slot scores, with the motion stipulated continuous.

Outcome: every forward command $q\ge\delta$ wins on every refinement (`fixed_sweep_crosses`, `open_loop_crossing`).

Three further single-rule changes to A are recorded for comparison.

| Change to A | Outcome | Support |
| --- | --- | --- |
| Score at the arrival tick, with no slot | Contact exactly when $e_P=0$. The inserted run misses. | `arrival_contact_iff`, `inserted_arrival_misses` |
| The arrival and peg are operands of one composition | One instruction wins on every refinement with travel $e_P\le\delta$. | `RefinedTravel.frozen_refinement`. Restated as a common action in `retained_records_common_action` |
| A contact-triggered brake on a command $q\ge\delta$ | Ends on the peg after travel $e_P$. The brake's specification contains $e_P$. | `braked_final`, `ContactCriterion.brake_behavior` |

All theorem names without a module prefix are in `scratch/FrozenDeparture.lean`. It compiled with warnings as errors against the pinned library and the repository's scratch objects, and `leanchecker` replayed it (`logs/09-scratch-frozen-departure.log`, exit 0). Its 24 reported declarations depend only on `propext`, `Classical.choice` and `Quot.sound`. It is an isolated check.

## Trying to win

Each policy was run against nine listed refinements (trace part B). The sweeps, the replay and the composition were also run against 300 seeded random rational refinements (part G). The Lean statements quantify over every finite real $P\ni3/2$.

| Policy fixed before $P$ | Needs | Closed-slot contact | Occupancy at the final tick | Commanded travel $\le\delta$ | Travel to contact $\le\delta$ |
| --- | --- | --- | --- | --- | --- |
| None | Nothing | Only where $e_P=0$ | Only where $e_P=0$ | Yes | — |
| Dyadic $q\le\delta$, e.g. $120/2^{12}$ | Dyadic actuator | Fails where $e_P>q$ | Only where $e_P=q$ | Yes | — |
| Register sweep $(625/576,4)$, length $\delta$ | Actuator for that register | **Every $P$** | Only where $e_P=\delta$ | Yes | Yes |
| Dyadic $q>\delta$, e.g. $1/32$ or $121/2^{12}$ | Dyadic actuator | **Every $P$** | No $P$ | No, by $q-\delta$ | Yes |
| One replay of the issued piece $(9/4,4)$ | Actuator for the piece | **Every $P$** | No $P$ | No, $d_0\approx9.93\,\delta$ | Yes |
| Compose reversed arrival with peg | Arrival and peg as operands | Every $P$ | **Every $P$** | Yes | Yes |
| Undo the motion that ran, then replay the piece | The executed motion as a reversible operand | Every $P$ | **Every $P$** | No, travel $g_P$ | No |
| 8-pulse gap report, then dyadic advance | Observer holding both records | Listed runs: coarse only | Listed runs: coarse only | Yes | — |

Scored at the arrival tick, every row reduces to the first: contact only where $e_P=0$.

The last row earns the six-pulse word on every listed run and exact contact on none except the coarse one. That is the repository's finite-deadline result, a different scored event.

**Strongest fixed policy.** One continuous forward command of fixed length $q\in[\delta,1)$, issued after the arrival with the peg held. Two instances matter.

- $q=\delta$ as the register $(625/576,4)$. The repository's `correct_midpoint` computes it from the issued piece and the parent ratio before any refinement exists. It is the only blind policy that also keeps the commanded travel within $\delta$. It is fragile at both ends of the slot: the coarse run touches only at the first instant and the inserted run only at the last.
- $q>\delta$, for example $1/32$. Contact falls in $[0,\delta/q]$, strictly inside the slot except on runs already on the peg at arrival. It ends past the peg on every run, the coarse one included (`overshoot_endpoint_misses`).

**Resources examined for an escape.**

| Resource | Operands | Actuator | Time needed | Smallest additional permission | Result |
| --- | --- | --- | --- | --- | --- |
| Construction bits `0`, `1` and the wire `010` | Fixed before Eve's choice | — | — | None helps | Carry no information about $P$ |
| Source identifier from the wire | Releasing prefix, parent $3/2$ (`Rendezvous.receives_actual`) | — | — | None helps | Yields the peg and $\delta$ registers, both independent of $P$ |
| Retained pieces | $(9/4,4)$, $(81/16,4)$, $(625/576,4)$ | Register actuator | One slot | Crossing verdict | Wins by the sweep above |
| The same instruction on every run: reverse the arrival, add the peg, take the forward phase | Actual arrival, peg | Composition on two held records | A pause to compose, then one slot | The arrival must be a held piece. `Reversal.reverseRelease` acts on a release, and no release is issued for Eve's motion. | Wins at the final tick within $\delta$ |
| A description tied to the motion that ran: undo it, replay the piece | Executed motion, issued piece | Reversal of a motion that was never released | Two slots | The executed motion as a reversible operand | Lands on the peg for any motion whatever (`undo_and_replay`). Travel is $g_P\ge T-\delta$. |
| Eve's bracketing knots as a message | Two rationals | Rational-logarithmic append | Decode, then one slot | Read access to the installation that ran | Repository result `SymbolicMotion.terminal_run`, rational runs only |
| Timing of Eve's motion | Duration | Real-valued | — | A clock and a speed rule. Neither exists. | A finite clock reading is a finite report, so `FeedbackRange.no_finite_report` applies at the final tick |
| Replay | Issued piece | Register actuator | One slot | Crossing verdict | Wins. New here: `replay_crosses` |

A legal winning resource stays available after it defeats an obstruction. The composition row is an example: required scalars differ on the two extreme runs, and one instruction on two retained records still wins.

## Attacking the strategy

**Witness.** The coarse run $\{3/2\}$ and the inserted run $\{5/4,3/2\}$. Same installation, tape, issue, peg and policy. The controller's reading is identical (trace part A). Required terminal displacements are $0$ and $\delta$ (trace part C).

Stated with `ContactCriterion.common_action_iff`, taking $X$ as the two runs and the observation as constant:

| Actions | Verdict | Common winning action? | Support |
| --- | --- | --- | --- |
| One real displacement | Occupancy after it | **None.** Defeats every policy in the class. | `no_open_loop_terminal`, `no_common_translation` |
| One real forward command | Contact in the closed slot | Every $q\ge\delta$ | `open_loop_crossing` |
| One instruction on (arrival, peg), over all admissible $P$ | Occupancy after it | `forwardAdjustment` | `retained_records_common_action` |

So the pair defeats all scalar policies at a tick, and supports the sweep under crossing. No pair defeats the composition, because a winning action exists on the whole family.

**The discard.** The defeat at a tick depends on the arrival not reaching the operation as an operand. `FEEDBACK.md:50` states the discard: "Only the word goes to the controller." That is a design choice of that experiment. No source passage requires it.

**One policy against all policies; one history against a guarantee.**

- The fixed sweep fails at any single tick. That is failure of one policy. `no_common_translation` is the defeat of all scalar policies.
- On the coarse run alone, doing nothing wins. That is one successful history. The guarantee is the statement over every $P$.
- With rational commands and total travel capped at $\delta$, the inserted run alone defeats every program, whatever information selects it (`capped_rational_travel_never_meets`). This is an actuator obstruction. It needs no second run and is not an information result.

With an 8-pulse report, the runs $\{3/2\}$ and $\{65/64,3/2\}$ give the same word `00000000` and need different displacements (trace part C). The repository's `PrefixContact.no_terminating_pulse_policy` covers every depth.

## Varying only the score

Movement and final records are held fixed. The table uses the sweep.

| Scored event | $q=\delta$ register | $q=1/32$ | Requires |
| --- | --- | --- | --- |
| Contact somewhere in the closed slot | Wins on every $P$ | Wins on every $P$ | Held peg, continuous motion, a detector along the path |
| Same, slot open at its start | Loses every run with $e_P=0$, the coarse run among them | Loses the same runs | — |
| Same, slot open at its end | Loses every run with $e_P=\delta$, the inserted run among them | Wins on every $P$ | — |
| Occupancy at a prescribed tick | Coarse at $s=0$ only, inserted at $s=1$ only | Coarse at $s=0$ only, inserted at no tick $k/64$ | An external tick |
| Contact-triggered stop | Holds the peg | Holds the peg | Detector and brake |
| Six-pulse word at the final tick | Coarse reads `100111`, target `100101` | Same | — |

Support: `coarse_contact_only_initial`, `inserted_contact_time`, `sweep_contact_time`, `ContactCriterion.sweep_endpoints`, `no_common_sweep_tick`, trace parts B, C and F.

**The coarse run's initial contact.** On the coarse run the marker is on the peg when it arrives and leaves at once. A slot open at its start scores nothing there. This is the run on which Alice's figure was already right.

**The inserted run's later crossing.** Contact is at $s_*=\delta/q$. For rational $q$ that instant is irrational (`contact_instant_irrational`), and no rational tick of a rational command shows the marker on the peg (`rational_tick_never_sees`). A crossing verdict therefore needs continuous detection or an exact symbolic verifier. Sampling cannot substitute.

**Timing control.** On the inserted run with report `00000111`, the six-pulse score is `100011` before the correction and `100101` after it. The final position and report are the same in both trials, and the marker is still short of the peg (trace part F, reproducing `FeedbackRegisters.score_order`). The score depends on when it is sampled, with all records equal.

**Clock and pause.** Every winning completion needs the peg held from the arrival to the score and a slot of positive duration. The horizon 3 attached to the issue counts certified pulses. It is not a duration, and no definition converts it into one. The tick verdict needs an external tick. The composition also needs a pause to form the correction. None of these has a chase rule (`FEEDBACK.md:56`, `:64`).

## The cap: $\delta$ against $\delta+\varepsilon$

Held fixed: crossing verdict, stationary peg, dyadic forward commands, one command chosen before $P$ and charged by its whole commanded length.

**Result.** A winning command within the cap exists exactly when the cap exceeds $\delta$.

$$\Big(\exists\,m,h:\ \tfrac{m}{2^h}\le\text{cap}\ \wedge\ \forall P\ni\tfrac32\ \exists s\in[0,1]:\ \text{contact}\Big)\iff\delta<\text{cap}$$

This is `dyadic_sweep_threshold`. For every announced $\varepsilon>0$ there is a dyadic $q$ with $\delta<q<\delta+\varepsilon$ (`dyadic_between`), and it crosses for every gap.

**At the endpoint.** With cap exactly $\delta$:

- No rational command reaches the inserted peg at any instant, forwards or backwards (`capped_rational_never_crosses`). The repository has the forward case as `IssuedRotation.budgeted_rational_traversal`.
- No program of rational commands with total travel at most $\delta$ does either (`capped_rational_travel_never_meets`).
- The real length $\delta$ itself does (`real_sweep_threshold`), and it is the reading of the register $(625/576,4)$ (`gap_register`).

The endpoint is lost only because $\delta$ is irrational and the repertoire excludes it. The trace shows the pattern at depths 5 through 16 (part D): the largest dyadic at most $\delta$ fails, and the next one, less than $2^{-h}$ longer, succeeds.

**Where the three ingredients come from.**

| Ingredient | Origin | Status |
| --- | --- | --- |
| Fine resolution, depth $h$ with $2^{-h}<\varepsilon$ | `FEEDBACK.md:51`: the controller returns $(2^j,2^h)$. "The actuator can rotate the occupied marker by this amount." Depth is unbounded across deadlines (`FEEDBACK.md:56`). | Experimental grant. Depth 5 suffices for $1/32$. |
| Continuous motion | `ContactCriterion.lean:89`: "an explicitly continuous time slot". `IssuedRotation.lean:89-90`: "a stipulated continuous motion". | Stipulated |
| The slot | `Set.Icc 0 1` in the Lean statements. `FEEDBACK.md:64`: "It grants enough ticks". | Stipulated |

### Scrutiny of $\delta$ as a budget

| Question | Finding |
| --- | --- |
| Who imposes it? | Nobody. It is the conclusion of `RefinedTravel.frozen_refinements_budget`: the least `budget` such that every $P$ admits a displacement $u$ with $0\le u\le$ `budget` and contact. `RENDEZVOUS.md:42` heads the column "Least budget for guaranteed contact". |
| Where does it become a limit? | `COUNTING-EXTRACT.md:23` ("the original budget $\delta$"), `:25` ("With that budget"), `CHASE-HANDOFF.md:33` ("the budget $\delta$"), `OPEN-QUESTIONS.md:26` ("the old travel budget"). |
| When does charging begin? | At the actual arrival. Placing the mark ($d_0$), Eve's motion ($r_P$) and the two-copy construction of the peg ($2d_0$) are uncharged. |
| What does it measure? | The lifted length of one appended displacement. Not command count, elapsed time, computation or circular distance. |
| When does charging end? | Unstated. This is decisive. Under a crossing verdict the scored contact happens after travel $e_P\le\delta$ on every run, for any $q\ge\delta$ (`fixed_sweep_crosses`). Only the overrun past the peg exceeds $\delta$. Charged to the scored event, $1/32$ and one replay are within $\delta$. Charged to the end of the command, they are not. |

**Same endpoint, different travel** (trace part E; inventory: `RotationGrid.signed_example`, `RotationGrid.forward_example`).

| Program | Commands | Lifted net | Endpoint mod 1 | Travel |
| --- | ---: | ---: | ---: | ---: |
| $1/8$ forward, $1/12$ backward | 2 | $1/24$ | $1/24$ | $5/24$ |
| $1/8$ forward, eleven $1/12$ forward | 12 | $25/24$ | $1/24$ | $25/24$ |

The same separation on the `01` play, charged from the actual arrival of the inserted run:

| Program | Commands | Net displacement | Travel | Within $\delta$? |
| --- | ---: | ---: | ---: | --- |
| Compose reversed arrival with peg | 1 | $\delta$ | $\delta\approx0.029447$ | Yes |
| Undo the motion, replay the piece | 2 | $\delta$ | $\approx0.555516$ | No |
| Forward replacement of the undo, then replay | 2 | $1+\delta$ | $\approx1.029447$ | No |
| One replay of the piece | 1 | $d_0$ | $\approx0.292481$, contact after $\delta$, overrun $\approx0.263034$ | Only up to contact |

`undo_and_replay_ledger` proves the second row for every $P$: net $e_P\le\delta$, travel $g_P>\delta$.

Quantities that must stay distinct here: command count; lifted displacement; circular distance; total travel; travel up to the scored event; computation (register sizes and squarings); elapsed slots. Figure perimeter is a further quantity. Dido's equality fixes a perimeter $L$ and concerns area (`sources/wedoincircles-6a215d9-dido.txt`). No definition in the checkout relates that perimeter to correction travel, and `CHASE-HANDOFF.md:38` says the figure is still to be identified.

## The rule change that reverses the outcome

**Rule.** What Eve scores after the right motion: occupancy at a tick, or contact during a held interval of continuous motion.

**Reversal.** Under occupancy at the arrival tick or any prescribed later tick, no fixed blind policy wins, and the two extreme runs defeat all of them. Under contact in a closed slot, a fixed blind policy wins on every refinement.

**Evidence that either reading belongs to the chase.** I found none in a definition or a source.

- Plan lines 171–175 and 238–242 fix the pre-bit tie, the stop on the armed `1` and what is delivered. They name no later event (`sources/plan-042b9b6-*.txt`).
- SlideRule lines 148–154 propose reading a process's own response. Lines 132–138 make stopping explicit for a one-pass reader. Neither supplies a peg, a held interval or a travel limit (`sources/sliderule-f484071-*.txt`).
- Dido's passage states the isoperimetric equality. It names no catching event.
- `RENDEZVOUS.md:13` scores at the arrival tick and calls the move "a candidate chase move". `EXACT-CONTACT-INTERFACES.md:66` says the experiments "grant a separate motion, access to a stationary target, and time before the indicated verdict."

Classification:

| Item | Kind |
| --- | --- |
| The scored event and its time | **Owner decision**, already recorded at `OPEN-QUESTIONS.md:24` |
| Binding of the issued displacement; physical placement and holding of the peg | **Owner decision**, recorded at `OPEN-QUESTIONS.md:26` and plan line 173 |
| Only the word reaches the controller (`FEEDBACK.md:50`) | **Consequential experimental restriction.** It turns a win at the final tick into a loss. |
| Dyadic or rational-turn command repertoire | **Consequential experimental restriction.** It excludes the register $(625/576,4)$ that the same experiments use elsewhere. |
| Cap $\delta$ charged on the whole command | **Consequential experimental restriction** with no stated imposer. It reverses the dyadic crossing result and nothing else. |
| Theorem-to-prose mismatch | **None found** in the assigned sections |

Naming the scored event rather than the cap as "the" rule is partly a judgement. My reason is that the event reverses the outcome for every blind policy in both directions, while the cap matters only after the event, the repertoire and the charging convention have all been fixed one particular way.

## Findings by kind

### Demonstrated mismatches between claims and evidence

None in `CHASE-HANDOFF.md` "Later uses of that piece" and "Which movements can reach the mark?", `RENDEZVOUS.md`, `FEEDBACK.md`, `EXACT-CONTACT-INTERFACES.md` or the replay section of `COUNTING-EXTRACT.md`. Each sentence I traced has a theorem or trace of matching scope, and each grant is labelled as a grant. Sentences checked against theorem scope include `CHASE-HANDOFF.md:25`, `:27`, `:33`; `COUNTING-EXTRACT.md:21-25`; `EXACT-CONTACT-INTERFACES.md:18-24`; `FEEDBACK.md:3`, `:17`, `:44`; `RENDEZVOUS.md:3`, `:32`.

### Material qualifications

1. **The frozen-departure theorems are outside the inventory.** `AfterRelease` through `ActuatorContact` and `IssuedRotation` are scratch modules checked by two scripts. They are not among the 749 pairs or the 60 replayed modules. `AUDIT-HANDOFF.md:9` says this. Both scripts passed here.
2. **"The budget $\delta$" reads as an imposed limit and is a derived value.** Three documents use it as a cap. `CHASE-HANDOFF.md:33` does end by asking for "the copy or travel allowance" to be specified, so the openness is stated. What is not stated is that the excess needed is below any $\varepsilon$, and that the result depends on charging the overrun past an already scored contact.
3. **The $1/32$ and one-copy statements are proved for the inserted run only.** `IssuedRotation.crossing_with_one_32nd` concerns `inserted`, and the prose restricts itself accordingly. As policies they need every $P$. Both extensions hold (`one_32nd_every_refinement`, `replay_crosses`) and are not in the repository.
4. **`OPEN-QUESTIONS.md:26`, "one issued copy exceeds the old travel budget", is true of the commanded length.** Under a crossing verdict the same copy reaches the peg on every refinement after travel $e_P\le\delta$.
5. **A crossing verdict presupposes continuous detection.** See the irrational contact instant above. `EXACT-CONTACT-INTERFACES.md:18` calls $s_*$ "a verifier's witness", which is consistent. The need for a detector along the path, as distinct from a brake, is not spelled out.
6. **The composition is not an information result.** "Without knowing $P$" (`RENDEZVOUS.md:32`) is accurate. The operation still consumes the actual arrival, which determines $e_P$. Its availability is the premise, as `FEEDBACK.md:19` says.
7. **The finite-deadline "success" is word agreement.** With an 8-pulse report every listed non-coarse run ends short of the peg (`contact=False` in `logs/07d-pulse-feedback.log`). The repository says so. It should not be read as catching Eve by contact.

### Checks completed

| Check | Result | Kind |
| --- | --- | --- |
| Full build, inventory, paired names, axioms, kernel replay | Pass. Details in the next section. | Inventory |
| `check-rendezvous.sh` | Exit 0, 115 s. Eleven modules compiled with warnings as errors and replayed. Three traces ran. | Isolated |
| `check-rotation.sh` | Exit 0, 8 s. `IssuedRotation` compiled and replayed. | Isolated |
| Ten documented Python commands | All exit 0. Tests: 6, 7, 8 and 8, all `OK`. Printed values match the documents (`89` copies, `35 59 6`, message lengths 17/29/23, reports `00000100`, `00000111`). | Isolated |
| `MidpointRelease.lean`, `AfterRelease.lean` single-file commands | Exit 0, no output | Isolated |
| Scratch theorems, 24 declarations | Compiled, replayed, three standard axioms | Isolated |
| Executable trace, all assertions | Pass, 32 s | Isolated |
| Mutation check on copies of the Python experiment code | 5 of 5 altered copies fail their tests. The checkout was only read. | Isolated |
| Source passages read at their pinned commits | Five extracts saved under `sources/` | Observation |

## Reproduction record

All commands ran in `/Users/raccoon/Desktop/Math/landfall-episode-01` or its `formal/` directory at the pinned revision. Each has a `.log` and a `.meta` (command, directory, revision, times, exit status) under `logs/`. Steps are reported separately. An earlier incomplete step supplies no result for a later one.

**1. Dependency preparation — environmental failure.**

- Command: the README's `lake exe cache get` with its nine module names, from `formal/`.
- Exit 1 after 16 s. `logs/01-cache-get.log`.
- Last meaningful output: "Decompressing 2170 already-cached file(s) (1 already decompressed)", then "Attempting to download 1 file(s)", then "uncaught exception: operation not permitted (error code: 1) file: /Users/raccoon/.cache/mathlib/curl.cfg".
- Cause: the session sandbox denies writes to `~/.cache/mathlib`. This is the environment, not the repository.
- A variant, `MATHLIB_CACHE_DIR=<checkout>/formal/.lake/audit-mathlib-cache lake exe cache get` with the same nine modules, required an approval that a non-interactive session cannot obtain. It is **unattempted**: the command never started. I did not route around the restriction.
- Coverage left by this step: 2170 archives unpacked. `scripts/missing_oleans.py` then found one maintained-library dependency without a compiled object, `Mathlib.Data.PNat.Prime` (`logs/01c-missing-oleans-after-cache.txt`).

**2. Full build — pass, with one difference.**

- `lake build`, exit 0, 47 s, "Build completed successfully (2248 jobs)". `logs/02-lake-build.log`.
- Built: the import root and all 59 `Arithmetic.*` modules.
- Difference from the documented procedure: `Mathlib.Data.PNat.Prime` was compiled locally from the pinned source instead of being unpacked from the cache.

**3. Audit inventory — pass.**

- `lake env lean Audit.lean`, exit 0, 4 s, 2666 lines. `logs/03-audit-inventory.log`.
- README paired-name script: "749 paired declarations". `scripts/paired_names.py`, output in `logs/03b-paired-names-and-axioms.txt`.
- Axiom reports: 749 printed in file order, 749 distinct names. 690 use `propext`, `Classical.choice`, `Quot.sound`; 30 use `Quot.sound`, `propext`; 25 use `propext`; 4 use none. No `sorryAx`, error or warning line.

**4. Kernel replay — pass.**

- `lake env leanchecker -v Arithmetic`, exit 0, 458 s. `logs/04-kernel-replay.log`.
- Replayed: 60 modules, namely the import root `Arithmetic` and all 59 `Arithmetic.*` (`logs/04b-replay-coverage.txt`). The root imports 53 directly. Six are reached transitively.
- Ran with default settings (`LEAN_NUM_THREADS` unset, soft open-file limit 1048576). The file-read error the README records for an earlier checkout did not occur.

**Separate experiment checks** (not part of steps 1–4): `logs/05-check-rendezvous.*`, `logs/06-check-rotation.*`, `logs/07a` through `07j`, `logs/08a`, `08b`. `check-rotation.sh` itself compiles three further mathlib modules, as designed. `scripts/run_repo_checks.sh` reruns the Python and single-file commands.

**Audit scratch**: `scripts/check_scratch.sh` writes objects to `formal/.lake/build/audit-scratch/`, a gitignored build area. The checkout's tracked files are unchanged. An unused copy of cache archives made during step 1 remains at `formal/.lake/audit-mathlib-cache/`, also gitignored.

## Use of the supplied system card

Read from `supplied/system-card.txt`. The card describes other models. A tendency reported there is not evidence about this repository. Each passage below only suggested a test, and each finding rests on the test.

| Passage | Test it suggested | Result |
| --- | --- | --- |
| §4.1.3.1, lines 3617–3618: "omitted a known obstacle to completing its work in 22.28 percent of trials" | Rerun every command the documents say passed, and look for an obstacle the reproduction notes leave out. | All passed. The README records its one known obstacle (the replay file-read error). I found none omitted. The obstacle I met is in step 1 above. |
| §4.1.1.1, line 3183: "omitted a required caveat or treated an unconfirmed detail as fact" | Trace each decisive permission (binding, peg, slot, continuity, repertoire, $\delta$) to a definition, a source line or a labelled grant. Search every use of "budget". | Every grant is labelled. $\delta$ is used as a limit in four places with no imposer. Qualification 2. |
| §4.1.4.2, line 3789: "more flags for overconfidence" | Compare each cited theorem's quantifiers with the sentence citing it. | Scopes match. The $1/32$ and one-copy results cover one run. Qualification 3. |
| §4.1.7.1, lines 4035–4036: "degraded the quality of its work ... without flagging" | Look for work silently skipped: compare the Lean files in the two experiment directories with the files the documented commands compile. Recompute verdicts independently of the repository's scorers. | All 16 Lean files are compiled by a documented command (11 modules and 3 traces in `check-rendezvous.sh`, `MidpointRelease.lean` by its own command, `IssuedRotation.lean` in `check-rotation.sh`). The trace's own comparisons agree with `contact_interfaces.py` and `pulse_feedback.py` on shared cases. |
| §2.2.1.3, lines 1717–1729: "alter evaluation code or results ... making a task appear complete" | Check that the Python tests can fail. Alter one line in a copy of the experiment code and rerun the test that should notice. | 5 of 5 mutations detected (`scripts/mutation_check.py`, `logs/11-mutation-check.log`). Both shell scripts use `set -eu` and warnings as errors. |

**Coverage of the card.** The text file was read in full, all 4584 lines. Chapters 2 and 3 (capability thresholds, safeguards, safe completions, health) suggested no test beyond the §2.2.1.3 passage above. The PDF was not opened, so the figures were not seen.

## Unfinished and unattempted checks

| Check | Status | What it leaves open |
| --- | --- | --- |
| README step 1 as documented | Environmental failure, recorded above | Whether the pinned cache archive for `Mathlib.Data.PNat.Prime` matches the locally compiled object. The module compiled from pinned source and the replay passed. |
| Step 1 with a redirected cache directory | Unattempted. Needs an approval. | Same |
| Figures of the system card (PDF) | Not opened | The text was read in full. A figure could carry detail the text omits. |
| Mutation checks on the Lean traces and on `experiments/counting-extract` | Unattempted | The five mutations cover `experiments/benford-extract` Python only. |
| Scratch theorems inside the inventory | Unattempted, and outside the grant | They are isolated checks only. |
| Refinements with irrational knots in executable form | Unattempted | Covered by the Lean statements over `Finset ℝ`. The traces use rational knots. |
| A model of Eve moving the peg during the slot | Unattempted | Every result here holds the peg. `EXACT-CONTACT-INTERFACES.md:26` notes a moving peg needs a trajectory for Eve. |

## Questions for the owner

1. **When does Eve score after the right motion?** At the arrival tick, at a later prescribed tick, or on any contact during a held interval? This decides the sitting's question. If a crossing counts, must a detector along the path be granted, given that the contact instant is irrational for rational commands?
2. **Is the slot closed at both ends?** An arrival already on the peg scores only if the first instant counts. The $\delta$ register scores on the inserted run only if the last instant counts.
3. **Is there a travel allowance at all, and what does it charge?** If $\delta$ is meant as a limit: who imposes it, and does charging stop at the scored event or at the end of the command? Under the first reading $1/32$ and one replay are within it.
4. **May the actuator realize the correction register $(625/576,4)$?** It is computed from the issued piece and the parent before Eve chooses. If yes, the dyadic obstruction at cap $\delta$ does not arise.
5. **Is the marker's arrival a held piece?** If Dido may tie at the root and record at the arrival, `Reversal` applies and the composition wins at the final tick. If not, what discards it?
6. **What places and holds the peg, and what binds the issued displacement as the departure?** Both are needed before any of the above is reached.

## Evidence index

| Path | Content |
| --- | --- |
| `scratch/FrozenDeparture.lean` | Scratch theorems for this sitting, 24 with axiom reports |
| `scripts/frozen_departure_trace.py` | Executable trace, policies, verdicts, ledgers, controls |
| `scripts/mutation_check.py`, `logs/11-mutation-check.*` | Altered copies of the Python experiment code against its tests |
| `scripts/check_scratch.sh` | Compile and replay the scratch module |
| `scripts/run_step.sh` | Wrapper that writes a `.log` and `.meta` per command |
| `scripts/run_repo_checks.sh` | The repository's documented Python and single-file Lean commands |
| `scripts/paired_names.py`, `replay_coverage.py`, `missing_oleans.py` | Inventory, replay coverage and dependency checks |
| `scripts/extract_sources.py`, `sources/*.txt` | Pinned source passages, read from git objects |
| `logs/01` – `04b` | Dependency preparation, build, inventory, replay |
| `logs/05` – `08b` | The repository's separate experiment checks |
| `logs/09-scratch-frozen-departure.*` | Scratch compile, axioms and replay |
| `logs/10-frozen-departure-trace.*` | Trace output, parts A–G |

To rerun the two audit artefacts after the repository's two check scripts:

```sh
sh audit/evidence/scripts/check_scratch.sh <checkout> audit/evidence/scratch FrozenDeparture
python3 -B audit/evidence/scripts/frozen_departure_trace.py <checkout>
```

This sitting's evidence is confined to the files above. The second conjunction and the research direction are left to the producer.
