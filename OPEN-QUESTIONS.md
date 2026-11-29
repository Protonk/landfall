# Open questions — agents can ask the owner anything here

**Agents can leave any kind of question for the owner here.** Requests for papers, problems with proofs, questions of design or implementation, and half-formed questions about the research direction are all welcome. Add enough context that the owner can answer without reconstructing the conversation. These questions can be taken one at a time.

## Alice and Eve

- What does Eve do on a turn, and what does Alice get to see before and after entering a wrong figure? The earlier paper has a demon observing rounding responses. The finite plan has an observer who knows only marginals or expected transition counts. Which, if either, describes Eve in the new chase?
- What counts as catching Eve, and what does “continually lucky” mean? For independent fair bits, any specified finite prefix has positive probability while one prescribed infinite tape has probability zero. Is the proposed survivor one compatible history through all depths, a positive-probability event, or a strategy that can recognize and signal its success? Can different programs tracing the same curve count as the same survivor?
- May Alice read the numerical total she has emitted, or only her finite control state and the next input? Does a prefix tag count toward the state budget? The suffix-exchange witness depends on which histories really have identical futures. If the cost of logarithmic addition enters the argument, who supplies the ratio of the operands, and in which representation?

## The geometric and arithmetic arguments

- What geometric object should a successful history trace, and what supplies its clock? Are the ordered vertices of a refining polygon part of what Alice or Eve can observe? Dido fixes the shape under reparametrization. The midpoint test in the plan fixes a clock. We need a reason that success in the chase enforces an equality that distinguishes those clocks.
- Would equality emerging only in the limit suffice, with a controlled error at each refinement as in the strip experiment? Or should a finite equality case already identify which next move Alice must make? This affects whether the finite test can settle the intended question.
- Is there a candidate first example of how an assumed polynomial relation would force an illegal merge? SlideRule considers a relation in $e$ and $\ln 2$, and the circle project considers $e$ and $\pi$. An example specifying the relation’s inputs, the histories forced together, and the observable that still separates them would give the arithmetic argument a first test.
- Does the rooted chase serve your intended application on its own, or does the bridge need to survive a change of root? If the latter, what feature of a legal computation could give a single invariant measure on Bowen’s tiling space? This determines whether the missing transport belongs in the first assessment.

## Sources, implementation, and standing guidance

- When a primary-source check is needed, which papers can you supply from the other machine? The first identified scans are Schatte 1986 and the 1988 *Mathematische Nachrichten* paper. The existing memos give the expected filenames. A particular use of Bowen or Hurwitz may prompt a different first request. The finite midpoint and suffix-exchange calculations can be assessed now.
- Once you have assessed the arguments, which result would you want checked first in Lean? The midpoint equality tests the clock, the four-address witness tests lost information, and the rooted chase tests refinement. This choice determines the scope of the first build.
- Which instructions should become standing guidance here? In particular, how should an agent record reliance on transcendence results, preserve an instructive failed attempt, and distinguish a correction to this companion from one you want made in a source repo? [Discussion in the plan](LANDFALL-LEAN-PLAN.md#standing-guidance-to-discuss-with-the-owner)
