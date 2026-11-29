# Working in Landfall

The owner wants an intermediate research artifact they can use to decide which arguments have applications and how far to proceed with Lean. The ambition is to carry Dido’s equality condition onto the log-circle, starting from Day’s coarse approximation and refinement. Could the permitted computations force the one curve on which Alice, continually entering wrong figures, can still catch Eve? The eventual arithmetic question is whether a hypothetical algebraic relation would require a machine to identify two histories whose continuations must differ.

Read the opening of [the plan](LANDFALL-LEAN-PLAN.md) first. It gives a positive example, a case where changing the machine reverses the outcome, and the gap between them. The numbered experiments later in the plan are candidates for formalization. The current handoff consists of guidance. The owner will use the assessment to choose the next work.

## Questions for the owner

**Use [OPEN-QUESTIONS.md](OPEN-QUESTIONS.md) for any kind of question for the owner.** Requests for a paper, a problem in a proof, the intended meaning of a term, a design decision, and an implementation question all belong there. An agent coming from a future thread should be able to tell what prompted the question and what an answer would change. Incorporate an answer into the relevant guidance or argument when it arrives. Other work can proceed wherever it is independent of that answer.

## Local materials

This repo owns guidance and material for the combined result. The sibling checkouts `../SlideRule/`, `../benford/`, and `../wedoincircles/` own their respective manuscripts, memos, and experiments. The plan records their starting revisions. Use lowercase `benford` in filesystem paths. [SlideRule’s Landfall folder](../SlideRule/landfall/) holds the earlier human-readable bridge and the reader guidance that went with it.

Give a reader enough information to reproduce a comparison. For a machine claim, identify the inputs and operations Alice gets, what survives a merge, what the observer sees, and what counts as success. For a geometric claim, name the curve, its clock, and the quantity attaining equality. Say whether the support is a derivation here, an upstream argument, a recorded experiment, or a Lean-checked theorem. A source memo can guide work while its original is on another machine. Identify the original passage when a conclusion depends on checking it.
