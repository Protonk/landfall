# Working in Landfall

The ambition is to carry Dido’s equality condition onto the log-circle, starting from Day’s coarse approximation and refinement. Could the permitted computations force the one curve on which Alice, continually entering wrong figures, can still catch Eve? The eventual arithmetic question is whether a hypothetical algebraic relation would require a machine to identify two histories whose continuations must differ.

For work on *There and Back Again*, start with the [accepted examples and their placement](papers/there-and-back-again/PAPER-EXAMPLES.md).

Read the opening of [the plan](LANDFALL-LEAN-PLAN.md) for the question and the source manuscripts. For the completed experiments, start with [the audit handoff](AUDIT-HANDOFF.md). It identifies the exact declarations and what each observer receives. The old build order is historical. Use the [README](README.md#reproduce-the-lean-passes) to reproduce the checked results.

The `origin` remote is the private GitHub repository `Protonk/landfall`. Keep it up to date by committing completed work and pushing the working branch to `origin`.

## Questions for the owner

**Use [OPEN-QUESTIONS.md](OPEN-QUESTIONS.md) for any kind of question for the owner.** Requests for a paper, a problem in a proof, the intended meaning of a term, a design decision, and an implementation question all belong there. Keep narrower questions with the supporting decisions, applications, or sources they concern. Link them to the primary question an answer would advance. An agent coming from a future thread should be able to tell what prompted the question and what an answer would change. Incorporate an answer into the relevant guidance or argument when it arrives. Other work can proceed wherever it is independent of that answer.

## Local materials

This repo owns guidance and material for the combined result. The sibling checkouts `../SlideRule/`, `../benford/`, `../wedoincircles/`, and `../BIDDER/` own their respective manuscripts, memos, and experiments. Use lowercase `benford` and uppercase `BIDDER` in filesystem paths. The [source map](LANDFALL-LEAN-PLAN.md#pinned-source-manuscripts-and-memos) pins the four revisions and links to the passages used here. To read a frozen passage locally, use the commit named there, for example `git -C ../BIDDER show cb4cf7d:arguments/MEGA-SPIKE-FOUR-WAYS.md`.

Give a reader enough information to reproduce a comparison. For a machine claim, identify the inputs and operations Alice gets, what survives a merge, what the observer sees, and what counts as success. For a geometric claim, name the curve, its clock, and the quantity attaining equality. Say whether the support is a derivation here, an upstream argument, a recorded experiment, or a Lean-checked theorem. A source memo can guide work while its original is on another machine. Identify the original passage when a conclusion depends on checking it.
