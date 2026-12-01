# Working in Landfall

The ambition is to carry Dido’s equality condition onto the log-circle, starting from Day’s coarse approximation and refinement. Could the permitted computations force the one curve on which Alice, continually entering wrong figures, can still catch Eve? The eventual arithmetic question is whether a hypothetical algebraic relation would require a machine to identify two histories whose continuations must differ.

Read the opening of [the plan](LANDFALL-LEAN-PLAN.md) for the question and the source manuscripts. For the completed experiments, start with [the audit handoff](AUDIT-HANDOFF.md). It identifies the exact declarations and what each observer receives. The old build order is historical. Use the [README](README.md#reproduce-the-lean-passes) to reproduce the checked results.

## Questions for the owner

**Use [OPEN-QUESTIONS.md](OPEN-QUESTIONS.md) for any kind of question for the owner.** Requests for a paper, a problem in a proof, the intended meaning of a term, a design decision, and an implementation question all belong there. An agent coming from a future thread should be able to tell what prompted the question and what an answer would change. Incorporate an answer into the relevant guidance or argument when it arrives. Other work can proceed wherever it is independent of that answer.

## Names

Alice and Eve carry the chase. Dido appears where she keeps an endpoint Alice cannot read, measures a segment, or records that she reversed a particular piece. Paintapu belongs to the coda. Name any other party by what it receives and does, as in *the receiver at the join* or *the outer-cylinder reader*. A record carrying a run identifier and a verdict can be called a *ticket* in prose.

A *path* is the sequence of edges entered. A *run* is one identified execution along a path. A *draw* selects a run from Eve’s law, and a *fresh draw* is independent of earlier ones. An event has a probability before a draw and a truth value after it. When a claim depends on what comes first, say whether that means address position, reading order, child order at a parent, or what is available before a transition. Say who performs each step that stores a bit, rereads a phase, or samples.

Lean files and identifiers take literal mathematical or computational names, including where the prose keeps a character. Rename without forwarding aliases and carry the change through [the audit inventory](formal/Audit.lean) and the current links. A link pinned to a revision keeps that revision’s names.

## Local materials

This repo owns guidance and material for the combined result. The sibling checkouts `../SlideRule/`, `../benford/`, and `../wedoincircles/` own their respective manuscripts, memos, and experiments. Use lowercase `benford` in filesystem paths. The [source map](LANDFALL-LEAN-PLAN.md#pinned-source-manuscripts-and-memos) also works from a standalone clone.

Give a reader enough information to reproduce a comparison. For a machine claim, identify the inputs and operations Alice gets, what survives a merge, what the observer sees, and what counts as success. For a geometric claim, name the curve, its clock, and the quantity attaining equality. Say whether the support is a derivation here, an upstream argument, a recorded experiment, or a Lean-checked theorem. A source memo can guide work while its original is on another machine. Identify the original passage when a conclusion depends on checking it.
