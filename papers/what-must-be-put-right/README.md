# What Must Be Put Right

Alice stops at $1/2$ after two squares. Dido later copies that entry into a ledger that calls for the continued value and the size of its change. The two repair orders come with the same slip and the same notice. [Manuscript](WHAT-MUST-BE-PUT-RIGHT.md) · [Reading copy (PDF)](WHAT-MUST-BE-PUT-RIGHT.pdf)

## Cast and proofs

**Alice** sees the completed divisions. The final divider can change the direction of continuation while preserving the stop. She could tell Dido the direction by retaining division parity. [Terminal pair in Lean](../../clients/what-must-be-put-right/RepairOrders.lean#L49) · [Parity reader](../../formal/Arithmetic/Continuation/CompleteRecord.lean#L88)

**Eve** is offstage in this experiment. The clerk applies the same public continuation to the actual history. The reuse notice is truthful on both histories. The history column is available to the verifier. [Ledger and notice](WHAT-MUST-BE-PUT-RIGHT.md#two-boxes-in-didos-ledger) · [Rocq evaluator](../../clients/what-must-be-put-right/RepairOrders.v#L23)

**Dido** may write in the box named by the order. From the same stopped slip she can correct the magnitude to $1/8$. The two possible continued values require different entries. Both kernels check the criterion for a fixed record and order. [Lean writer](../../clients/what-must-be-put-right/RepairOrders.lean#L13) · [Two orders in Rocq](../../clients/what-must-be-put-right/RepairOrders.v#L32)

## Build the reading copy

From the repository root, with Pandoc on PATH and the Python package `typst` installed, run

```sh
python3 papers/what-must-be-put-right/build_paper.py
```

The builder needs only the adjacent Markdown and [interval drawing](continuation-strips.svg). It writes the PDF beside them. A build with just these three files in an empty directory reproduced the reading copy byte for byte using Pandoc 3.12.1, `typst==0.15.2` and its bundled fonts.

## Run the reviewer client

From the repository root with the [pinned Lean setup](../../README.md#reproduce-the-lean-passes) and [Rocq toolchain](../../rocq/toolchain), run

```sh
sh clients/check.sh
```

The shared checker compiles both versions of `RepairOrders` and replays them with `leanchecker` and `rocq check`. The proofs start from the public libraries in [the paper's base checkout](https://github.com/Protonk/landfall/commit/03de5e723b0dd9ccd85f067999fe343291bf9fa1). [Lean client](../../clients/what-must-be-put-right/RepairOrders.lean) · [Rocq client](../../clients/what-must-be-put-right/RepairOrders.v)

| Claim | Hypotheses and evidence |
| --- | --- |
| Common repair criterion | Fix a record and an order. Supply the history-to-record map, the available actions and the success relation. In both clients, `common_repair_iff` says that a writer using only the record can succeed there exactly when one available action succeeds on all histories producing it. The proof constructs the constant writer for that record. |
| The two orders | In both clients the one private gap selects $(2)$ or $(1,1)$. The record is the stopped integer $4$ in eighths. The public sum, appended digit, copied entries and truthful notice are fixed on both rows. Under either order the writer may enter any rational in the named box. Both kernels check `no_exact_value` and the explicit constant writer in `magnitude_one_eighth`. Lean takes the continued integer from the gap evaluator and divides by eight. Rocq composes the digits on a rational tail. [Lean integer specification](../../formal/Arithmetic/Continuation/ScaledAction.lean#L28) · [Rocq rational action](../../rocq/continuation/HeadAction.v) |
| Exactly two histories | The manuscript recovers each gap from the stopped value until only two squares remain. The Lean client's `terminal_pair` also proves that for every positive-digit prefix and $a\ge1$, the only lists with the stop of the ending $(a+1)$ are that list and its partner ending $(a,1)$. It uses the shared terminal split, faithfulness of the head action and its determination by the stop and direction. At $S\ge2$ every history has one of these endings. [Split and faithfulness](../../formal/Arithmetic/ChangeEvaluation.lean#L294) · [Stop and direction](../../formal/Arithmetic/ChangeEvaluation.lean#L481) |
| Price of the missing bit | Both shared libraries give the exact additional fixed width for all stop/append-2 bit queries when the earlier integer is held. It is one bit for $S\ge2$. Their parity readers attain it. The uniform two-history conclusion uses the separate argument above. [Shared handoff statements and decoder hypotheses](../../clients/README.md#what-does-dido-already-hold) |
| Accuracy and the strip experiments | The manuscript derives the reflection test for single answers, the sharp closed tolerance $2^{-S}t$, both pairs of strip lengths and the interval overlap formula. The black sum-level sets come from Kesseböhmer and Stratmann. The planar uniqueness and symmetry results belong to Averkov and Bianchi. [Sum-level sets, Fig. 1](https://arxiv.org/pdf/0901.1787#page=2) · [Covariogram, §4](https://arxiv.org/pdf/0711.0572#page=6) |
