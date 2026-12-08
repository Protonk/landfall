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

The shared library guide gives the claim-by-claim correspondence. [The two orders, the missing bit and the strip experiments](../book/library.md#two-repair-orders)
