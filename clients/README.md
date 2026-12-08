# Using the proofs

A Lean client can depend on the `landfall` package in the checkout’s `formal/` directory. Use its `lean-toolchain` in the consuming project. With a local checkout, the dependency in the client’s `lakefile.toml` is

```toml
[[require]]
name = "landfall"
path = "/path/to/landfall/formal"
```

For a newly created independent project, you can share the checkout’s populated dependency cache. Create the client’s `.lake` directory and symlink its `packages` entry to the absolute `formal/.lake/packages` path in the checkout. Then run `MATHLIB_NO_CACHE_ON_UPDATE=1 lake update` in the client project, then build its targets. For a cold checkout follow the [pinned dependency setup](../README.md#reproduce-the-lean-passes).

For Rocq, build the importable sources and objects in a fresh directory. With the pinned versions on PATH, the following commands run from the checkout. The client can subsequently live anywhere. [Toolchain](../rocq/toolchain)

```sh
build=$(mktemp -d)
sh rocq/build-library.sh "$build/lib"
cp clients/HeadAtFour.v "$build/"
(cd "$build" && rocq c -q -Q lib '' HeadAtFour.v)
```

Run `sh clients/check.sh` to compile and kernel-check the clients in both provers. [Continuation in Lean](HeadAtFour.lean) · [Continuation in Rocq](HeadAtFour.v) · [Opaque bookmarks in Lean](OpaqueAfterH.lean) · [Opaque bookmarks in Rocq](OpaqueAfterH.v) · [Dense checks in Lean](WrongAtFiveFourths.lean) · [Dense checks in Rocq](WrongAtFiveFourths.v) · [Three-move drawings](three-move-drawings.tsv)

### Try your own drawing for §13.5

Could notch 2 at the covered halving and notch 17 at the silent tick fit the two counters? Copy the [drawing table](three-move-drawings.tsv), enter the two notches and your verdict `yes` or `no`, and run `sh clients/check.sh /path/to/your.tsv`. To inspect the exact inputs to the kernels, run `python3 clients/board_queries.py /path/to/your.tsv /path/to/an/existing/directory` and open the two `BoardQueries` files there. Each row asks whether a single strictly increasing scale exists on the rooted stretch beginning at arrival 6. Each prover checks the proposed verdict against its own proof. The generator translates the three columns and accepts integer or rational coordinates. The sheet includes both strict endpoints, an incorrect separation and one trial between notches.

The same command runs the two `ReplayCounter` clients. Keep the earlier mark at $9/8$ and see which bound it adds. On the half-space drawing, compare the two signed readings with the whole notches crossed on each move. Then remove the two-switch reading and see which unequal payments can light the G-only lamp. Put that reading back for the handoff. The two legal plays in `dark_lamp_opposite_shortfalls` both leave the lamp dark. The comparison in `short_move_of_G_reading` shows what the counter can save to name the short move. [Lean client](ReplayCounter.lean) · [Rocq client](ReplayCounter.v)

### What does Dido already hold?

Run `sh clients/check.sh` from the review checkout. Both kernels check the following client statements. The complete record in the first row is the pair of the prior observation and Alice’s message. The board row concerns one verdict before the lamp replay. [Worked records and clock comparison](../audits/dido-clock/README.md)

| What the client checks | Lean import and declaration | Rocq import and declaration |
| --- | --- | --- |
| For a fixed-width encoder, a total decoder exists exactly when legal heads with the same record agree on each common query. Both proofs supply a finite lookup. | `import CompleteRecord` · [`CompleteRecord.decoder_iff_same_answers`](CompleteRecord.lean#L16), using `Arithmetic.Continuation.Frame` | `From Client Require Import CompleteRecord.` · [`CompleteRecord.decoder_iff_same_answers`](CompleteRecord.v#L28), using `Continuation.HeadAction`, `GapQueries` and `Handoff` |
| Additional cost when the stopped value is supplied. | The earlier standalone [`Landfall.Probe.upgrade_iff`](../audits/circuit-probes-6e5ee59/Probe.lean#L25) imports `Arithmetic.ContinuationMenu` and takes the old bit word. The empty selector reads that word directly. | `Client.CompleteRecord` · [`stopped_cost`](CompleteRecord.v#L93) takes the integer and both selectors. [`read_stopped_correct`](CompleteRecord.v#L70) also serves a receiver given division parity. |
| With four squares and two completed divisions, appending 2 and asking for bit 4 gives opposite answers. | `import HeadAtFour` · [`HeadAtFour.heads_and_query`](HeadAtFour.lean#L13) | `From Client Require Import HeadAtFour.` · [`HeadAtFour.heads_and_query`](HeadAtFour.v#L8) |
| A sound verdict on the displayed board record must be wait. | `import ReplayCounter` · [`ReplayCounter.board_must_wait`](ReplayCounter.lean#L45), using `Arithmetic.ThreeMoveReplay` | `From Client Require Import ReplayCounter.` · [`ReplayCounter.board_must_wait`](ReplayCounter.v#L55), using `Board.ThreeMoves` |

Within the temporary build prepared by `sh clients/check.sh`, these are the replay commands for the three clients above. For Lean the script enters `formal` and adds the client object directory to Lake’s `LEAN_PATH`. For Rocq it maps the library and the clients to their logical paths. [Lean replay](check.sh#L27) · [Rocq replay](check.sh#L21)

```sh
leanchecker -v CompleteRecord HeadAtFour ReplayCounter
rocq check -silent -Q "$work/library" '' -Q "$work/client" Client \
  Client.CompleteRecord Client.HeadAtFour Client.ReplayCounter
```

To repeat the earlier Lean audit and the three receiver trials, run the following commands from the checkout.

```sh
(cd formal && lake build Arithmetic.ContinuationMenu Arithmetic.CircuitInterface)
(cd formal && lake env lean -DwarningAsError=true ../audits/circuit-probes-6e5ee59/Probe.lean)
python3 -B audits/dido-clock/receivers.py
```

## Statements and names

Lean declarations below live under `Landfall`. A shorter name in the same entry uses the preceding namespace. The bookmark operations use `Landfall.BookmarkReceiver` and the rooted comparison theorems use `Landfall.HalvingBookmarks`. Rocq names include the logical collection and file where needed. Import the file in the corresponding column.

| Question and domain | Lean import and declaration | Rocq import and declaration |
| --- | --- | --- |
| Which fixed widths answer **either** late continuation and every represented index? All positive compositions of one public sum. | `Arithmetic.Continuation.FixedWidth` · `CircuitInterface.exact_cost n b`, with sum `n+1`. | `Continuation.Handoff` · `exact_cost s b`, with premise `1 <= s`. Both characterize widths at least the number of gaps. |
| What integer does the bit query read? A digit acts by (2−t)/2ᵃ, the empty and appended-2 continuations supply t=0 and 1/2. | `Arithmetic.Continuation.ScaledAction` · `CircuitInterface.scaled_eq`, `answer_spec`. For zero padding use `unused_index` in `Arithmetic.Continuation.Frame`. | `Continuation.HeadAction` · `scaled_action`, `padded_bit`. |
| Produce an appended-digit query for two different heads of the same sum. | `Arithmetic.Continuation.FirstGap` · `PrefixParity.firstDifferingGap` followed by `queryAtGap`. The computed query satisfies `first_differing_gap_separates`. A supplied first unequal gap uses `first_gap_separates`. | `Continuation.GapQueries` · `highest_differing_bit_query` on the cut masks, with `highest_differing_bit_separates`. It uses the highest bit of the XOR of the appended integers. Import `Continuation.Handoff` for `head_separator`, which takes the digit lists and their legality premises. |
| Public appended digit, late index. Further restrict the query to a publicly announced menu of prefix lengths. | `Arithmetic.Continuation.FirstGap` · `PrefixParity.fixed_handoff_iff` for every index. `Arithmetic.ContinuationMenu` · `answer_menu_iff` for a particular menu, `empty_handoff_iff` for the empty **continuation** with all indices. | The published `Handoff.exact_cost` signature takes both continuations. The appended-digit separator supplies the lower-bound argument. The public-submenu price is formalized in Lean. |
| Execute a bookmark selection and hear a later tag, retaining the two opaque occurrence names. | `Arithmetic.Bookmarks.Receiver` · `BookmarkReceiver.bookmark`, `Handoff.hear`, `Handoff.winner`. | `Bookmark.Receiver` · `select`, `resume`, `winner`. `hear_tag` alone retains the saved log cell. |
| Why is a definite verdict true? | `Arithmetic.Bookmarks.Enclosures` · `BookmarkReceiver.logCell_spec`. `Arithmetic.HalvingBookmarks` · `verdict_sound` for a witnessed opening, positive report offset and k further genuine reports. | `Bookmark.Soundness` · `verdict_sound` on a compatible finite prefix, `named_order` when the two names are distinct. |
| When is a verdict guaranteed? | `Arithmetic.HalvingBookmarks` · `verdict_eventually` and `compare_bookmarks`. The horizon depends on the pair. | Finite-prefix soundness is in `Bookmark.Soundness`. The separate regression file `Bookmark.Trace` checks `fourth_with_saved_log` via the bookmark check script. The pointwise termination proof is in Lean. The no-uniform-deadline corollary is proved in the paper. |
| When every called move pays the same amount and its starts are dense, which payment and marks are forced? | `Arithmetic.Recognition.OrderedHops` · `DenseChecks.hops_after`, `hops_before`, `dense_checks_force_marks` for rooted, bounded arrival marks in native order, `dense_checks_force_reading` for a committed scale. | `Dense.Forcing` · `dense_forces_reading` on a scale assigned throughout the binade. `Dense.RightLimits.recover_assigned` proves the originally assigned values also equal t+c once every right limit equals t+c. |
| Which schedules recognize the log? An irrational log stride, one set of called indices, a rooted nondecreasing reading and the saved first piece. | `Arithmetic.Recognition.DenseStarts` · `DenseChecks.recognizes_iff_dense`, via `gap_admits_rival` for a specified strictly interior gap. The multiplier hypothesis permits 1; irrationality excludes it. | `Dense.Criterion` · `recognizes_iff_dense` for 1<m<2, with `missed_starts_admit_rival` for specified endpoints and `not_dense_has_gap` for classical extraction of a gap. |
| Which observations suffice on alternate halvings of the 3/2 walk? | `Arithmetic.DenseReturns` · `DenseReturns.alternate_calls_force_reading`. Each called return must settle. | The dense-start criterion uses checked individual payments. The scheduled settlement theorem is in Lean. |
| Which two covered marks fit the public three-move record at arrival 6? Which extra light decides equality? Notch distances and payments are real. | `Arithmetic.ThreeMoveReplay` · `ThreeMoveReplay.possible_hidden_marks_iff`, `rooted_realization`, `same_record_opposite_verdicts`. Use `alternating_record_iff` and `first_reversal_iff` or `second_reversal_iff` for any retained piece. | `Board.ThreeMoves` exports the same six theorem names and `rooted_GH`. Its real walk uses the Boolean carry of `Dense.Game`; Lean's `CarryClock` uses 0 or 1. Both count the carry **out of** the indexed departure. |

The receiver’s two bookmark slots can be named by values of any type. At selection with zero elapsed reports Lean returns the second slot and Rocq waits. The common strict comparison concerns two *distinct witnessed occurrences*. Both clients select after a report. The libraries give data and theorems inside each prover. Their cross-process handoff is tested on a specific serialized pair.

## Import migration

The earlier Lean modules re-export the moved names. For a new client choose the imports above. In Rocq the reusable names and logical paths survive. Five regression statements moved into `Continuation.Examples` from `HeadAction` (`two_heads`, `bit_two`), `GapQueries` (`sum_two_query`, `sum_three_query`) and `Handoff` (`sum_one`). The continuation audit builds this additional file. For existing code using `distinguish` or `distinguish_correct`, both names still work. The public library build includes `Bookmark.Soundness`, `Continuation.Handoff`, `Dense.Criterion` and `Board.ThreeMoves` with their dependencies. The bookmark, continuation and dense-recognition experiments also have their own check scripts.
