# Dido’s bookmark receiver

**H at report four selects the opening with the log bound already in the handoff.**
Join Eve’s rooted 3/2 walk at a witnessed halving and name it. Hear G–H–H
and select that closing by a second occurrence name. This record fits both
move 10 (arrival 11), where the opening wins, and move 41 (arrival 42), where
the closing wins. Even the exact log span is the same on both plays. Their
next reports are H and G respectively. [Paper, §12](../papers/there-and-back-again/THERE-AND-BACK-AGAIN.md#12-later-news-about-an-earlier-error) · [Worked comparison](../DAY-ERROR-COMPARISON.md#a-fourth-report-decides-an-earlier-pair)

## What crosses the handoff

Dido receives consecutive, truthful halving reports on the same walk. G takes one move and
multiplies the position by 3/4. H takes two and multiplies it by 9/8. If the
opening was `x` and the running factor is `a`, each closing satisfies
`1 ≤ a*x < 3/2`. Dido intersects the resulting bounds on the same `x`.
At selection she freezes `b = a`. The saved record contains both opaque
names, `a`, the two opening bounds, `b`, and two integers `k,d` encoding the
log cell `[k/d, (k+1)/d)`. For `r = max(b, 1/b)`, Dido tests `2^p ≤ r^q` at
each midpoint `p/q`, eight times at selection and once per subsequent report.
When the half-open spans separate, she returns the larger coordinate’s name if
the log span exceeds the native span, and the smaller coordinate’s name in
the reverse case. Otherwise she waits. The verifier knows the root tick and
scores the actual arrivals using `D(x) = log₂(x) − (x − 1)`. [Receiver](Receiver.v) · [Rooted compatibility](Soundness.v#L10)

Here `b = 243/256`, so the opening is larger in coordinate and the native
span is `13x/256`. The fourth report lowers the upper edge for `x` from
`3/2` to `1024/729`. The native span is now strictly below `52/729 < 19/256`,
the saved log lower edge. The excess of log span over native span is exactly
the opening’s advantage in Day error. [Frozen-log control](Trace.v#L25)

## Clean build and sample run

Use Rocq 9.3.0, Stdlib 9.2.0 and OCaml 5.5.2. This run used Homebrew
`rocq` 9.3.0_1. For opam, `opam switch create landfall-bookmarks --packages="$(cat rocq/toolchain)"`
sets the same pins. With those tools on `PATH`, run this from the repository root.

```sh
sh rocq/check.sh
```

The script builds in a fresh directory, prints theorem assumptions, runs
`rocq check`, extracts and compiles the receiver, then runs two processes.
The successor reads the text handoff and receives H. The binary, handoff and
generated OCaml sources are available in `rocq/_build/`. [Build and test commands](check.sh)

```text
G H H | x [4/3, 3/2) | log [19/256, 5/64) | undecided
H (saved log) | x [4/3, 1024/729) | log [19/256, 5/64) | opening
H (one more split) | x [4/3, 1024/729) | log [19/256, 39/512) | opening
```

## Claims and counterparts

| Claim | Rocq | Lean |
| --- | --- | --- |
| Genuine reports enclose the original opening | [`next_report`, `report_step`, `opening_enclosure`](Rooted.v) | [`public_report`, `opening_spec`](../formal/Arithmetic/HalvingBookmarks.lean#L183) |
| Each log cell contains the true log span | [`power_cut_spec`, `grid_enclosure`](LogBounds.v) | [`above_iff`, `logCell_spec`](../formal/Arithmetic/Bookmarks/Enclosures.lean#L7) |
| Every definite handle wins strictly on every compatible play | [`record_enclosure`, `verdict_sound`, `named_order`](Soundness.v#L87) | [`pair_record`, `verdict_sound`](../formal/Arithmetic/HalvingBookmarks.lean#L317) |
| Ambiguous handoff, opposite winners, fourth report with either log cell | [`worked_handoff`, `opposite_histories`, `fourth_report`, `fourth_with_saved_log`](Trace.v) | [`worked_handoff`, `opposite_histories`, `fourth_report_with_saved_log`](../formal/Arithmetic/BookmarkTrace.lean#L20) |
| Eventual decision for every distinct witnessed pair | Finite-prefix soundness here | [`verdict_eventually`, `compare_bookmarks`](../formal/Arithmetic/HalvingBookmarks.lean#L357) |

Rocq waits when `b = 1`, so each definite branch has a strictly positive
native-span coefficient. Lean remains the paper’s principal formalization.
The comparison uses synchronized main at [`5afe42b3e3a7618b1d34fb5711887fe26a8648e8`](https://github.com/Protonk/landfall/commit/5afe42b3e3a7618b1d34fb5711887fe26a8648e8).

**Kernel and execution.** `Print Assumptions` reports the rational opening
invariant and the two executable handoff equalities closed under the global
context. The real-log results depend on
`ClassicalDedekindReals.sig_not_dec`, `ClassicalDedekindReals.sig_forall_dec`,
`FunctionalExtensionality.functional_extensionality_dep`, and
`Classical_Prop.classic`. The caller binds distinct names to the chosen
occurrences. The OCaml run tests
extraction, the compiler/runtime, and the driver’s text round trip and handle
identity on this example. Their correspondence to Rocq is outside the kernel
proof. [Assumption audit](Audit.v) · [Extraction](Extract.v) · [Driver](driver.ml)

The next episode passes this record from Lean to Rocq and proves the exact
cost of the continued-fraction handoff in §8.3. [Continuation handoff and clean check](continuation/README.md)

The single-move test in §10 asks which checked starts force a committed reading to be the logarithm. [Dense recognition and clean check](dense/README.md)
