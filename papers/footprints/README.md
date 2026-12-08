# Rounded-lap manuscript

The title is open. The reader gets a complete lap as seven sorted slips, reconstructs the travel order, then uses the same slips to label a point between keys. An earlier form of the inquiry appeared as *Landfall*. [Manuscript](footprints.md) · [Reading copy (PDF)](footprints.pdf) · [Seven slips in Lean](../../clients/footprints/SevenSlips.lean) · [Seven slips in Rocq](../../clients/footprints/SevenSlips.v) · [Earlier *Landfall*, §0](https://github.com/Protonk/SlideRule/blob/f484071d8f1e3323ba36beec2e19222b0e84bef8/landfall/LANDFALL.md?plain=1#L34-L49)

The branch starts at the fetched `origin/main` revision `589d0cb1f9a63b54326c377f399b4ef9d692f7e4`. [Base commit](https://github.com/Protonk/landfall/commit/589d0cb1f9a63b54326c377f399b4ef9d692f7e4) · [New library result and client](https://github.com/Protonk/landfall/commit/78e0d95719809632b9642088a63710c385e1717f)

## Cast and proofs

**Alice** reads the fixed native grid. At $5/4$ there are four of its sixteen notches strictly below the label. Her reading is $1/4$. Hand the same label to Dido and only two of the seven departures count. [Worked comparison](footprints.md#keep-the-slips-let-eve-walk-exactly) · [Lean two readings](../../clients/footprints/SevenSlips.lean#L57) · [Rocq two readings](../../clients/footprints/SevenSlips.v#L32)

**Eve** starts the fourth move at $27/16$ on both walks. The shared rational move wraps to $81/64$, whose stored sixteenths key is 20. The Rocq client checks these landings and the two credited payments with the same departure and slips. [Shared Rocq move](../../rocq/Rooted.v#L8) · [Rocq fourth move](../../clients/footprints/SevenSlips.v#L42)

**Dido** receives distinct departure slips from a complete lap. The verifier establishes completeness. Given a starting slip she finds each successor by rank and wrap count. At $5/4$ she counts two of seven, giving $2/7$. Replaying the fourth move exactly on this ruler changes its payment from $4/7$ to $5/7$. Lean proves the lifted rotation for any complete lap. Rocq checks the seven-key example and the missing-slip control. Uniform convergence over finer grids is proved in the manuscript. [Lean rank theorem](../../formal/Arithmetic/NativeRank.lean#L27) · [Rocq finite decoder](../../clients/footprints/SevenSlips.v#L22) · [Limit argument](footprints.md#put-a-mark-where-eve-has-never-stood)

## Build the reading copy

From the repository root, with Pandoc on PATH and the Python package `typst` installed, run

~~~sh
python3 papers/footprints/build_paper.py
~~~

The builder takes the Markdown beside it and writes the PDF there. The reading copy uses Pandoc 3.12.1, `typst==0.15.2` and Typst's bundled fonts. To reproduce the standalone check, give an empty directory just the two inputs.

~~~sh
copy=$(mktemp -d)
cp papers/footprints/footprints.md papers/footprints/build_paper.py "$copy/"
(cd "$copy" && python3 build_paper.py)
cmp "$copy/footprints.pdf" papers/footprints/footprints.pdf
~~~

The isolated build on this branch also ran with macOS denying reads of the original checkout and denying network access. The resulting four-page PDF matched the checked-in reading copy byte for byte.

## What the proofs establish

| Evidence | Inputs and conclusion |
| --- | --- |
| New Lean theorem | Supply a finite set of native keys, a proof that its image under the rounded step is that set, and a member. The rank of its successor plus the seam credit equals its rank plus the number of wraps. Finite image equality gives injectivity. Comparing the two branches then gives the displacement. The statement also applies to a union of cycles. [Lifted rotation](../../formal/Arithmetic/NativeRank.lean#L27) |
| New counting bridge | Closure makes the set of arrivals the set of departures. The older counter counts arrivals with multiplicity. To equate it to the count of distinct slips below a rational cut, supply closure and distinct departures at times zero through $p-1$. [Image of a closed walk](../../formal/Arithmetic/NativeRank.lean#L45) · [Arrival count on a lap](../../formal/Arithmetic/NativeRank.lean#L74) |
| Existing Lean work | Integer division implements the projection. The grid bounds each rounding ratio. On a positive closed walk, cancellation gives the bound for $(3/2)^p/2^c$, including when the walk repeats a shorter lap. The library also evaluates the original seven moves and two cut counts. [Rounded step](../../formal/Arithmetic/NativeCycle.lean#L39) · [Ratio bound](../../formal/Arithmetic/NativeCycle.lean#L54) · [Product bound](../../formal/Arithmetic/NativeCycle.lean#L140) · [Seven moves](../../formal/Arithmetic/NativeCycle.lean#L202) |
| Rocq client | On the sixteenths grid, count wraps by comparison with 22 and recover the seven successors. Compare them to the shared exact move rounded down. The same client checks the missing slip, both readings at $5/4$ and both payments on move four. [Finite checks](../../clients/footprints/SevenSlips.v#L18) |
| Paper proof | Pair the exact and rounded landings to bound the payment at every exact departure. Distinct landing cells give the strict product bound by 2. The grid-dependent bound forces periods past every fixed bound. Bracketing between finitely many exact landmarks gives uniform convergence on the entire interval, for every choice of complete laps. [Exact moves](footprints.md#what-can-an-exact-move-pick-up) · [Uniform limit](footprints.md#put-a-mark-where-eve-has-never-stood) |

In the client, the verifier checks that the unordered seven-key set is complete. The reader has the sorted row and the named start. She counts wrapping departures, adds that count to the current rank modulo seven, and looks up the next key. Lean proves this procedure agrees with the rounded step at every slip. [Decoder and route](../../clients/footprints/SevenSlips.lean#L23)

## Reader and theorem review

A first Sol reading led to moving Eve's rule ahead of the opening question and writing out the landmark inequalities. A fresh Sol reader then stopped at each question before seeing its answer. Matching the four wrapped departures to the first four landing slots gave the route $16,24,18,27,20,30,22,16$. The reader identified $80/64$ as the slip changing the fourth payment from $4/7$ to $5/7$. Before reading the ending, the reader placed $\sqrt2$ at $4/7$ and explained how monotonicity traps its reading between two controlled landmark readings.

An independent Astra reviewer tested the completeness hypothesis on the whole grid $8,\ldots,15$. All successors stay on the grid, but 12 and 13 both land at 9. There are five wraps, while 8 lands at 12, of rank four. The reviewer traced the image-equality hypothesis through injectivity to the lifted identity and checked that the decoder computes its advance from the slips. The client also checks a transient with different arrival and departure counts and a twice-traversed lap with four arrivals below $5/4$ on just two distinct slips. [Client controls](../../clients/footprints/SevenSlips.lean#L50)

## Reproduce the proof checks

Use the repository's pinned Lean and Rocq tools. The shared command compiles and kernel-checks both seven-slip clients. The Rocq example imports the exact three-halves move from the bookmark library and floors its result for the stored comparison. The declaration audit reports the Lean library statements and their axioms. [Rocq client](../../clients/footprints/SevenSlips.v) · [Toolchain setup](../../README.md#reproduce-the-lean-passes)

~~~sh
sh clients/check.sh
(cd formal && lake build Arithmetic)
(cd formal && lake env lean Audit.lean)
(cd formal && lake env leanchecker -v Arithmetic.NativeRank)
~~~

All four commands passed. The declaration audit lists only Lean's standard axioms of propositional extensionality, classical choice and quotient soundness for the rotation theorem and counting bridge.
