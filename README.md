# Landfall

Alice sees only two turned marks from one run, at depths one and six. From the departure interval $[1/2,3/2)$, six left choices give address 0. From $[0,1)$, one right and five left choices give address 32. The paths enter exactly the same two marked edges, but the addresses are relative to their departures. The logarithm’s input $x=1+j/64$ is $1$ on the first run and $3/2$ on the second. [Equality of the turned marks](formal/Arithmetic/Suffix.lean#L80)

At $1$ her affine approximation $x-1$ is already exact. At $3/2$ it falls short of $\log_2 x$ by $\log_2(3/2)-1/2$. Alice must give the same correction on both runs. The sharp worst-case error is $\tfrac14\log_2(9/8)$. Only the midpoint of the two required corrections, $+\tfrac14\log_2(9/8)$, attains that bound on the shared observation. **With only those two marks, Alice has to move on the run where she was already right.** The same bound holds at every known depth $n\ge2$ across all real horizontal departure offsets. [Sharp worst-case error](formal/Arithmetic/SuffixResidual.lean#L116) · [Forced correction at the origin](formal/Arithmetic/SuffixResidual.lean#L123)

What could Alice have remembered? One bit from the departure tile, the parity of $\lfloor2a\rfloor$ for horizontal offset $a$, restores the full address and its exact correction. In a separate six-bit experiment Alice adds charges to a write-only total. Each charge can use the tick, residue modulo three, held quotient bit and incoming bit. With the quotient held on ticks three and five, the sharp worst-case error for one table on all 64 addresses is $\tfrac14\log_2(781/760)$. [Departure bit and exact correction](formal/Arithmetic/SuffixResidual.lean#L128) · [Six-bit register](AUDIT-HANDOFF.md#the-six-bit-register-at-the-origin)

The chase asks whether the computations that let Alice catch Eve could force the exponential curve. Its geometric model comes from Dido’s isoperimetric equality. In the first pass Dido retains Alice’s reading before Eve supplies the next bit, and on an incoming 1 she measures to Alice’s updated reading. The receiver gets the measured difference and its promised pulse horizon. If Dido reverses a piece and passes the record of reversing that very piece, the receiver can certify a zero sum modulo one before reading either wire. [Published *Landfall*](https://adampunk.com/documents/landfall.pdf) · [Dido’s endpoints](AUDIT-HANDOFF.md#who-supplies-the-mark-at-the-splice) · [Dido’s reversal record](AUDIT-HANDOFF.md#dido-reverses-the-piece-from-run-b) · [Manuscripts and paper arguments](LANDFALL-LEAN-PLAN.md)

At an announced precision, Dido can use an older numerical mark. Alice issues an advance, Dido adds it to the mark held, and only then does Dido choose an identified earlier mark she retained on the same run. An affine logarithm of a powered input gives the correct word for every such difference despite a nonzero placement error. [Measuring from retained marks](RETAINED-MARKS.md)

At a known root, a ticket carries a run identifier and the verdict on whether the child choices at depths one and six agree. Matching the tickets and their weights preserves the event’s probability through the turn. Reporting each bit separately admits probabilities one and zero. [The ticket](formal/Arithmetic/TurnedMarks.lean#L52)

In the clock-report experiment a peg is a stored grid shift. On the 256-cell grid, calibrating on runs $B$ and $A$ earns pegs 124 and 123. Three designated-pulse probabilities at those pegs determine the joint law of the last two bits. For an arbitrary cell law, report one designated pulse probability at a time under the same starting law. The 255 settings using initial pegs 0 through 127 suffice. Any fixed family for this interface needs at least 128 pegs. At one fixed peg the joint distribution of full eight-bit words already determines the law. [Calibrations](formal/Arithmetic/ClockReports.lean) · [Half-grid reconstruction](formal/Arithmetic/HalfGrid.lean) · [Omitted-pair witnesses](formal/Arithmetic/PegWitness.lean)

Before Eve draws, two procedures show Alice the same turned edge, sixteen attainable suffixes and four individually fair choices. When the first of those four choices is left, the probability that the second is also left is $1/2$ under independent choices and $3/4$ under the copy-or-fresh rule. Folded cell one requires four left choices followed by the fixed right child, so its probability is $1/16$ or $3/32$, respectively. After the draw the two marks from that run determine whether it reached cell one. Which rule governs Eve’s next draw remains open. [Fresh-draw experiment](LANDFALL-LEAN-PLAN.md#before-eve-draws) · [Open question](OPEN-QUESTIONS.md#the-rule-for-eves-fresh-draw)

At the two height-one departures, every marked layer at depth one and below agrees, including the neighbours outside $J=[1/2,1)$. The parent attachment differs. The stipulated logarithmic law gives different conditional shares on $J$. Carrying the second ideal root point through the turn lets the receiver compute each normalized weight from the actual turned endpoints. Equality for finite events then follows by summation. Separately, translation and the turn admit no common invariant probability on the real projective boundary or on an observer space with the required equivariant endpoint. No chase rule here produces such a probability. [Marked layers and attachment](formal/Arithmetic/MarkedLayers.lean#L67) · [Covariant weights](formal/Arithmetic/RootedTurn.lean#L120) · [Boundary obstruction](formal/Arithmetic/BoundaryLaw.lean#L106)

What a release buys depends on its catalogue, promise and later test. One promised pulse at layer one loses distinctions that two recover. At layer two, the two-entry source collides at two pulses and separates at five. A new two-pulse installation passes the first native sum pulse on every mixture through three pieces. On the unrestricted source, two merged prefixes defeat every table on the same machine. The next operational question is which of these later tests a successful chase must meet. [Release controls](formal/Arithmetic/CatalogueControls.lean) · [Audit response and verification](audits/ASTRA-LOOPBACK-RESPONSE.md) · [Resume the chase](CHASE-HANDOFF.md)

A release process has an installation with the same real outputs and coordinate-consistent readings on all finite native dyadics. In the separate partition experiment, an optimal logarithmic fit puts the same positive bias at every covered vertex. Subtracting its first fitted reading recovers the timed phases $k/N$. Requiring exact **raw** endpoints changes the minimax problem. For three cells the unique optimal partition has two equal, smaller boundary ratios and a larger interior ratio. The increasing clock $2(x-1)-\log_2 x$ has the same unsigned fitting tolerances as the logarithm. Which readings may Dido retain and use to place the marks? [Fitted readings and controls](audits/ROOTED-CLOCK-REPAIR.md) · [Chase handoff](CHASE-HANDOFF.md#where-dido-needs-a-timed-mark)

Which rotations can Dido actually reach before Eve scores? Eighths and twelfths compose to give every twenty-fourth. After the inserted motion, unrestricted forward replays of the midpoint-fit `01` piece have dense endpoints but never land on the held peg. If the experiment grants continuous traversal and scores contact along the path, one replay crosses it. The grid theorems and the bounded replay calculation give separate accounts of resolution, travel and crossing. [Attainable rotations and bounded replay](COUNTING-EXTRACT.md)

Where could the logarithm come from, if no one supplies it? On the midpoint-fit `01` record the root-tied three-pulse release test also accepts the table with every charge zero. In a proposed test Eve repeatedly multiplies by a fixed $1\le m<2$ and halves whenever the product is at least two. If one rooted reading in $[0,1]$ has equal lifted strides at every tick, counting each halving as a turn forces the reading to be logarithmic wherever Eve stands. For rational $1<m<2$, monotonicity extends the conclusion to $[1,2)$. A different test assigns a lifted phase to every dyadic grid mark at every depth. Assigning $j/2^n$ to $1+j/2^n$ forces a monotone reading to be $x-1$. Which ticks and readings does the chase actually score? [Counted halvings and equal strides](CARRY-CLOCK.md) · [Integration review](audits/astra-benford-integration/README.md) · [Owner question](OPEN-QUESTIONS.md#does-eves-scored-motion-multiply)

With permission to replay one fixed midpoint-fit cursor at Eve’s arrivals, a receiver can decide the first two strides from rational registers. Two installations with identical gate releases give opposite answers. Sending only lifted cells at depth $p$ gives an error of at most $2^{-p}$ in the window’s stride standard deviation. [Encounter and finite guarantee](CARRY-CLOCK.md#scoring-a-replayed-cursor) · [Permission at a silent gate](OPEN-QUESTIONS.md#may-dido-report-the-cursor-at-a-silent-gate)

What can a receiver keep from counted halvings? On the walk by $3/2$, record at each of ticks 1 to 12 whether Eve halved. The strides that fit this record are exactly $[7/12,3/5)$. The report with the least worst-case error is the midpoint $71/120$. As one reduced fraction $u/v$ it returns both ends as $(u-1)/v$ and $(u+1)/v$. A receiver given only that fraction and the tick 12 reaches at tick 17 the cell that the whole record through tick 17 gives. The same holds for every pair of fractions $a/b<c/d$ with $bc-ad=1$ and every tick below $b+d$. After a continued-fraction prefix the best report on the value is the midpoint of the prefix’s two end values, while the tail’s best report is sent to their mediant. The mediant returns the cell too, and under the carry-clock test it is the safer figure to enter. [When the best approximation is also a record](OPTIMAL-RECOVERY.md) · [Which loss scores a figure](OPEN-QUESTIONS.md#which-loss-scores-a-figure-for-the-stride)

## Reproduce the Lean passes

Use a fresh checkout of the revision being audited, with Git and Elan on the path. Run these commands in order from the repository root. Let the build finish successfully before inspecting or replaying its output. The project pins Lean `4.33.1` and mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Lake reads the committed dependency manifest. [Toolchain](formal/lean-toolchain) · [Manifest](formal/lake-manifest.json) · [Contributor guide](AGENTS.md)

```sh
cd formal
lake exe cache get Mathlib.Analysis.SpecialFunctions.Log.Base Mathlib.Tactic.Positivity Mathlib.NumberTheory.Real.Irrational Mathlib.Order.PiLex Mathlib.SetTheory.Ordinal.Arithmetic Mathlib.MeasureTheory.Measure.Dirac Mathlib.MeasureTheory.Constructions.BorelSpace.Real Mathlib.Topology.Instances.AddCircle.Real Mathlib.Data.PNat.Prime Mathlib.Topology.Algebra.Group.SubmonoidClosure Mathlib.Topology.Instances.AddCircle.DenseSubgroup
lake build
lake env lean Audit.lean
lake env leanchecker -v Arithmetic
```

On the repair checkout, the default replay hit a file-read error. The same command completed in a single invocation with `LEAN_NUM_THREADS=3` and a shell soft open-file limit of 16384. The response identifies the affected file and the coverage of the successful run. [Replay record](audits/ASTRA-LOOPBACK-RESPONSE.md#verification)

At the first mathematical checkpoint (`042b9b6`) the two inventory lists each had 339 names, with four names missing their counterpart. Fable independently reproduced the first-pass closeout at `84f3432` from a fresh clone. That revision’s selected inventory had **341 paired declarations**. The reported axioms across them were `propext`, `Classical.choice`, and `Quot.sound`. The kernel replay covered all 33 project modules including the import root, using mathlib’s compiled artifacts from the pinned cache. The inventory includes selected public results and controls. [First mathematical checkpoint](https://github.com/Protonk/landfall/commit/042b9b62d5af5fcdc65f3825f8f511c00e71c1b9) · [Audited inventory](https://github.com/Protonk/landfall/blob/84f343248a72fe15abfb8ff5543bc05b46b855a5/formal/Audit.lean) · [Independent reproduction and appendices](https://github.com/Protonk/landfall/blob/6f5ffc8dfb0d8b630261f77c92d752621b2a1a34/audits/FABLE-FIRST-PASS.md#1-reproduction) · [Current inventory](formal/Audit.lean)

The installment on the turned frame had 365 paired entries and 35 project modules. The two-departure installment had 388 and 36, and the arbitrary-offset result had 424 and 38. The registered-peg installment had 455 and 40. The second pass closed at `8632cdb` with **506 paired declarations and 43 project modules**, including the import root. Use the script below from `formal/` to compare the two name sets. [Turned frame at 9ca632d](https://github.com/Protonk/landfall/commit/9ca632ddf662fb6c374dc2a5280e59242d86ba0d) · [Two departures at 2d15613](https://github.com/Protonk/landfall/commit/2d1561321f3ae461f6f96826757bf282d3707918) · [Arbitrary offsets at f2861af](https://github.com/Protonk/landfall/commit/f2861af1857fd51a1a5600cf25dd11453eef1081) · [Registered pegs at 2289eca](https://github.com/Protonk/landfall/commit/2289ecaec4583658ac572093d9ead753df6e9ea7) · [Second mathematical checkpoint](https://github.com/Protonk/landfall/commit/8632cdbdfbe826462afb86b75c9d43ddf461c8d7) · [Current inventory](formal/Audit.lean) · [Project imports](formal/Arithmetic.lean)

A later pass gave the Lean files and identifiers literal names. For every constant declared in the 43 modules, the type and, for a definition, the value were serialized without binder names before and after that pass. Applying the rename table to the first dump reproduced the second for all 2125 constants, so the counts stay at 506 and 43 and every audited statement is unchanged up to renaming. This is a recorded comparison of the two builds. A link pinned to an earlier revision shows the names that revision used. [Renaming pass and its full rename table at 3d3e661](https://github.com/Protonk/landfall/commit/3d3e661027e76346739c3d968053b33743d486bf) · [Tree before the pass](https://github.com/Protonk/landfall/tree/32a7d1c0ab4d697c61303b50306b626f4309e1c0/formal)

The investigation of one logarithmic rule at two departures reached **537 paired declarations and 44 project modules** at `0132b46`. The reuse and exact-ratio experiments reached 573 pairs and 46 modules at `64b709a`. The source-catalogue checkpoint reached **591 paired declarations and 47 project modules**, including the import root. [Measured lengths and conditional shares](AUDIT-HANDOFF.md#measuring-at-two-departures) · [Reuse experiments](AUDIT-HANDOFF.md#reuse-of-the-two-releases) · [What a promised word identifies](AUDIT-HANDOFF.md#what-the-promised-word-identifies-in-a-known-catalogue) · [Two doubts about applying these results to the chase](ABYSSAL-DOUBTS.md)

The loopback repair adds **59 named pairs** to the 591 at the audited baseline, for **650 paired declarations and 51 project modules** including the import-only root. The earlier 46 implementation files and their import graph are identical to the baseline. The response records the added names, actual axiom reports, fresh build and kernel coverage. Fable’s pinned files remain separate from this inventory. [Response and name comparison](audits/ASTRA-LOOPBACK-RESPONSE.md#verification) · [Historical audit](audits/FABLE-LOOPBACK.md)

The rooted-clock checkpoint has **726 paired declarations and 59 project modules** including the import-only root. Its eight new modules add 76 audited theorems. The verification record compares the names, signatures and axiom reports with `d942242` and identifies the kernel coverage. [Evidence and reproduction](audits/ROOTED-CLOCK-REPAIR.md#verification)

At the rotation-grid checkpoint the maintained inventory reached **749 paired declarations and 60 project modules**, including the import root. That integration added 20 theorems and three definitions. The bounded orbit calculation and issued-piece replay have their own reproduction commands. [Grid audit and replay coverage](AUDIT-HANDOFF.md#rational-rotation-grids) · [Counting experiment](COUNTING-EXTRACT.md#provenance-and-reproduction)

The carry-clock integration brings the maintained inventory to **794 paired declarations and 61 project modules**, including the import root. It adds 39 theorems and six definitions in one new module, and two mathlib files to the cache list above. The exact walk trace and the twelve-module scratch build have their own commands. [Audit coverage](AUDIT-HANDOFF.md#counted-halvings-and-equal-strides) · [Account and reproduction](CARRY-CLOCK.md#reproduce) · [Branch merge handoff](audits/BENFORD-MERGE-HANDOFF.md)

The stride-report experiment brings the maintained inventory to **801 paired declarations and 62 project modules**. `Arithmetic.StrideVariance` adds two definitions and five theorems. The register decoder and the original release-only obstruction have a separate scratch replay. [Verification record](AUDIT-HANDOFF.md#stride-reports-from-the-replayed-cursor) · [Experiment commands](CARRY-CLOCK.md#reproduce)

The retained-mark contribution brings the inventory to **813 paired declarations and 63 project modules**. After the build, run the finite encounters and the independent dyadic grid comparison from `formal/` with the command below. [Coverage and disposition](AUDIT-HANDOFF.md#fixed-precision-retained-marks)

```sh
lake env lean -DwarningAsError=true --run ../experiments/retained-reading/Examples.lean
```

The optimal-recovery experiment brings the inventory to **899 paired declarations and 65 project modules**. `Arithmetic.MinimaxReport` adds three definitions and 24 theorems. `Arithmetic.CellMidpoint` adds ten definitions and 49 theorems. The integer decoder and its reduction to lowest terms report no axioms, and the other 84 additions report `propext`, `Classical.choice` and `Quot.sound`. After the build, run the hand-over trace and the independent exact sweeps from `formal/`. [Coverage and verification](AUDIT-HANDOFF.md#an-optimal-report-that-the-next-receiver-can-decode) · [Account](OPTIMAL-RECOVERY.md)

```sh
lake env lean -DwarningAsError=true --run ../experiments/optimal-recovery/Handoff.lean
python3 -B ../experiments/optimal-recovery/sweep.py
python3 -B ../experiments/optimal-recovery/tail_and_value.py
```

To compare the two inventory lists in `Audit.lean`, run from `formal/`.

```sh
python3 - <<'PY'
from pathlib import Path

lines = Path("Audit.lean").read_text().splitlines()

def names(directive):
    return [line.split()[-1] for line in lines if line.startswith(directive + " ")]

checks = names("#check")
reports = names("#print axioms")
assert len(checks) == len(set(checks))
assert len(reports) == len(set(reports))
assert set(checks) == set(reports)
print(f"{len(checks)} paired declarations")
PY
```
