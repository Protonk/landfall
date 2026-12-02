# From released differences and fitted readings to a rooted clock

The baseline is `d94224249f10af92d49d13778e1980f44af4ec8f`. The first commit on this branch, `32848d9`, preserves all five temporary review files byte for byte. I ran the four Lean files and the exact Python control against that baseline before editing the library or its exposition. The Python control reconstructed all 256 point masses and checked all 128 omitted-pair witnesses. These files remain historical, outside the library and kernel replay. [Preserved files](rooted-clock-d942242) · [Operational handoff](../CHASE-HANDOFF.md)

To reproduce that review, use the baseline formal tree with the preserved directory available at the indicated relative path. From `formal/` run

```sh
lake env lean ../audits/rooted-clock-d942242/Anchor.lean
lake env lean ../audits/rooted-clock-d942242/Clocks.lean
lake env lean ../audits/rooted-clock-d942242/Endpoints.lean
lake env lean ../audits/rooted-clock-d942242/HalfGrid.lean
python3 ../audits/rooted-clock-d942242/grid_rank.py
```

## A coordinate-consistent installation for the release interface

Install $w^\circ$ before play, keeping each charge on an incoming `1` and setting all charges on `0` to zero. For **every** machine, gate and input, the original and new processes send exactly the same optional pair of real length and horizon. The gate and machine determine whether and when a release occurs. On its releasing `1` the length is the affine spacing plus that transition’s charge. Thus soundness is equivalent for every source predicate, including on sources with earlier releases. [Release calculation](../formal/Arithmetic/Release.lean#L60) · [Installation and equivalence](../formal/Arithmetic/CoordinateReading.lean)

For a prefix $p$, appending `0` changes the lifted estimate by exactly its reachable `0` charge. At a common depth the native mark determines the address and the address determines the word. Padding the shorter name to that depth therefore characterizes all collisions. A lifted reading factors through the finite native coordinates exactly when every reachable `0` charge vanishes. For phases modulo one the corresponding condition is that every such charge is an integer. The new table supplies an evaluation on represented dyadics. The proof of independence of the naming word is distinct from the operation of obtaining a word from an exact real. Finite names lie in $[1,2)$, and a continuous increasing extension with a prescribed value at 2 requires further hypotheses. [Coordinate and phase criteria](../formal/Arithmetic/CoordinateReading.lean)

A release-preserving change of installation can move Dido’s actual knots. In the original `01` witness the records $(0,3/8)$ and $(1/2,7/8)$ give the same output. Even after imposing zero-padding consistency, the layer-one gate cannot observe a change to the first `1` charge. Adding $1/4$ there moves the `11` endpoints from $(1/2,5/8)$ to $(3/4,7/8)$ with identical releases. No reference shift common to all histories accounts for a move affecting just one initial branch. Two further checked controls exhibit a loss of exact `ReadingPair.Accurate` and of the sharp two-tick four-probe fit after installing $w^\circ$. [Preserved tie witness](rooted-clock-d942242/Endpoints.lean) · [Unarmed gate and moved tie](../formal/Arithmetic/CoordinateReading.lean) · [Accuracy and fit controls](../formal/Arithmetic/ReadingControls.lean)

## Vertex phases measured from an optimal fit

Keep the original partition objective, its freely supplied cell index and independent real row and column charges. In a cell the score has zero four-point discrepancy. When the target discrepancy equals $4\tau$, every attaining fit must exhaust all four error bounds. In the convention **fitted minus target**, the errors are $+\tau$ at `00,11` and $-\tau$ at `01,10`. In a geometric optimum the discrepancy, hence $\tau$, is the same in every cell. With $\alpha+\beta=1$, the two diagonal labels are both cell endpoints. Every vertex reading, including either copy of a shared vertex, is therefore $A(x_k)=\log_2 x_k+\tau$. When $\alpha+\beta<1$ every label lies strictly below the right endpoint. [Original optimum](../formal/Arithmetic/Partition.lean#L105) · [Saturation and endpoint coverage](../formal/Arithmetic/FittedMarks.lean)

An observer who retains the actual $A(1)$ can subtract it from each actual vertex reading. Lean proves $A(x_k)-A(1)=\log_2 x_k=k/N$ for all vertices of every optimal fit under endpoint coverage. The observer performs subtraction. The logarithm occurs in the target and in the correctness statement. For midpoint probes the reanchored endpoint errors are zero and the midpoint errors are $-2\tau$. On paper, placing the resulting phases at times $k/N$ gives the regular inscribed polygon on the rooted counterclockwise unit circle for $N\ge3$. The permissions to retain and subtract the reference before a mark binds, the hypothesis of a sharp fit, and its implementation by a legal streaming history are still operational premises. The finite theorem places specified vertices and leaves the interpolation open. [Relative readings](../formal/Arithmetic/FittedMarks.lean) · [Chase handoff](../CHASE-HANDOFF.md#where-dido-needs-a-timed-mark)

## A different minimax theorem for raw anchors

For midpoint probes, require common vertex readings and exact lifted endpoint values 0 and 1. Write $e_i=A(x_i)-\log_2 x_i$ and $\Delta_i=D(x_{i+1}/x_i)$ with $D(r)=\log_2((1+r)^2/(4r))$. One detail of the proposed derivation needed correction. The two midpoint labels share a coordinate, but a row-column table can give them different values. Additivity fixes the **average** of their two errors at $(e_i+e_{i+1}-\Delta_i)/2$. Row charges $(0,1)$ and column charges $(0,-1)$ already give midpoint scores $1,-1$ with both diagonal scores zero. For a single-valued midpoint fit the formula applies to each reading. [Mean identity and labelled counterexample](../formal/Arithmetic/AnchoredFit.lean)

For $N\ge2$ the least tolerance of a fixed partition is $\max_i\Delta_i/c_i$, with $c_i=3$ on the two boundary cells and $4$ on interior cells. A pinned endpoint contributes zero to the discrepancy bound. Conversely, give each internal vertex bias $+\tau$ and take the mean of the two fitted endpoint values at each midpoint. Actual row-column charges realize this choice and agree across cell boundaries. It attains the bound even under the additional requirement of equal midpoint readings. The general capacity formula also gives 2 for the sole cell when $N=1$. [Sharp fixed-partition formula and attaining tables](../formal/Arithmetic/AnchoredFit.lean)

For three cells there exists a unique triple $(b,i,\tau)$ with $1<b<i$, $D(b)=3\tau$, $D(i)=4\tau$ and $b^2i=2$. The checked existence proof applies the intermediate value theorem to $4D(b)-3D(2/b^2)$ between 1 and $\sqrt[3]2$. At this tolerance strict increase of $D$ caps the cell ratios by $(b,i,b)$. The product is already two, so every ratio must reach its cap. This yields both the minimum over all partitions and its unique partition. Every attaining fit on it has vertex phases $(0,\log_2 b+\tau,\log_2(bi)+\tau,1)$ and reads their successive means at the midpoints. These phases strictly increase. The first outer spacing exceeds the last by $2\tau$, so the rooted polygon has unequal outer arcs. [Existence, uniqueness and fitted phases](../formal/Arithmetic/ThreeCellClock.lean)

Bisection gives the illustrative values $\tau\approx0.00579095484$, $(1,b,bi,2)\approx(1,1.24569295,1.60553208,2)$ and internal phases approximately $0.32273946,0.68884245$. The exact rational competitor $(1,5/4,8/5,2)$ is also checked in this anchored model. Its outer and interior factors are $81/80$ and $3249/3200$. The comparison $(3249/3200)^3<(81/80)^4$ fits the interior within the outer tolerance. The geometric boundary ratio exceeds $5/4$, and so requires strictly greater tolerance. [Checked competitor](../formal/Arithmetic/ThreeCellClock.lean) · [Original review computation](rooted-clock-d942242/Anchor.lean)

## What identifies the target clock

On the closed binade, $L(x)=\log_2 x$ and $G(x)=2(x-1)-L(x)$ both increase from 0 to 1. Negating a charge table negates the signed fitting error when the target changes from $L$ to $G$. Every partition therefore has the same attainable absolute tolerances. Negation also transports the gluing and exact endpoint conditions, with the vertex biases negated. Reanchoring an optimal fit to $G$ gives $G(x_k)$ at the vertices. At $\sqrt2$ its phase is $2\sqrt2-5/2<1/2$. Thus identifying a unique target from unsigned optimization fails even though the minimizing vertices are fixed. [Reflection, anchoring and relative marks](../formal/Arithmetic/ClockIdentification.lean)

There is a conditional identifying theorem. Suppose a continuous $f$ has $f(1)=0$, $f(2)=1$, and agrees with $L$ in the **signed** quantity $2f(m)-f(a)-f(b)$ at the midpoint $m$ of every native dyadic cell $[a,b]$. Induction fixes $f$ on the dyadic grid, and continuity gives $f=L$ everywhere on $[1,2]$. Such an observation requires comparable readings at the two endpoints and their midpoint, with sign, on every refinement, and a reason their defects equal the logarithmic ones. Successful play has yet to supply that information. [Signed grid induction and continuous uniqueness](../formal/Arithmetic/ClockIdentification.lean)

## Which registered probabilities reconstruct the law

At remaining depth $\ell$, use initial peg numerators $0,\ldots,2^{\ell-1}-1$ and publish pulse $d-\ell+1$ on a fresh draw from the same depth-$d$ starting law. `registered_drop` implements this with one initial registration per draw. Opposite answers are complements and the total is known, so the selected marginals supply the original all-shift hypothesis. There are $2^d-1$ scalar settings and $2^{d-1}$ distinct starting pegs for $d\ge1$. The two calibrated pegs alone still admit sources with different three-bit ending probabilities. [Starting reports and reconstruction](../formal/Arithmetic/HalfGrid.lean) · [Two-calibration witness](../formal/Arithmetic/ClockReports.lean#L95)

For $N=2^d$, $d\ge2$, omit pegs $p,p+N/2$ and put $t=-p\bmod N$. Give equal weights to $(t,t-1+N/2)$ in one population and $(t-1,t+N/2)$ in the other. These are distinct laws, each on two distinct cells. Antipodal registered full words have equal tails, so every later pulse marginal agrees at every peg. The first pulse differs precisely at the omitted pair, where the adjacent shifted addresses cross zero or the half-turn. Hence a fixed family reconstructing arbitrary laws from separate marginals must meet every pair. At depth eight, 128 pegs are necessary and sufficient for this interface. The joint law of a whole word at one known peg already identifies the cell law. [General two-atom witnesses and cardinal bound](../formal/Arithmetic/PegWitness.lean) · [Whole-word control](../formal/Arithmetic/HalfGrid.lean)

## Verification

I used a fresh checkout of `e3fe492f7d06d16f94bbc86153c7bd482c91c042`, with nine clean dependency source checkouts at the manifest revisions and no pre-existing project or dependency build artifacts. The README cache command decompressed 2170 cached files. `lake build` completed all 2246 jobs. `lake env lean Audit.lean` and the README name-set check passed. One invocation of `lake env leanchecker -v Arithmetic` exited successfully with `LEAN_NUM_THREADS=3` and a soft open-file limit of 16384. Its 59 verbose names match the 58 implementation modules and the import-only `Arithmetic` root exactly, each once. The root has 52 direct imports. This replay uses the pinned mathlib artifacts. [README procedure](../README.md#reproduce-the-lean-passes) · [Import root](../formal/Arithmetic.lean) · [Inventory](../formal/Audit.lean)

By name there are 650 baseline pairs and 726 current pairs, 76 additions, zero removals and zero replacements. All 50 earlier implementation files, the earlier audit materials, and the original import lines are byte-identical. The old inventory is an exact prefix of the current one. Its complete 188094-byte output at the baseline, including every printed signature and axiom report, is an exact prefix of the fresh audit output. The SHA-256 digests of those two outputs are `969e497fce4b9ed6a5ea5e4a9c7b58b993fdb39120c48e52ffd9ebbdb4a6c2f7` and `c2c50aaf81a22cb4fcce042fbb590e61a103397f9a207531c9fb41af4f392d4b`, respectively. The review witnesses and the earlier loopback scratch checks also ran on the fresh tree, separately from the library audit.

| Axioms reported by Lean | Baseline | Added | Current |
| --- | ---: | ---: | ---: |
| `propext`, `Classical.choice`, `Quot.sound` | 592 | 76 | 668 |
| `propext`, `Quot.sound` | 30 | 0 | 30 |
| `propext` | 25 | 0 | 25 |
| None | 3 | 0 | 3 |

<details>
<summary>Added audit names by namespace</summary>

- `CoordinateReading` (14) — `same_releases`, `same_soundness`, `zero_step`, `zero_padding`, `same_mark_iff_padding`, `consistent_iff_padding`, `lifted_iff`, `phase_iff`, `consistent_installation`, `evaluate_dyadic`, `finite_mark_range`, `moveFirst_consistent`, `unarmed_initial`, `moved_tie`.
- `FittedMarks` (10) — `saturated`, `cell_errors`, `midpoint_loss`, `midpoint_discrepancy`, `diagonal_sample`, `uncovered_right`, `optimal_errors`, `vertex_readings`, `relative_vertices`, `relative_midpoints`.
- `ReadingControls` (2) — `accuracy_changes`, `probe_fit_changes`.
- `AnchoredFit` (10) — `midpoint_mean`, `midpoint_labels_can_differ`, `capacity_eq`, `necessary`, `tight_cell`, `attain`, `admits_iff`, `least_tolerance`, `placed_vertex`, `placed_midpoint`.
- `ThreeCellClock` (11) — `D_increasing`, `solution_exists`, `ratios`, `unique_partition`, `minimax`, `solution_unique`, `increasing_fitted_vertices`, `fitted_phases`, `every_optimal_reading`, `unequal_outer_arcs`, `rational_beats_geometric`.
- `ClockIdentification` (10) — `normalized`, `increasing`, `negated_error`, `negated_fit`, `same_partition_tolerances`, `reflected_anchors`, `reflected_vertices`, `halfway`, `signed_grid`, `signed_identifies`.
- `HalfGrid` (11) — `twice_half`, `upper_pack`, `opposite_answer`, `supplies_levels`, `reconstructs`, `first_designated`, `initial_registration`, `starting_reports_reconstruct`, `settings_count`, `distinct_pegs`, `complete_word_at_peg`.
- `PegWitness` (8) — `antipodal_tail`, `first_report`, `later_reports`, `omitted_pair`, `two_cell_laws`, `peg_lower_bound`, `different_laws`, `reconstruction_lower_bound`.

</details>
