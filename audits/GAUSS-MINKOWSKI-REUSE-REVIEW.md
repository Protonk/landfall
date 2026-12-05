# Reuse review of the Gauss–Minkowski branch

| | |
| --- | --- |
| Revision reviewed | [`73a519b`][c-head] on `Gauss-Minkowski`. `formal/` and `experiments/` are unchanged since `bc7829a`, the revision the author's handoff describes. |
| Reviewer | Claude Fable 5.2, one session, 2026-12-04 |
| Brief | Arrange encounters that fail or are awkward because of how the Lean is built or described, with reuse after the merge in mind. Report the headaches. Do not merge and do not fix. |
| What this branch gains from the review | This file, four artifacts under `audits/gauss-minkowski-reuse/`, and one section in `OPEN-QUESTIONS.md`. Nothing under `formal/` or `experiments/` changes, and the inventory stays at 982. |

**I found no false Lean statement and no false claim in the author's handoff.** The baseline reproduces from a fresh clone, and every figure in the handoff that I recomputed came out as written. Nothing below argues against the merge on correctness.

The findings are about building on the branch. Two are material for a reorganization, and four are smaller.

1. **The mediant reading cannot be imported without the chase.** `Arithmetic.SternBrocot` brings in 34 older project modules. Eight comparison theorems account for 29 of them. Facts about the reading are filed in the modules that first needed them, so its injectivity lives in the carry receiver.
2. **Continued-fraction digits appear in four forms that no theorem joins.** The theorems about a complete digit report take a hypothesis that nothing in the library ever concludes. They can be used today only by a caller who already knows the receiver's word.
3. `questionMark` is 0 below the unit interval and 1 above it, and the module named for the Stern–Brocot tree holds only the part of it over $[0,1]$.
4. The Lean receiver and the Python receiver are different machines. No test in the branch compares them. I ran one and they agree.
5. One definition has two names, and two project definitions called `cell` take the same argument.
6. Some records have drifted: one "external theorem" is now a consequence of the branch's own Lean, and the handoff's evidence links point at a branch that is not being merged.

Each finding says whether its support is a Lean check added here, a recorded run, or inspection of the source at the reviewed revision. The review recorded its four decisions in the owner questions at that revision. [Lean encounters](gauss-minkowski-reuse/Encounters.lean) · [Lean side of the receiver comparison](gauss-minkowski-reuse/Differential.lean) · [Python side](gauss-minkowski-reuse/compare_with_lean.py) · [Anchor check](gauss-minkowski-reuse/check_anchors.py) · [Author's handoff](GAUSS-MINKOWSKI-HANDOFF.md) · [Questions recorded with the review](https://github.com/Protonk/landfall/blob/7ec8889d5a9dfa91d464b24a78910e00523c17dc/OPEN-QUESTIONS.md#before-building-on-the-gaussminkowski-modules)

## What held

Fresh clone of `73a519b`, Lean 4.33.1, Python 3.9.6, macOS arm64. Dependency packages were copied from the working checkout, so the cold download path stays untested.

| Check | Observed |
| --- | --- |
| `lake exe cache get …`, `lake build` | Exit 0. No file downloaded. 2,256 jobs. |
| `lake env lean Audit.lean` | Exit 0, no `sorryAx`. 982 reports: 900 with `propext`, `Classical.choice`, `Quot.sound`; 39 with `propext`, `Quot.sound`; 25 with `propext`; 18 with none. Output is 283,031 bytes, SHA-256 `eecb7ac1ddf6ce8f9244bfb7960b8b78fdbf124ac23aeb850058a430df27aee8`. |
| README pairing script | 982 paired declarations. Every public declaration of the four new modules is listed except the structure `Cell`. |
| Kernel replay | Exit 0 for all 65 implementation modules, in three invocations of 22, 22 and 21 named modules with `LEAN_NUM_THREADS=3`. 45 to 49 s each, 5.6 to 6.6 GB peak. The import root holds only imports. The literal README command was not used. |
| The four new modules | Each elaborates alone with warnings as errors. None contains `sorry`, `axiom`, `native_decide`, `set_option` or `@[simp]`. The one attribute is `@[ext]` on `ChangeEvaluation.Action`. |
| Python suites | 70, 15 and 21 tests pass. |
| Integral | The depth-20 run gives $E=1{,}198{,}761$. The earlier review's independent cell sum at depth 26 gives $0.571613894029649\le I\le0.571613908930811$, inside the published bracket. 24 s. |
| Earlier review at `aed82f7` | The coarse streaming call that excluded the integral now returns a valid, wide interval. The accounts now state the endpoint convention, the difference between the orbit and the binade, and the domains and stationarity premise that its other three findings asked for. Its Lean witnesses still compile on this tree. |
| Merge with `main` at `b0d14e9` | Conflicts in exactly the four files the handoff names. A scratch tree keeping both sides of the two Lean files builds 2,257 jobs and pairs 994 declarations with the same three axioms. I did not replay it. |

Not re-run: the rendezvous, rotation and stride-report scratch replays, the depth-26 streaming run, and a cold cache download.

**Three rows of the table for the walk by $3/2$ are now checked in Lean.** The library proves no row of it. The review file derives the receiver's word at ticks 12, 41 and 53 from `read_of_cell`, forms the complete reports $(1,1,2)$, $(1,1,2,2)$ and $(1,1,2,2,3)$, and obtains from `evaluate_report` and `carry_enclosure` the totals $5/8$, $19/32$, $153/256$ and the strict enclosures $(19/32,5/8)$, $(19/32,153/256)$, $(305/512,153/256)$. These match the two published tables and the handoff. The tick conventions of `arrival`, `read` and the Python walk agree. [`table_rows`](gauss-minkowski-reuse/Encounters.lean#L83)

## 1. The mediant reading cannot be imported without the chase

**Encounter.** Import the cells, the reading and its conjugacy into a file that knows nothing about Alice and Eve.

**What happens.** `Arithmetic.SternBrocot` imports `Arithmetic.CarryClock` and `Arithmetic.DepartureMass`, and through them 34 project modules. What the construction itself uses from the older tree is `Reader.address`, `Reader.address_snoc` and `SquareCarry.address_lt`, which need five of the 34. The other 29 serve eight declarations out of 99: `timed_equality_iff`, `native_mark`, `fair_weight`, `rooted_weight`, `log_weight_mass`, `three_weights`, `equal_children_fail_carry_clock` and `questionMark_strides`. Support: inspection. [Imports][sb-imports]

**The reading's own facts are spread over three files in the order they were needed.**

- Strict monotonicity is `CarryCells.questionMark_strict`. Its proof uses `cover`, `width`, `cell_arc` and a private bound on cells. No carry enters it. `ChangeEvaluation.fraction_cell`, a statement about fractions and cells, reaches into the receiver's module for it. [`questionMark_strict`][cc-strict] · [Its use][ce-strict]
- That an irrational point has a non-dyadic reading is `CarryCells.qmf_not_dyadic`. It asks for a carry stream that its conclusion never mentions. The hypothesis is discharged by `floorBit_produces` in one line. Support: Lean check here. [`qmf_not_dyadic`][cc-dyadic] · [`irrational_reads_nondyadic`](gauss-minkowski-reuse/Encounters.lean#L380)
- Monotonicity is stated on $[0,1]$ and holds on the line. Support: Lean check here. [`questionMark_mono`](gauss-minkowski-reuse/Encounters.lean#L200)

**Forty-three lemmas are private** (15, 3, 3 and 22 by module). A file outside cannot name them. The review file had to restate `bounded` and `questionMark_half`. Others that a next proof will want are the bound that makes cells shrink (`bounds_at_depth`), equality of floors across a cell (`inside_floor`), a rational multiplier whose logarithm falls in a given gap (`multiplier_between`), that a fraction with a tail stays in the unit interval (`fraction_mem`), and the two facts that make the digit encoding decodable (`encode_more`, `encode_unique`). Support: inspection.

**Why it matters for the reorganization.** Any file that wants the reading compiles the departure, release and carry-clock modules first. A change to any of those 34 modules rebuilds every statement about the reading.

## 2. Four forms of a digit, and a hypothesis nothing concludes

**Encounter.** Take an actual irrational rate, name its continued-fraction digits, and state that the carry receiver's complete report at a closure tick is that list.

**What happens.** There is no such list to name. The digit has a different type and a different surrounding convention in each place it appears.

| Where | The digit | The tail |
| --- | --- | --- |
| `SternBrocot.questionMark_gauss` | `k : ℕ` with `0 < k`, supplied by the caller with both branch inequalities | `1 / x - k` in $[0,1]$ |
| `SternBrocot.point_and_continuation` | `⌊(1 : ℝ) / x⌋ : ℤ` | none |
| `CarryRateDigits.first`, `Stage.next` | `⌊θ⁻¹⌋₊`, `⌊S.tail⌋₊ : ℕ` | a complete quotient above one |
| `ChangeEvaluation.fraction`, `ofDigits` | `ℕ+` in a list | a remainder in $[0,1]$ added to the digit |

Mathlib's `GenContFract.of` and `Real.convergent` are a fifth form and are not used. Mathlib has no question-mark function, so the reading itself duplicates nothing there. Support: inspection. [`questionMark_gauss`][sb-gauss] · [`Stage`][crd-stage] · [`fraction`][ce-fraction]

**`CompleteAt` has no producer.** It occurs in the library three times: its definition and the hypotheses of `evaluate_report` and `same_complete_action`. No theorem concludes it. No theorem mentions `stage` together with `ofDigits`, `encode` or `CompleteAt`. The one theorem joining the two modules, `earned_charge`, gives the change in the table total at a stage's closure tick. So the Lean does not say that the digits the receiver issues at `digit_closure` are the digits `ofDigits` is fed. The handoff's fourth paragraph cites `same_complete_action`. Its statement is correct. Its hypothesis can be met today only by computing the word first, as the review file does for $3/2$, and then the report tells the caller nothing new. Support: inspection, and the Lean check for the three ticks. [`CompleteAt`][ce-complete] · [`same_complete_action`][ce-same] · [`reports`](gauss-minkowski-reuse/Encounters.lean#L71)

**The regrouping is a bijection only in Python.** The account says letters regroup into digits bijectively once the open run is kept. Lean has two pieces of that. `same_complete_action` says that two valid streams with the same complete report at one tick have the same word. `ofDigits_injective` says that an action determines its digit list. That every word a valid stream produces has a complete report, and that it has only one, rest on the Python decoder and its tests. [The conversion](../GAUSS-MINKOWSKI.md#what-the-conversion-keeps)

**The series for an actual point is not a Lean statement.** The change-evaluation account says that letting the number of digits grow gives the series for the actual value. `truncation` bounds the error for `fraction ds x`. Nothing writes an actual $\theta$ as `fraction ds x`. The review file gets $\lvert Q(x)-A_n\rvert\le2^{-n}$ for irrational $x$ in 75 lines, by a third digit extraction that never touches `stage`. Because the list holds positive naturals, that extraction needs a default digit where the floor is zero (`Nat.toPNat'`). Support: Lean check here. [The claim](../CHANGE-EVALUATION.md#what-a-change-contributes) · [`series`](gauss-minkowski-reuse/Encounters.lean#L338)

**The stage index is not the digit index.** `stage θ i` holds the cell from $r_i$ to $r_{i+1}$. The letter at its closure tick closes $a_{i+1}$, and its `tail` has integer part $a_{i+2}$. The first digit is consumed inside `first` and is not exposed. The docstring on `Stage` counts stages from one. The docstring on `convergent_exposure`, in the same file, counts from zero. [`Stage`][crd-stage] · [`convergent_exposure`][crd-exposure]

**What works.** Read from the point, the accelerated identity $Q(\{1/x\})=2-2^{\lfloor1/x\rfloor}Q(x)$ on $(0,1]$ takes 16 lines from `questionMark_gauss`. The fixed points give $Q((\sqrt5-1)/2)=2/3$ from `questionMark_flip` in 12 lines and $Q(\sqrt2-1)=2/5$ from `inverse_branch` in 15. Support: Lean check here. [`questionMark_fract`](gauss-minkowski-reuse/Encounters.lean#L226)

## 3. Off the unit interval

**Encounter.** Use the reading for a slope of one or more, or in the reciprocal coordinate $t=1/x>1$ that the account itself uses for the Farey map.

**What happens.** `questionMark` is a supremum over words. It is 0 below zero and 1 from one upward. The classical law $?(x+1)=?(x)+1$ fails at $1/2$, and `questionMark_shear` fails at 2, so its hypothesis is needed. Every theorem in the library carries that hypothesis and none is wrong. The name promises more than the function gives. Support: Lean check here. [`no_translation`](gauss-minkowski-reuse/Encounters.lean#L179) · [`shear_fails_at_two`](gauss-minkowski-reuse/Encounters.lean#L184)

**The tree's root is outside the module.** `Cell` holds four naturals and `Cell.Unimodular` demands both denominators positive. The cell from $0/1$ to $1/0$ fails it, and its `right` evaluates to zero. The module `root` is that cell's left child. `Arithmetic.SternBrocot` is the Farey tree on $[0,1]$. Support: Lean check here. [`full_root_excluded`](gauss-minkowski-reuse/Encounters.lean#L216)

**No continuity and no measure.** The four modules contain no statement of continuity. Without right-continuity mathlib's `StieltjesFunction` cannot be built from `questionMark`, so $\mu_Q$ is not a Lean object and the integral in the README has no Lean statement to attach to. The accounts label the integral a recorded run and source the homeomorphism to Panti, so this is scope and not an error. It is the first wall a formal treatment of the measure would meet. Support: inspection.

## 4. The Lean receiver and the Python receiver

**Encounter.** Feed both receivers the same tapes.

**What happens.** `CarryCells.read` returns a word for every tape. The Python `CarryReceiver.observe` rejects a tape that no slope produces. On the constant tape of ones, Lean returns `11` at tick 3, and no slope in $[0,1)$ produces that tape. The handoff's sentence about 8,191 transcripts "including rejected tapes" describes Python. Lean has no rejected tape, and every guarantee of `read` is conditional on `Produces`. Support: Lean check here. [`read_accepts_impossible_tape`](gauss-minkowski-reuse/Encounters.lean#L126)

**They agree where both answer.** The audit handoff says the correspondence is "by these specifications and the exact controls". I evaluated the Lean definitions and compared.

| Compared | Cases | Result |
| --- | ---: | --- |
| `read` and `cell` against `observe`, every tape through tick 12 that Python accepts | 224 | equal |
| Tapes Python rejects | 7,967 | Lean returns a word for each |
| `encode ds (replicate h false)` against the block decoder, digit sums through 8, $h\le3$ | 1,024 | equal |
| The quotient $(N-v)/s$ of `evaluate_report`, from Lean's cell of `encode ds []`, against `open_repeats` at each tick | 150,768 | equal |

Support: recorded run. This comparison is not in the branch's suite, so a later change to either side is not checked against the other.

**Smaller frictions.** `arrival` is a walk on reals, so `decide` cannot run the receiver on a physical multiplier. Each row of a table needs its word, its cell and two integer power comparisons. `read bit N` consults the first `N` bits, and its theorems ask for `Produces` on the whole stream. A caller holding a finite transcript has to name a full stream that extends it. The Lean field `Action.origin` is the real $A$. The Python field `DigitAction.origin_units` is the integer $2^SA$.

## 5. One object, two names

**Encounter.** Open the namespace of the mediant cell beside the namespace that already had the dyadic cell.

**What happens.**

- `SternBrocot.value` is `Join.lower`: the same expression, equal by `rfl`. `Join.cell w` is the dyadic cell $J_w$ of the account, and `Join.phaseWord_iff_cell` already says when a phase word is `w`. The new modules never mention `Join`. In that vocabulary the receiver's word is the phase word of $Q(\theta)$, which takes about 20 lines. Support: Lean check here. [`value_is_lower`](gauss-minkowski-reuse/Encounters.lean#L409) · [`Join.lower`][join-lower]
- With `SternBrocot` and `Join` both open, `cell [true]` is an ambiguous term. Both definitions take a word. Support: Lean check here, kept as a guarded message. [Ambiguity](gauss-minkowski-reuse/Encounters.lean#L441-L450)
- The private `SternBrocot.address_cons` restates the public `Pulse.address_cons`, which is already in the module's import closure. [New][sb-addrcons] · [Existing][pulse-addrcons]
- Three theorems are named `qmf_…` and fifteen `questionMark_…`, one of them private. The prose uses $Q$, QMF and question-mark function.
- `CarryCells.refine` and `CarryRateDigits.first` share their names with tactics. Both parse. `CarryCells.read` shares its name with `Registered.read` and with core Lean's `read`. With `CarryCells` open, `#check read` reports `MonadReader.read`. Applied to a tape the name resolves to the receiver. Support: Lean check here, kept as guarded messages.

## 6. Records

- **One external theorem is now internal.** The account lists "every rational in $[0,1]$ is an endpoint at some depth" among the theorems it assumes from Panti and from Bettin, Drappeau and Spiegelhofer. For rationals in $[0,1)$ it follows in about 20 lines from `CarryCells.extrema` and `read_cell`, and the point 1 is the right end of the root. The same list sources "taking rationals onto dyadic rationals" to Panti. On $[0,1)$ a rational now reads as a dyadic rational in four more lines, and `qmf_not_dyadic` already says an irrational does not. Support: Lean check here. [The list](../GAUSS-MINKOWSKI.md#external-theorems-this-note-assumes) · [`rational_is_left_end`](gauss-minkowski-reuse/Encounters.lean#L352)
- **A derivation that checks.** The symmetry $Q(1-x)=1-Q(x)$, used for $\int x\,dQ=1/2$, follows from the two functional equations as the account says. 20 lines. [`questionMark_symm`](gauss-minkowski-reuse/Encounters.lean#L385)
- **Evidence on a branch that is not being merged.** The handoff's links for the endpoint witnesses and the independent cell sum point at `5faea9c`. That commit is on `review/gauss-minkowski-aed82f7` and is not an ancestor of this branch. Neither file is in this tree. Both still pass against it. Support: recorded run. [Witnesses][prior-lean] · [Cell sum][prior-sum]
- **Line anchors.** The three accounts and the handoff hold 145 links anchored to a line of an unpinned file: 47 into `SternBrocot.lean`, 37 into one test file. All 145 land on the opening line of a declaration, a docstring or a constant today, and all 52 that are labelled with a declaration name land on that name. The README, audit handoff and open questions hold 188 more, which I counted and did not check. Splitting or reordering a file moves every one of them without an error. Support: recorded run.
- **No verification record for the tip.** The audit handoff records fresh verification at three earlier tips, with 884, 935 and 981 names and with 69 tests in the Gauss–Minkowski suite. The tip has 982 names and 70 tests, and its digest is in the table above. `CARRY-CELLS.md` and two audit sections open with the tip they continued from, which a reader arriving after the merge does not need.

## Reproduce

After the maintained build, from the repository root. The first command is silent on success.

```sh
(cd formal && lake env lean -DwarningAsError=true ../audits/gauss-minkowski-reuse/Encounters.lean)
(cd formal && lake env lean ../audits/gauss-minkowski-reuse/Differential.lean) \
    | python3 -B audits/gauss-minkowski-reuse/compare_with_lean.py
python3 -B audits/gauss-minkowski-reuse/check_anchors.py
```

[c-head]: https://github.com/Protonk/landfall/commit/73a519b71a9ffa4fb58334ec0b6fbf3f3b4055ac
[sb-imports]: https://github.com/Protonk/landfall/blob/73a519b71a9ffa4fb58334ec0b6fbf3f3b4055ac/formal/Arithmetic/SternBrocot.lean#L1-L2
[sb-gauss]: https://github.com/Protonk/landfall/blob/73a519b71a9ffa4fb58334ec0b6fbf3f3b4055ac/formal/Arithmetic/SternBrocot.lean#L995
[sb-addrcons]: https://github.com/Protonk/landfall/blob/73a519b71a9ffa4fb58334ec0b6fbf3f3b4055ac/formal/Arithmetic/SternBrocot.lean#L277
[pulse-addrcons]: https://github.com/Protonk/landfall/blob/73a519b71a9ffa4fb58334ec0b6fbf3f3b4055ac/formal/Arithmetic/Pulse.lean#L94
[join-lower]: https://github.com/Protonk/landfall/blob/73a519b71a9ffa4fb58334ec0b6fbf3f3b4055ac/formal/Arithmetic/Join.lean#L9-L11
[cc-strict]: https://github.com/Protonk/landfall/blob/73a519b71a9ffa4fb58334ec0b6fbf3f3b4055ac/formal/Arithmetic/CarryCells.lean#L371
[cc-dyadic]: https://github.com/Protonk/landfall/blob/73a519b71a9ffa4fb58334ec0b6fbf3f3b4055ac/formal/Arithmetic/CarryCells.lean#L551
[crd-stage]: https://github.com/Protonk/landfall/blob/73a519b71a9ffa4fb58334ec0b6fbf3f3b4055ac/formal/Arithmetic/CarryRateDigits.lean#L65-L79
[crd-exposure]: https://github.com/Protonk/landfall/blob/73a519b71a9ffa4fb58334ec0b6fbf3f3b4055ac/formal/Arithmetic/CarryRateDigits.lean#L149-L151
[ce-fraction]: https://github.com/Protonk/landfall/blob/73a519b71a9ffa4fb58334ec0b6fbf3f3b4055ac/formal/Arithmetic/ChangeEvaluation.lean#L87
[ce-strict]: https://github.com/Protonk/landfall/blob/73a519b71a9ffa4fb58334ec0b6fbf3f3b4055ac/formal/Arithmetic/ChangeEvaluation.lean#L202
[ce-complete]: https://github.com/Protonk/landfall/blob/73a519b71a9ffa4fb58334ec0b6fbf3f3b4055ac/formal/Arithmetic/ChangeEvaluation.lean#L419
[ce-same]: https://github.com/Protonk/landfall/blob/73a519b71a9ffa4fb58334ec0b6fbf3f3b4055ac/formal/Arithmetic/ChangeEvaluation.lean#L574
[prior-lean]: https://github.com/Protonk/landfall/blob/5faea9c68cea6fe939bb2e979aaf63a1d33cc55a/audits/gauss-minkowski-review/Counterexamples.lean
[prior-sum]: https://github.com/Protonk/landfall/blob/5faea9c68cea6fe939bb2e979aaf63a1d33cc55a/audits/gauss-minkowski-review/cell_integral.py
