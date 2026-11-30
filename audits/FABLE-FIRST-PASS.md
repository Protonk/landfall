# Audit of the first research pass

| | |
| --- | --- |
| Revision under review | closeout [`84f3432`][closeout]. Its parent [`042b9b6`][checkpoint] is the mathematical checkpoint. |
| Auditor | Claude Fable 5.2, one session, 2026-11-30 |
| Question | Which conclusions can a reader rely on, and under precisely what conditions? |

## Verdict

**The Lean-checked results that the audit handoff presents are established as stated. I found no material discrepancy.** The handoff and the plan's table link 74 declarations, 61 of them theorems. Each theorem says what its sentence says, under the hypotheses the sentence gives. The four README reproduction steps succeeded on a fresh clone on the first run and returned the counts the README states.

**What is established is a set of finite experiments about particular machines, examiners and installed tables.** None of them answers the README's opening question, carries Dido's equality to the log-circle, or reaches the arithmetic application. The repository says so itself in plan §6 and in the open questions, and I agree with that account of what is still owed. [Plan §6][plan-s6] · [Open questions][open-q]

A reader can rely on each result under the conditions in [section 2](#2-what-a-reader-can-rely-on). Three of those conditions are easy to lose in the prose. [Section 3](#3-findings) gives the evidence for each.

1. **The splice failure and the nine-pulse verdict on the reversed delivery are facts about the installed dyadic tables.** The same two machines carry other real tables under which the splice agrees with the native product. Item 3 of the splice section is an existence witness.
2. **The verdict "with Dido's record" is the identity $\operatorname{fract}(x+\operatorname{fract}(-x))=0$.** The record is a hypothesis on the pair of phases. Nothing formal models who holds it or how a navigator comes to have it.
3. **The exponential partition is selected by one particular examiner.** Its four test points sit at fixed fractions of each cell, each cell has its own real row and column charges, and the score is the worst case. No machine with bits or states occurs in that theorem.

Two smaller points concern the reproduction record. The 341-name inventory is a selection of the public theorems and omits one theorem the handoff cites. The kernel replay covers the 33 project modules and takes mathlib's compiled files as given.

**Scope of the audit.** I read all 32 modules under `formal/Arithmetic/` in full, both definitions and proofs, and compared each handoff sentence with the statement it links. `Audit.lean` was checked mechanically. I recomputed the headline numbers by independent means and wrote three scratch Lean proofs to settle readings. I checked the plan's paper derivations by hand and its upstream citations against the pinned sibling checkouts. I did not consult the originals of Day, Bowen, Schatte or Lewis, the published *Landfall* PDF beyond confirming the link resolves, or the archived checkpoint plan beyond the three passages the closeout plan cites. [Section 5](#5-what-received-which-kind-of-review) separates close mathematical review from mechanical verification.

## 1. Reproduction

Fresh `git clone` of `Protonk/landfall`, detached at `84f343248a72fe15abfb8ff5543bc05b46b855a5`, on macOS 26.7.1 (arm64) with elan 4.4.0. The toolchain resolved to Lean 4.33.1 (commit `819816b2e0a3`) and Lake 5.0.0. Commands were run in the README's order from `formal/`. [Reproduction instructions][readme-repro]

| Step | Observed | Wall time |
| --- | --- | --- |
| `lake exe cache get …` (five module roots) | Exit 0. Lake cloned mathlib and checked out `0df444a360eaa60ab8c11dca51a86af692955474`. The cache tool reported "Decompressing 2116 already-cached file(s)" and "No files to download". | 97 s |
| `lake build` | Exit 0, "Build completed successfully (2166 jobs)". Exactly the 33 project modules were compiled. No mathlib module was compiled locally. No warnings. | 67 s |
| `lake env lean Audit.lean` | Exit 0, nothing on stderr. 341 statements and 341 axiom reports. | 4 s |
| README inventory script | `341 paired declarations` | under 1 s |
| `lake env leanchecker -v Arithmetic` | Exit 0. 33 lines `replaying Arithmetic…`, one per project module including the root. | 8 min 48 s |

**Axioms.** 297 reports list `[propext, Classical.choice, Quot.sound]`, 22 list `[propext, Quot.sound]`, 19 list `[propext]`, and 3 report no axioms. The union is the three the README names.

**Checkpoint inventory.** At `042b9b6` `Audit.lean` had 339 `#check` names and 339 `#print axioms` names. Two names had only a statement (`Probes.discrepancy_target`, `Reader.canFit_sixBits_iff`) and two had only an axiom report (`Probes.discrepancy_pos`, `Reader.prefix_merge`). The closeout adds exactly those four lines. This matches the README.

**The linked proofs are the ones the closeout builds.** `git diff 042b9b6 84f3432` touches five documents and four lines of `formal/Audit.lean`. `formal/Arithmetic/` and `formal/Arithmetic.lean` are identical in the two commits. All 74 declaration permalinks (54 in the handoff, 20 in the plan) land on the line that declares the named constant, in the module the path names.

**Beyond the README.** I searched the sources for `sorry`, `native_decide`, `axiom`, `unsafe`, `implemented_by`, `extern`, `opaque` and `set_option` and found none. The 32 uses of `decide +kernel` add no axiom. A scratch Lean script listed every constant whose defining module is `Arithmetic` or `Arithmetic.*`, 1511 in all with auxiliary ones, and collected the axioms of each. The union is again `propext`, `Classical.choice`, `Quot.sound`. This covers the private lemmas and the public theorems outside the inventory. [Appendix A](#a-enumerating-the-project)

**What this run did not exercise.** The machine already held mathlib's build cache for this revision, so I observed decompression and no network fetch of cached files. The replay re-checks the project's declarations in the kernel on top of mathlib's `.olean` files. It does not replay mathlib. `leanchecker` selects modules by name prefix. Run without the `Arithmetic` argument it stops with "Could not find any oleans for: Landfall", so the README's explicit argument is required.

## 2. What a reader can rely on

Each row gives a conclusion, the conditions it needs, and how I checked it beyond the kernel. "Recomputed" means an independent calculation written from the handoff's prose. The methods are in the appendices.

### Dido reverses voyage B

| Conclusion | Conditions | Support and my check |
| --- | --- | --- |
| For B's native phase $x=\log_2(77/76)$ and its reversal, no two finite readings determine the depth-eight word of the sum, at any depths $i,j$. | The navigator answers for **every** pair of reals consistent with each word separately. Phases are taken modulo one turn and ties go to the upper cell. | [`Reversal.native_never`][native_never]. Recomputed exactly for all $i,j\le 17$. |
| For the delivered pair $9/512$, $503/512$ a verdict exists exactly at common precision $m\ge 9$, and it is `00000000`. Nine is also the first pulse where the reversed delivery leaves the reversed native word. | Same rule. The delivered phase is the one the installed table `heldWeights` produces (finding 3.1). | [`Reversal.ninth_pulse`][ninth_pulse] · [`Reversal.delivered_certifies_zero`][delivered_zero]. Recomputed: addresses $(4,251)$ at eight for both, $(9,502)$ native and $(9,503)$ delivered at nine. |
| If the pair is known to be $(x,\operatorname{fract}(-x))$, the sum's word is all zeros at every depth. | The relation between the two phases is supplied as a hypothesis (finding 3.2). | [`Reversal.recorded_sum`][recorded_sum]. Scratch Lean: `MadeByReversal x y ↔ y = reversePhase x`. |

### Which observer selects the exponential partition?

| Conclusion | Conditions | Support and my check |
| --- | --- | --- |
| Among strictly increasing partitions of $[1,2]$ into $N>0$ cells, the least achievable worst error is attained, and only by the partition with vertices $2^{k/N}$. For two cells the split is $\sqrt2$. | Finding 3.3 lists them: test points at fixed fractions $\alpha,\beta$ of each cell, an independent real row and column charge per cell, worst case over cells and labels, and the logarithm as target. | [`Partition.minimax`][minimax] · [`Partition.admits_optimum_iff`][admits_opt] · [`Partition.two_cell_split`][two_cell]. Recomputed: a per-cell linear program matches the closed form on 200 random cells, and no random or perturbed partition beats the geometric one for $N=2,3,5$. |
| Letting the second charge read $u$ fits any four-entry table. | None. The statement is immediate. | [`tagged_exact`][tagged_exact] |

### What does getting zero right cost?

| Conclusion | Conditions | Support and my check |
| --- | --- | --- |
| The sharp uniform error is $D/4$ with $D=\log_2(781/760)$. Every weighting attaining it reports $+D/4$ at address zero. | The six-state register with residue modulo three and one saved quotient bit, **holding that bit on tick three**. Charges are arbitrary reals indexed by tick, state and incoming bit. All 64 addresses, sup norm. Holding on tick five is optional for this row. | [`SixBit.uniform_held_optimum`][held_opt] · [`SixBit.forced_errors`][forced]. Recomputed by linear program: optimum $0.009830782453$, and at that tolerance the least and greatest readings at zero coincide to nine decimals. |
| Pinning zero raises the price to $D/3$. With origin budget $b\ge0$ the feasible tolerances are exactly $\tau\ge\max(D/4,(D-b)/3)$. | The same register holding on ticks three and five. | [`SixBit.exact_origin_optimum`][origin_opt] · [`OriginBudget.budget_optimum`][budget]. Recomputed at six values of $b$, agreeing to $10^{-16}$. |

The value $D$ belongs to this transition table. Holding on tick three sends the prefixes `000` and `011` to one state, which forces $s_7+s_{24}=s_0+s_{31}$ for every weighting, and the targets at those four addresses differ by $\log_2\frac{71\cdot 88}{64\cdot 95}=D$. I verified that identity by hand. Without the tick-three hold the sharp uniform error is $\tfrac14\log_2(71/68)\approx 0.01557$, by a different certificate. [`SixBit.origin_merge`][origin_merge] · [`SixBit.origin_balance`][origin_balance] · [`SixBit.uniform_overwrite_optimum`][overwrite_opt]

### Who supplies the mark at the splice?

| Conclusion | Conditions | Support and my check |
| --- | --- | --- |
| Squaring a normalized ratio emits the same word as doubling its base-two logarithm. | Any real $r\in[1,2)$, equality at the binade edge emitting 1. | [`Pulse.square_word_eq_double`][sq_double] |
| A delivers $11/512$ with a ten-pulse promise and B delivers $9/512$ with a nine-pulse promise. Calibrating on A gives peg $123/256$, on B gives $124/256$. At peg 123 the single pieces read A = 1, B = 0, natively and as delivered. At 124 both read 1. | The installed table `heldWeights` and gate `namedHeldGate`, on the register that holds on tick five, with only A and B permitted. | [`Splice.held_receipt`][held_receipt] · [`Splice.calibration_voyage`][cal_voyage] · [`Splice.calibration_control`][cal_control]. Recomputed with exact integer arithmetic. First wrong pulses are 11 for A and 10 for B. |
| With all 32 five-bit prefixes eligible, no table on this register is sound past five pulses in any state. | Holds with or without the tick-five hold. The five pulses are all zeros for every prefix, so the contract carries no information about the voyage. | [`ReleaseRegister.full_population_bound`][full_pop]. Recomputed by enumeration. |
| There are pieces, each sound for the horizon it promises, whose spliced length gives the wrong first registered pulse. B at nine and C at eleven, read at peg $123/256$, give native 1 and delivered 0. | The installed tables on both machines. This is a witness (finding 3.1). | [`Splice.certified_splice_fails`][splice_fails]. Recomputed: native $B\cdot C$ lies in depth-eight cell 5 and delivered $37/2048$ lies in cell 4. |
| From the native words of B and C alone, the depth-eight word of the sum is determined exactly when the common precision is at least 15. Nine and eleven pulses do not suffice. | Independent completions of the two words. | [`SplicePrecision.first_common_precision`][first_common] · [`SplicePrecision.component_horizons_insufficient`][horizons_insuff]. Recomputed for $m\le 18$. |
| At any positive common starting depth $d$, the $d$-bit word of the sum is determined exactly when some extra pair of pulses is equal. On native B+C six pairs are mixed and the seventh is `11`. | Both wires start at the same depth, the output depth equals it, and completions are independent. | [`CarryStop.stopping_iff`][stopping] · [`CarryStop.control_stops`][control_stops]. Brute force over 28,644 cases with $d\le3$ and up to four extra pairs found no exception. |

### What the finite waiting laws establish

| Conclusion | Conditions | Support and my check |
| --- | --- | --- |
| After $t$ extra pairs, $2^t$ of $4^t$ independent transcripts still wait and every complementary transcript waits. Each whole $t$-bit word on either wire has frequency $2^{-t}$ under both. | These are counts on finite sets with the uniform law. No limit and no infinite process is involved. | [`WaitingLaw.independent_counts`][indep] · [`WaitingLaw.waiting_fractions`][wait_frac] · [`WaitingLaw.wire_marginals`][marginals]. Enumerated for $t\le 6$. |

### The plan's table of other experiments

I read the statement behind each of the 20 entry points in the plan's table and each agrees with its one-line description. Several were also recomputed numerically (section 5). [Plan table][plan-table]

## 3. Findings

### 3.1 The splice failure belongs to the installed tables

**Passages.** Splice items 2 and 3, and row 2 of the reversal table. [Handoff, splice][handoff-splice] · [Handoff, reversal table][handoff-table]

**Evidence.** The delivered lengths come from two tables that the authors install. On the held register the tick-six charges are $3/512$ and $1/512$, giving $11/512$ and $9/512$. The navigator's table adds nothing on C's cylinder, so C is delivered as the bare spacing $1/2048$. [`PulseVoyages.heldWeights`][heldWeights] · [`Navigator.weights`][nav_weights]

The repository already proves that the held register carries another real table which is sound at **every** horizon for the named source. [`ReleaseRegister.named_held_all_horizons`][all_horizons]

I proved the matching fact for the navigator in scratch Lean. A table reading only the layer and the tag delivers every released segment at its native phase, so it agrees with the native reference at every horizon, with no restriction on the source. Splicing that C with the exact B gives the native product phase, whose registered pulse at the A-earned peg is the native 1. [Appendix B](#b-scratch-lean)

**Consequence.** Read item 3 as: *there exist* release tables, each sound for the horizon it promises, whose splice fails at the first registered pulse. It does not say that these machines cannot join B and C, or that every pair of nine- and eleven-pulse certificates fails. The table-independent statements are the words-only theorems listed in section 2, in particular that the two receipts' horizons cannot certify the sum.

The same condition governs row 2 of the reversal table. A verdict at $m\ge 9$ is a property of the dyadic pair $9/512$, $503/512$. Under an exact table the delivered words are the native words and row 1 applies, so no finite reading certifies.

The promised horizons are terms of the gates. For A and B the promise is tight for the installed table. For C it is not a ceiling: $1/2048$ agrees with the native word of $2049/2048$ for twelve pulses and first differs at the thirteenth, by my exact computation. Nothing downstream depends on this, since the common horizon is nine either way. [`ReleaseRegister.installed_held_limit`][held_limit]

### 3.2 The record in row 3 is a hypothesis on the pair

**Passages.** Row 3 of the reversal table and the paragraph beginning "Inspect `MadeByReversal` itself". [Handoff, reversal table][handoff-table] · [Handoff, on the record][handoff-record]

**Evidence.** `MadeByReversal` is an inductive proposition with one constructor, `turn x : MadeByReversal x (reversePhase x)`. Scratch Lean confirms `MadeByReversal x y ↔ y = reversePhase x`. So `recorded_sum` states that $x+\operatorname{fract}(-x)$ is an integer, read through `receive`. It holds for every real $x$ and involves no machine, wire or observation. [`Reversal.MadeByReversal`][MadeByReversal] · [`Reversal.recorded_sum`][recorded_sum]

**Consequence.** Rows 1 and 3 differ only in the set of pairs $(x,y)$ the navigator must answer for. Row 1 uses a product of two cells and row 3 uses the graph of reversal. That contrast is established, and the handoff describes it accurately. No declaration models the record being stored, passed on, or inherited after a change of direction. The handoff's closing question is therefore open in the formal development as well as in the prose.

### 3.3 The conditions under which the partition is selected

**Passage.** The section on the exponential partition. [Handoff, partition][handoff-partition]

**Evidence.** The definitions and the two lemmas that carry the argument. [`Probes.sample`][sample] · [`Partition.Admits`][Admits] · [`Probes.discrepancy_target`][disc_target] · [`Probes.loss_strictMono`][loss_mono]

**Conditions.** The handoff states the first three.

1. The four test points are $a+(\alpha u+\beta v)(b-a)$. They sit at fixed fractions of the cell, so the examiner's points move with the partition.
2. Each cell has its own pair of real charge functions. The cell index is supplied.
3. One tolerance covers every cell and label.
4. The target is the logarithm. Its four-point discrepancy on a cell depends only on $b/a$ and increases with it. Equal ratios then follow from the product of the ratios being 2.

Condition 4 is where the logarithm enters, and it is my own gloss. The affine part of the correction cancels from the discrepancy. For the target $x^2$ the same examiner has discrepancy $-2\alpha\beta(b-a)^2$, which depends on the width alone, and it prefers the uniform grid. At $N=3$, $\alpha=0.3$, $\beta=0.45$ the worst losses are $0.0075$ uniform against $0.0115$ geometric.

**Consequence.** The theorem's observer is this examiner. No reader with bits or states appears in it. The six-bit reader meets it only in the single cell $[1,2]$. Under shared charges the ordering can reverse. The plan records this from SlideRule's sweep, and the two cited rows read as the plan says at the pinned commit: `opt_err_ld` $0.010251$ geometric and $0.012065$ uniform, `opt_err_li` $0.023075$ and $0.022005$. [`sixBit_optimum`][sixBit_opt] · [Plan, recorded experiment][plan-sweep]

### 3.4 The inventory is a selection and omits one cited theorem

**Passages.** "The closeout audit has 341 distinct declarations, each with a statement and an axiom report." The handoff cites `Landfall.tagged_exact` as the control for the partition. [README][readme-counts] · [Handoff, partition][handoff-partition]

**Evidence.** The sources declare 363 public and 130 private theorems. `Audit.lean` lists 341 of the public ones. The 22 it omits are:

`tagged_exact`, `sixTarget_eq`, `Reader.score_split`, `Probes.sample_mem`, `Probes.one_le_factor`, `Probes.loss_strictMono`, `Probes.canFit_cell_iff`, `Partition.vertex_pos`, `Partition.one_lt_ratio`, `Partition.admits_iff`, `Partition.commonRatio_gt_one`, `Partition.commonRatio_pow`, `Partition.geometric_ratio`, `Eve.point_edge`, `Eve.carry_at_edge`, `Eve.address_lt`, `Eve.append_mem`, `Eve.lookup_score`, `Eve.midpoint_reply`, `Eve.edge_ne_mark`, `Eve.signal_none_iff`, `Eve.log_seven_fourths_irrational`.

`#print axioms Landfall.tagged_exact` gives `[propext, Classical.choice, Quot.sound]`. [`tagged_exact`][tagged_exact] · [Audit inventory][audit-lean]

**Consequence.** The README sentence is true as written. A reader who takes the inventory for the list of everything the handoff relies on will not find one cited control there. The verdict is unaffected, because the axiom report over all 1511 project constants in section 1 covers the omitted and private declarations. Adding `tagged_exact`, and saying what rule selects the inventory, would close the gap.

### 3.5 What "kernel replay" covers

**Passage.** "The separate kernel command replays 33 project modules, including the import root." [README][readme-counts]

**Evidence and consequence.** The observation is in section 1. The sentence is accurate. The trust base is the Lean kernel, the three axioms, and mathlib's compiled files for the pinned revision as the cache supplies them. I did not replay mathlib.

## 4. Where two readings change the verdict

| Passage | Reading under which it is established | Reading under which it is not |
| --- | --- | --- |
| Splice item 3 | Existence: some sound nine- and eleven-pulse pieces splice wrongly. | Necessity: any such pieces, or these machines under any table, splice wrongly. This is false, by `named_held_all_horizons` and the scratch proof. |
| Reversal row 2 | A statement about the delivered dyadic pair. | A statement about any sound delivery of B. Exact delivery falls under row 1. |
| Reversal row 3 | The answer is constant on the pairs related by reversal. | A navigator in the chase is entitled to that relation. This is the handoff's own open question. |
| Partition section | The stated examiner selects $2^{k/N}$ uniquely. | Alice, or a finite reader, is forced onto the exponential grid. This is not claimed. The recorded sweep is evidence against the unqualified form. |
| "341 distinct declarations" | An inventory of 341 public theorems. | A census of the project's theorems. There are 363 public and 130 private ones. The axiom verdict holds for all of them. |
| "Kernel replay" | The project's declarations are re-checked against mathlib's compiled environment. | The whole dependency closure is re-checked. |

## 5. What received which kind of review

**Close mathematical review.** I read definitions, statements and proof strategy, and confirmed the conclusion independently.

- `Merge`, `Benford`, `Partition`, `Crossings`: the four-entry bound, the cell cost and the minimax. Recomputed by linear program.
- `SixBit`, `OriginBudget`: I checked the lower-bound argument and one balance certificate by hand. The six rational factor tables were left to the kernel, and the optima were recomputed by linear program: $D/4$, $D/3$, $\tfrac13\log_2(5005/4864)$ for the pinned marks, $\tfrac14\log_2(71/68)$, and the budget law.
- `Pulse`, `PulseVoyages`, `Release`, `ReleaseRegister`, `Registered`, `Navigator`, `Splice`, `SplicePrecision`, `Join`, `CarryStop`, `Reversal`: every definition between a cited theorem and the primitives, with the numbers recomputed in exact integer arithmetic.
- `WaitingLaw`: counts enumerated.
- `LastBit`, `Voyage`, `Division`: recomputed $\tfrac14\log_2(1235/1232)$ for the overwrite register, the exact fits under hold and under the delayed quotient, and the binding prices $\delta/4$ and $\delta/2$.

**Statement read, proof left to the kernel, partial numeric check.**

- `Carry`, `Stopping`, `RationalCharges`: statements match the plan's descriptions.
- `PulseHorizon`: first separating horizons computed for $m\le 6$ are $0,2,6,9,10,13,15$, inside $2m\le h\le 2m+3$ for $m\ge1$.
- `ReleaseMass`: partial sums approach $1/2$ and $\log_2(10/7)$.
- `PulseControls.origin_words`: at tolerance $1/100$ the linear program puts the origin reading in $[0.00932, 0.01]$, inside $(1/128, 1/64)$.

**Mechanical verification only.**

- `SignName`, `SurrealCut`, and the ordered-field half of `PulseControls`. I read the statements and they agree with the plan's one-line descriptions. I did not independently confirm that `Name` with the lexicographic `key` reproduces the surreal order beyond what the file proves about finite dyadic names.
- The two `observer` machines in `SixBit` (`final_labels_optimum`, `every_label_optimum`), which no closeout document cites.

**Paper arguments in the plan, checked by hand.** The midpoint identity, the two clocks on the whole circle with half-time marks $\sqrt2$ and $3/2$, the inequality $R_{2N}^2\ge R_N$ and its consequence along dyadic refinement, and $R_2^2=9/4$ for a first split at $3/2$. All are correct as derivations on paper and the plan labels them so. [Plan, marked clock][plan-clock]

**Upstream, checked against the pinned sibling checkouts.** The two sweep rows. The quotations from Babbage, Barbossa, the Paintapu passage, the demon and Dido's oxhide, which are verbatim at the cited lines. Every upstream file the plan and open questions link exists at its pinned commit. The memo locations "1986, Theorem 5, Eq. (32)" and "1988, Theorem 3, Eq. (14)" match the two Schatte memos.

**Not reviewed.** The originals of Day, Bowen 2002, Schatte 1986 and 1988, and Lewis 1994. The published *Landfall* PDF, whose link returns HTTP 200. The archived checkpoint plan outside the cited passages. Mathlib and the Lean kernel. The closeout documents use these sources for motivation or for implications they describe as owed, and no claim presented as established depends on them.

## 6. Questions for the owner

The contributor guide sends questions to `OPEN-QUESTIONS.md`. The brief for this audit limits the branch to this one file, so they are recorded here.

1. **Is splice item 3 meant as a witness?** I read it so, and under that reading it is established. If the chase needs the receipts themselves to be insufficient, `component_horizons_insufficient` already says it and the dyadic example illustrates it. A clause in the handoff naming `named_held_all_horizons` would fix the reading. An answer decides whether the installed figures $11/512$, $9/512$ and $1/2048$ are part of the claim or part of the example.
2. **Should `Audit.lean` be a census of the public theorems?** At the least `tagged_exact` could join it, since the handoff cites it. An answer decides how a later auditor should read "341".
3. **Should the README name the replay's trust base?** One sentence saying mathlib's compiled files are taken from the cache would match what the command does.

## Appendices

Each check runs from `formal/` of a built checkout. Scratch files lived outside the repository.

### A. Enumerating the project

`lake env lean Enumerate.lean`. It takes several minutes, because the axioms of each constant are collected separately.

```lean
import Arithmetic
import Lean
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let mods := env.header.moduleNames
  let mut count := 0
  let mut allAx : NameSet := {}
  for (n, _) in env.constants.map₁.toList do
    if let some idx := env.getModuleIdxFor? n then
      if (`Arithmetic).isPrefixOf mods[idx.toNat]! then
        count := count + 1
        for a in (← collectAxioms n) do allAx := allAx.insert a
  IO.println s!"TOTAL {count}"          -- 1511
  IO.println s!"AXIOMS {allAx.toList}"  -- [Quot.sound, Classical.choice, propext]
```

The run behind section 1 also printed each constant's kind, module and name. Comparing that list with the names in the audit output gave the 22 omissions in finding 3.4. The counts 363 and 130 come from `theorem` and `private theorem` at the start of a declaration in `Arithmetic/*.lean`.

### B. Scratch Lean

`lake env lean Readings.lean` compiles without warnings and reports the three standard axioms for each theorem.

```lean
import Arithmetic
open Landfall Landfall.Pulse Landfall.Navigator

namespace Scratch

/-- The reversal record carries exactly the equation y = fract (-x). -/
theorem record_iff (x y : ℝ) : Reversal.MadeByReversal x y ↔ y = Reversal.reversePhase x := by
  constructor
  · rintro ⟨⟩; rfl
  · rintro rfl; exact .turn x

theorem waiting_address (u : Bool) (n : ℕ) :
    Reader.address (waiting u n) = if u then 3 * 2 ^ n else 0 := by
  induction n with
  | zero => cases u <;> rfl
  | succ n ih =>
    rw [show waiting u (n+1) = waiting u n ++ [false] by simp [waiting, List.replicate_succ'],
      Reader.address_snoc, ih]
    cases u
    · simp
    · simp [pow_succ]; ring

/-- Another real table on the same navigator machine. It reads only the layer and the tag. -/
noncomputable def exactWeights : Reader.Charge (Division.DigitState × Tag) := fun i s _ =>
  Rising.phase i (if s.2 = 2 then 3 * 2 ^ (i - 2) else 0) - LastBit.spacing i

/-- With that table every released segment matches its native reference at every horizon. -/
theorem exact_all (u : Bool) (n k : ℕ) :
    receive k (segment machine exactWeights (waiting u n)) = reference k (waiting u n) := by
  have tag : (state machine (waiting u n)).2 = side u := by
    simpa [waiting, classify] using retained u u (List.replicate n false)
  rw [Rising.reference_phase, segment_charge, waiting_address]
  simp only [exactWeights, waiting_length, tag, add_sub_cancel]
  cases u <;> simp [side]

theorem exact_C :
    segment machine exactWeights Splice.cPrefix = Real.logb 2 (Splice.ratio Splice.cPrefix) := by
  rw [segment_charge]
  have tag : (state machine Splice.cPrefix).2 = side false := by
    simpa [waiting, classify] using retained false false (List.replicate 8 false)
  simp only [exactWeights, tag, add_sub_cancel]
  rfl

/-- Splicing the exact B and C lengths gives the native pulse at the peg earned on A. -/
theorem exact_splice_is_native :
    Splice.registeredPulse (Splice.calibrate (Splice.heldRelease false))
      (Registered.nativeLength true + segment machine exactWeights Splice.cPrefix) = some [true] := by
  rw [exact_C, ← Splice.product_phase]
  exact (Splice.registered_splices true).1

end Scratch

#print axioms Scratch.record_iff
#print axioms Scratch.exact_all
#print axioms Scratch.exact_splice_is_native
```

### C. The six-bit optima by linear program

Python 3 with NumPy and SciPy. The machine is written from the handoff's description: state is the residue modulo three and one saved quotient bit, and a charge reads the tick, the state and the incoming bit. `hold` lists the zero-based ticks that keep the saved bit.

```python
import math, numpy as np
from scipy.optimize import linprog

def path(j, hold):                       # one index per transition (tick, residue, saved bit, input bit)
    r = q = 0; out = []
    for i in range(6):
        b = (j >> (5 - i)) & 1
        out.append(((i*3 + r)*2 + q)*2 + b)
        z = 2*r + b
        r, q = z % 3, (q if i in hold else int(z // 3 == 1))
    return out

def least_tolerance(hold, pins=(), budget=None):
    rows = np.zeros((64, 73))            # 72 charges, then the tolerance
    for j in range(64):
        for e in path(j, hold): rows[j, e] += 1
    t = [math.log2(1 + j/64) - j/64 for j in range(64)]
    A, ub, Aeq, beq = [], [], [], []
    for j in range(64):
        if j in pins: Aeq.append(rows[j]); beq.append(t[j]); continue
        for s in (1, -1):
            a = s*rows[j]; a[72] = -1; A.append(a); ub.append(s*t[j])
    if budget is not None: A += [rows[0], -rows[0]]; ub += [budget, budget]
    return linprog(np.eye(73)[72], A_ub=A, b_ub=ub, A_eq=Aeq or None, b_eq=beq or None,
                   bounds=[(None, None)]*72 + [(0, None)], method="highs").fun

D = math.log2(781/760)
print(least_tolerance({2, 4}), D/4)                                  # hold on ticks three and five
print(least_tolerance({2, 4}, pins={0}), D/3)                        # origin pinned
print(least_tolerance({2, 4}, budget=0.005), max(D/4, (D - 0.005)/3))
print(least_tolerance(set()), math.log2(71/68)/4)                    # overwrite on every tick
```

Each line prints two numbers that agree to better than $10^{-15}$: `0.0098307824…`, `0.0131077099…`, `0.0114410432…`, `0.0155710695…`.

### D. Pulses, the join and the reversal in exact arithmetic

Standard-library Python. `native(a, b, k)` is $\lfloor 2^k\log_2(a/b)\rfloor$ found by comparing integer powers, so no floating-point logarithm is used. `certifies` asks whether every pair of real completions of two cells gives one depth-eight word.

```python
from fractions import Fraction as F
from functools import lru_cache
import math

@lru_cache(None)
def native(a, b, k):                     # floor(2^k * log2(a/b)) by integer comparison
    A, B, d = a**2**k, b**2**k, 0
    while (B << (d + 1)) <= A: d += 1
    return d
def dyadic(x, k): return math.floor((x - math.floor(x)) * 2**k)
def certifies(au, m, av, n, k=8):        # do all completions of the two cells give one depth-k word?
    lo = F(au, 2**m) + F(av, 2**n); hi = F(au + 1, 2**m) + F(av + 1, 2**n)
    return hi <= F(math.floor(lo * 2**k) + 1, 2**k)

A, B, C, dA, dB, dC = (65, 64), (77, 76), (2049, 2048), F(11, 512), F(9, 512), F(1, 2048)
for nat, dl in ((A, dA), (B, dB), (C, dC)):                                              # 11, 10, 13
    print(next(k for k in range(1, 20) if native(*nat, k) != dyadic(dl, k)))
print([m for m in range(1, 19) if certifies(native(*B, m), m, native(*C, m), m)])        # 15..18
print([m for m in range(1, 19) if certifies(dyadic(dB, m), m, dyadic(1 - dB, m), m)])    # 9..18
print(any(certifies(native(*B, i), i, 2**j - 1 - native(*B, j), j)
          for i in range(18) for j in range(18)))                                        # False
```

The first loop prints the first wrong pulse of each delivered length. The reversed native address is $2^j-1-\lfloor 2^j x\rfloor$ because $x$ lies on no dyadic grid line. The registered pulses, the stopping rule, the waiting counts and the five-pulse ceiling were checked by the same kind of exact enumeration.

[closeout]: https://github.com/Protonk/landfall/commit/84f343248a72fe15abfb8ff5543bc05b46b855a5
[checkpoint]: https://github.com/Protonk/landfall/commit/042b9b62d5af5fcdc65f3825f8f511c00e71c1b9
[readme-repro]: https://github.com/Protonk/landfall/blob/84f343248a72fe15abfb8ff5543bc05b46b855a5/README.md?plain=1#L11-L21
[readme-counts]: https://github.com/Protonk/landfall/blob/84f343248a72fe15abfb8ff5543bc05b46b855a5/README.md?plain=1#L23
[audit-lean]: https://github.com/Protonk/landfall/blob/84f343248a72fe15abfb8ff5543bc05b46b855a5/formal/Audit.lean
[open-q]: https://github.com/Protonk/landfall/blob/84f343248a72fe15abfb8ff5543bc05b46b855a5/OPEN-QUESTIONS.md
[plan-s6]: https://github.com/Protonk/landfall/blob/84f343248a72fe15abfb8ff5543bc05b46b855a5/LANDFALL-LEAN-PLAN.md?plain=1#L77-L81
[plan-table]: https://github.com/Protonk/landfall/blob/84f343248a72fe15abfb8ff5543bc05b46b855a5/LANDFALL-LEAN-PLAN.md?plain=1#L65-L75
[plan-sweep]: https://github.com/Protonk/landfall/blob/84f343248a72fe15abfb8ff5543bc05b46b855a5/LANDFALL-LEAN-PLAN.md?plain=1#L54-L56
[plan-clock]: https://github.com/Protonk/landfall/blob/84f343248a72fe15abfb8ff5543bc05b46b855a5/LANDFALL-LEAN-PLAN.md?plain=1#L39-L52
[handoff-table]: https://github.com/Protonk/landfall/blob/84f343248a72fe15abfb8ff5543bc05b46b855a5/AUDIT-HANDOFF.md?plain=1#L7-L11
[handoff-record]: https://github.com/Protonk/landfall/blob/84f343248a72fe15abfb8ff5543bc05b46b855a5/AUDIT-HANDOFF.md?plain=1#L13
[handoff-partition]: https://github.com/Protonk/landfall/blob/84f343248a72fe15abfb8ff5543bc05b46b855a5/AUDIT-HANDOFF.md?plain=1#L17-L21
[handoff-splice]: https://github.com/Protonk/landfall/blob/84f343248a72fe15abfb8ff5543bc05b46b855a5/AUDIT-HANDOFF.md?plain=1#L29-L35
[native_never]: https://github.com/Protonk/landfall/blob/84f343248a72fe15abfb8ff5543bc05b46b855a5/formal/Arithmetic/Reversal.lean#L136
[ninth_pulse]: https://github.com/Protonk/landfall/blob/84f343248a72fe15abfb8ff5543bc05b46b855a5/formal/Arithmetic/Reversal.lean#L225
[delivered_zero]: https://github.com/Protonk/landfall/blob/84f343248a72fe15abfb8ff5543bc05b46b855a5/formal/Arithmetic/Reversal.lean#L219
[recorded_sum]: https://github.com/Protonk/landfall/blob/84f343248a72fe15abfb8ff5543bc05b46b855a5/formal/Arithmetic/Reversal.lean#L33
[MadeByReversal]: https://github.com/Protonk/landfall/blob/84f343248a72fe15abfb8ff5543bc05b46b855a5/formal/Arithmetic/Reversal.lean#L12
[minimax]: https://github.com/Protonk/landfall/blob/84f343248a72fe15abfb8ff5543bc05b46b855a5/formal/Arithmetic/Partition.lean#L119
[admits_opt]: https://github.com/Protonk/landfall/blob/84f343248a72fe15abfb8ff5543bc05b46b855a5/formal/Arithmetic/Partition.lean#L105
[two_cell]: https://github.com/Protonk/landfall/blob/84f343248a72fe15abfb8ff5543bc05b46b855a5/formal/Arithmetic/Partition.lean#L133
[Admits]: https://github.com/Protonk/landfall/blob/84f343248a72fe15abfb8ff5543bc05b46b855a5/formal/Arithmetic/Partition.lean#L31
[sample]: https://github.com/Protonk/landfall/blob/84f343248a72fe15abfb8ff5543bc05b46b855a5/formal/Arithmetic/Benford.lean#L21
[disc_target]: https://github.com/Protonk/landfall/blob/84f343248a72fe15abfb8ff5543bc05b46b855a5/formal/Arithmetic/Benford.lean#L70
[loss_mono]: https://github.com/Protonk/landfall/blob/84f343248a72fe15abfb8ff5543bc05b46b855a5/formal/Arithmetic/Benford.lean#L51
[tagged_exact]: https://github.com/Protonk/landfall/blob/84f343248a72fe15abfb8ff5543bc05b46b855a5/formal/Arithmetic/Merge.lean#L52
[sixBit_opt]: https://github.com/Protonk/landfall/blob/84f343248a72fe15abfb8ff5543bc05b46b855a5/formal/Arithmetic/Crossings.lean#L18
[held_opt]: https://github.com/Protonk/landfall/blob/84f343248a72fe15abfb8ff5543bc05b46b855a5/formal/Arithmetic/SixBit.lean#L366
[forced]: https://github.com/Protonk/landfall/blob/84f343248a72fe15abfb8ff5543bc05b46b855a5/formal/Arithmetic/SixBit.lean#L351
[origin_opt]: https://github.com/Protonk/landfall/blob/84f343248a72fe15abfb8ff5543bc05b46b855a5/formal/Arithmetic/SixBit.lean#L371
[origin_merge]: https://github.com/Protonk/landfall/blob/84f343248a72fe15abfb8ff5543bc05b46b855a5/formal/Arithmetic/SixBit.lean#L66
[origin_balance]: https://github.com/Protonk/landfall/blob/84f343248a72fe15abfb8ff5543bc05b46b855a5/formal/Arithmetic/SixBit.lean#L336
[overwrite_opt]: https://github.com/Protonk/landfall/blob/84f343248a72fe15abfb8ff5543bc05b46b855a5/formal/Arithmetic/SixBit.lean#L424
[budget]: https://github.com/Protonk/landfall/blob/84f343248a72fe15abfb8ff5543bc05b46b855a5/formal/Arithmetic/OriginBudget.lean#L64
[sq_double]: https://github.com/Protonk/landfall/blob/84f343248a72fe15abfb8ff5543bc05b46b855a5/formal/Arithmetic/Pulse.lean#L86
[heldWeights]: https://github.com/Protonk/landfall/blob/84f343248a72fe15abfb8ff5543bc05b46b855a5/formal/Arithmetic/PulseVoyages.lean#L71
[nav_weights]: https://github.com/Protonk/landfall/blob/84f343248a72fe15abfb8ff5543bc05b46b855a5/formal/Arithmetic/Navigator.lean#L27
[all_horizons]: https://github.com/Protonk/landfall/blob/84f343248a72fe15abfb8ff5543bc05b46b855a5/formal/Arithmetic/ReleaseRegister.lean#L107
[held_limit]: https://github.com/Protonk/landfall/blob/84f343248a72fe15abfb8ff5543bc05b46b855a5/formal/Arithmetic/ReleaseRegister.lean#L97
[full_pop]: https://github.com/Protonk/landfall/blob/84f343248a72fe15abfb8ff5543bc05b46b855a5/formal/Arithmetic/ReleaseRegister.lean#L60
[held_receipt]: https://github.com/Protonk/landfall/blob/84f343248a72fe15abfb8ff5543bc05b46b855a5/formal/Arithmetic/Splice.lean#L36
[cal_voyage]: https://github.com/Protonk/landfall/blob/84f343248a72fe15abfb8ff5543bc05b46b855a5/formal/Arithmetic/Splice.lean#L52
[cal_control]: https://github.com/Protonk/landfall/blob/84f343248a72fe15abfb8ff5543bc05b46b855a5/formal/Arithmetic/Splice.lean#L73
[splice_fails]: https://github.com/Protonk/landfall/blob/84f343248a72fe15abfb8ff5543bc05b46b855a5/formal/Arithmetic/Splice.lean#L205
[first_common]: https://github.com/Protonk/landfall/blob/84f343248a72fe15abfb8ff5543bc05b46b855a5/formal/Arithmetic/SplicePrecision.lean#L77
[horizons_insuff]: https://github.com/Protonk/landfall/blob/84f343248a72fe15abfb8ff5543bc05b46b855a5/formal/Arithmetic/SplicePrecision.lean#L86
[stopping]: https://github.com/Protonk/landfall/blob/84f343248a72fe15abfb8ff5543bc05b46b855a5/formal/Arithmetic/CarryStop.lean#L181
[control_stops]: https://github.com/Protonk/landfall/blob/84f343248a72fe15abfb8ff5543bc05b46b855a5/formal/Arithmetic/CarryStop.lean#L227
[indep]: https://github.com/Protonk/landfall/blob/84f343248a72fe15abfb8ff5543bc05b46b855a5/formal/Arithmetic/WaitingLaw.lean#L42
[wait_frac]: https://github.com/Protonk/landfall/blob/84f343248a72fe15abfb8ff5543bc05b46b855a5/formal/Arithmetic/WaitingLaw.lean#L53
[marginals]: https://github.com/Protonk/landfall/blob/84f343248a72fe15abfb8ff5543bc05b46b855a5/formal/Arithmetic/WaitingLaw.lean#L92
