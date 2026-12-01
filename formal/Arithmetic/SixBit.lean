import Arithmetic.LastBit
import Arithmetic.SixBitFactors

namespace Landfall.SixBit

abbrev Address := Fin 64

def bits (j : Address) : List Bool :=
  [j.val.testBit 5, j.val.testBit 4, j.val.testBit 3, j.val.testBit 2, j.val.testBit 1, j.val.testBit 0]

theorem bits_address : ∀ j : Address, Reader.address (bits j) = j.val := by decide

theorem covers_six_bits (xs : List Bool) (h : xs.length = 6) : ∃ j, bits j = xs := by
  let j : Address := ⟨Reader.address xs, by simpa [h] using SquareCarry.address_lt xs⟩
  exact ⟨j, Reader.address_injective_at_length h.symm (bits_address j)⟩

def offset (j : Address) : ℚ := (j.val : ℚ) / 64
def point (j : Address) : ℚ := 1 + offset j

noncomputable def target (j : Address) : ℝ := Real.logb 2 (point j) - offset j

theorem target_residual (j : Address) : target j = LastBit.residual (bits j) := by
  rw [LastBit.residual, bits_address]
  change _ = correction (SquareCarry.edge 6 j)
  norm_num [target, point, offset, correction, SquareCarry.edge]

theorem target_zero : target 0 = 0 := by norm_num [target, point, offset]

/-- At every other six-bit address xⱼ⁶⁴ exceeds 2ʲ, so the affine logarithm is strictly low. -/
theorem target_zero_iff (j : Address) : target j = 0 ↔ j = 0 := by
  refine ⟨fun h => ?_, fun hj => hj ▸ target_zero⟩
  by_contra hj
  have grid : ∀ k : Address, k ≠ 0 → (2 : ℚ) ^ k.val < (point k) ^ 64 := by decide +kernel
  have power : (2 : ℝ) ^ j.val < (point j : ℝ) ^ 64 := by exact_mod_cast grid j hj
  have strict := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) power
  simp only [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one,
    Nat.cast_ofNat] at strict
  simp only [target, offset, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] at h
  linarith only [strict, h]

structure Machine (σ : Type) where
  step : ℕ → σ → Bool → σ
  start : σ
  /-- Index used by the exhibited factor table. Arbitrary weights can read the whole state. -/
  code : σ → ℕ

def Machine.score {σ} (M : Machine σ) (w : Reader.Charge σ) (j : Address) : ℝ :=
  Reader.run M.step w 0 M.start (bits j)

def Uniform (s : Address → ℝ) (τ : ℝ) : Prop := ∀ j, |s j - target j| ≤ τ
def ExactOn (s : Address → ℝ) (fixed : Finset Address) : Prop := ∀ j ∈ fixed, s j = target j

def Machine.Admits {σ} (M : Machine σ) (fixed : Finset Address) (τ : ℝ) : Prop :=
  ∃ w : Reader.Charge σ, Uniform (M.score w) τ ∧ ExactOn (M.score w) fixed

/-- Charge the incoming register. Only the selected ticks suppress the quotient write. -/
def register (third fifth : Bool) : Machine Division.DigitState where
  start := Division.initial
  code s := 2 * s.residue.val + s.quotient.toNat
  step i s b :=
    let next := Division.step s.residue b
    if (third && i == 2) || (fifth && i == 4) then {next with quotient := s.quotient} else next

def marked : Finset Address := {0, 1, 12, 13}

theorem origin_merge (fifth : Bool) :
    let M := register true fifth
    Reader.stateAfter M.step 0 M.start [false, false, false] = ⟨0, false⟩ ∧
    Reader.stateAfter M.step 0 M.start [false, true, true] = ⟨0, false⟩ := by
  cases fifth <;> decide

/-- Before the five-bit cut the late observer can retain the prefix address. After that cut
    both observers read exactly the pair (residue, certificate). -/
abbrev ObserverState := ℕ ⊕ (Fin 3 × Option Bool)

private def residue (j : ℕ) : Fin 3 := ⟨j % 3, Nat.mod_lt _ (by decide)⟩
private def side (i j : ℕ) : Option Bool :=
  SquareCarry.signal i ⟨j % 2 ^ i, Nat.mod_lt _ (by positivity)⟩

def observer (onlyAtFive : Bool) : Machine ObserverState where
  start := if onlyAtFive then .inl 0 else .inr (0, none)
  code
    | .inl j => j
    | .inr (r, cert) =>
      let group := match cert with | some false => 0 | none => 1 | some true => 2
      3 * group + r.val
  step i s b := match s with
    | .inl j =>
      let k := 2 * j + b.toNat
      if i = 4 then .inr (residue k, side 5 k) else .inl k
    | .inr (r, cert) =>
      let next := match cert with
        | some c => some c
        | none =>
          let undecided := ((List.range (2 ^ i)).find? (fun j => (side i j).isNone)).getD 0
          side (i + 1) (2 * undecided + b.toNat)
      .inr (Reader.modThree i r b, next)

/-- Check the actual observer transitions against the endpoint carry test at every cut,
    including the common final labels before tick six. -/
theorem observer_states : ∀ late : Bool, ∀ i : Fin 7, ∀ j : Address,
    let pre := (bits j).take i.val
    let k := Reader.address pre
    Reader.stateAfter (observer late).step 0 (observer late).start pre =
      if late && i.val < 5 then .inl k else
        .inr (Reader.stateAfter Reader.modThree 0 0 pre, SquareCarry.signal i.val ⟨k, by
          have h := SquareCarry.address_lt pre
          have len : pre.length = i.val := by
            rw [List.length_take]
            change min i.val 6 = i.val
            exact Nat.min_eq_left (by omega)
          rwa [len] at h⟩) := by decide

theorem common_five_labels : ∀ late : Bool, ∀ p : Fin 5 → Bool,
    Reader.stateAfter (observer late).step 0 (observer late).start (List.ofFn p) =
      .inr (LastBit.fiveObservation p) := by decide

/-! A lower-bound certificate balances the actual transitions. An upper-bound certificate
    assigns positive rational factors to transitions and checks products on every word. -/

private abbrev Edge (σ : Type) := ℕ × σ × Bool

private def trace {σ} (step : ℕ → σ → Bool → σ) (i : ℕ) (s : σ) : List Bool → List (Edge σ)
  | [] => []
  | b :: rest => (i, s, b) :: trace step (i + 1) (step i s b) rest

private def path {σ} (M : Machine σ) (j : Address) := trace M.step 0 M.start (bits j)

private theorem run_trace {σ} (step : ℕ → σ → Bool → σ) (w : Reader.Charge σ)
    (i : ℕ) (s : σ) (xs : List Bool) :
    Reader.run step w i s xs = ((trace step i s xs).map (fun e => w e.1 e.2.1 e.2.2)).sum := by
  induction xs generalizing i s with
  | nil => rfl
  | cons b rest ih => simp [Reader.run, trace, ih]

private abbrev Balanced {σ} (M : Machine σ) (p q : List Address) :=
  (p.flatMap (path M)).Perm (q.flatMap (path M))

private theorem score_balance {σ} {M : Machine σ} {p q} (h : Balanced M p q) (w : Reader.Charge σ) :
    (p.map (M.score w)).sum = (q.map (M.score w)).sum := by
  let emit (e : Edge σ) := w e.1 e.2.1 e.2.2
  have total (js : List Address) :
      (js.map (M.score w)).sum = ((js.flatMap (path M)).map emit).sum := by
    induction js with
    | nil => rfl
    | cons j js ih => simp [Machine.score, path, run_trace, emit, ih]
  rw [total, total]
  exact (h.map emit).sum_eq

private theorem point_pos (j : Address) : 0 < point j := by unfold point offset; positivity

private theorem product_pos {xs : List ℚ} (h : ∀ x ∈ xs, 0 < x) : 0 < xs.prod := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    exact mul_pos (h _ (by simp)) (ih (fun y hy => h y (by simp [hy])))

private theorem log_product (xs : List ℚ) (h : ∀ x ∈ xs, 0 < x) :
    Real.logb 2 (xs.prod : ℚ) = (xs.map (fun x : ℚ => Real.logb 2 x)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx : 0 < x := h _ (by simp)
    have hs (y) (hy : y ∈ xs) : 0 < y := h y (by simp [hy])
    have hx' : (x : ℝ) ≠ 0 := by exact_mod_cast hx.ne'
    have hs' : (xs.prod : ℝ) ≠ 0 := by exact_mod_cast (product_pos hs).ne'
    simp only [List.prod_cons, Rat.cast_mul, List.map_cons, List.sum_cons,
      Real.logb_mul hx' hs', ih hs]

private theorem target_sum (js : List Address) :
    (js.map target).sum = Real.logb 2 ((js.map point).prod : ℚ) - ((js.map offset).sum : ℚ) := by
  have pos : ∀ x ∈ js.map point, 0 < x := by
    intro x hx
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
    exact point_pos j
  rw [log_product _ pos]
  induction js with
  | nil => simp
  | cons j js ih =>
    simp only [List.map_cons, List.sum_cons, Rat.cast_add, target]
    rw [ih (fun x hx => pos x (by simp [hx]))]
    ring

/-- Equal affine totals leave the logarithm of the ratio of the point products. -/
theorem target_gap {p q : List Address} {ratio : ℚ}
    (scale : (p.map point).prod / (q.map point).prod = ratio)
    (shift : (p.map offset).sum = (q.map offset).sum) :
    (p.map target).sum - (q.map target).sum = Real.logb 2 ratio := by
  have pos (js : List Address) : 0 < (js.map point).prod :=
    product_pos (by intro x hx; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx; exact point_pos j)
  rw [target_sum, target_sum, shift, ← scale, Rat.cast_div,
    Real.logb_div (by exact_mod_cast (pos p).ne') (by exact_mod_cast (pos q).ne')]
  ring

private def freeCount (fixed : Finset Address) (js : List Address) : ℕ :=
  js.countP (fun j => decide (j ∉ fixed))

private theorem sum_error {s : Address → ℝ} {τ : ℝ} {fixed : Finset Address}
    (fit : Uniform s τ) (pins : ExactOn s fixed) (js : List Address) :
    |(js.map s).sum - (js.map target).sum| ≤ freeCount fixed js * τ := by
  induction js with
  | nil => simp [freeCount]
  | cons j js ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [show s j + (js.map s).sum - (target j + (js.map target).sum) =
        (s j - target j) + ((js.map s).sum - (js.map target).sum) by ring]
    by_cases hj : j ∈ fixed
    · simpa [pins _ hj, freeCount, List.countP_cons, hj] using ih
    · calc
        _ ≤ |s j - target j| + |(js.map s).sum - (js.map target).sum| := abs_add_le _ _
        _ ≤ τ + freeCount fixed js * τ := add_le_add (fit j) ih
        _ = _ := by simp [freeCount, hj, add_mul, add_comm]

/-- The high and low lists can repeat addresses. Their target sums differ by log₂(ratio),
    while their scores agree. The divisor counts occurrences free to absorb error. -/
private structure Certificate where
  fixed : Finset Address
  high : List Address
  low : List Address
  ratio : ℚ
  divisor : ℕ
  factors : List (List ℚ)

private abbrev DualOK (c : Certificate) :=
  0 < c.divisor ∧ 0 < c.ratio ∧
  (c.high.map point).prod / (c.low.map point).prod = c.ratio ∧
  (c.high.map offset).sum = (c.low.map offset).sum ∧
  freeCount c.fixed c.high + freeCount c.fixed c.low = c.divisor

private theorem lower_bound {σ} {M : Machine σ} {c : Certificate} {τ : ℝ}
    (dual : DualOK c) (balance : Balanced M c.high c.low) (fit : M.Admits c.fixed τ) :
    Real.logb 2 c.ratio / c.divisor ≤ τ := by
  obtain ⟨w, good, pins⟩ := fit
  obtain ⟨hn, _, ratio, shift, count⟩ := dual
  have dp := abs_le.mp (sum_error good pins c.high)
  have dq := abs_le.mp (sum_error good pins c.low)
  have logGap := target_gap ratio shift
  have scores := score_balance balance w
  apply (div_le_iff₀ (by exact_mod_cast hn : (0 : ℝ) < c.divisor)).mpr
  rw [← count, Nat.cast_add, mul_add]
  linarith only [dp.1, dq.2, logGap, scores]

private def factor {σ} (M : Machine σ) (c : Certificate) (e : Edge σ) : ℚ :=
  (c.factors.getD e.1 []).getD (2 * M.code e.2.1 + e.2.2.toNat) 1

private def affine {σ} (e : Edge σ) : ℚ := (e.2.2.toNat : ℚ) / 2 ^ (e.1 + 1)

private noncomputable def weighting {σ} (M : Machine σ) (c : Certificate) : Reader.Charge σ :=
  fun i s b => Real.logb 2 (factor M c (i, s, b)) / c.divisor - affine (i, s, b)

private theorem factored_score {σ} (M : Machine σ) (c : Certificate) (j : Address)
    (pos : ∀ x ∈ (path M j).map (factor M c), 0 < x) :
    M.score (weighting M c) j =
      Real.logb 2 (((path M j).map (factor M c)).prod : ℚ) / c.divisor -
        (((path M j).map affine).sum : ℚ) := by
  rw [log_product _ pos, Machine.score, run_trace]
  change ((path M j).map (fun e => weighting M c e.1 e.2.1 e.2.2)).sum = _
  generalize path M j = es
  induction es with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons, List.sum_cons, Rat.cast_add, add_div]
    rw [ih]
    simp only [weighting]
    ring

/-- With path product P and divisor n, the signed error is log₂(P / xⱼⁿ) / n. Both
    inequalities and every required equality can therefore be checked over the rationals. -/
private abbrev UpperOK {σ} (M : Machine σ) (c : Certificate) (j : Address) :=
  let es := path M j
  let fs := es.map (factor M c)
  let x := (point j) ^ c.divisor
  (∀ z ∈ fs, 0 < z) ∧ (es.map affine).sum = offset j ∧
    x ≤ fs.prod * c.ratio ∧ fs.prod ≤ x * c.ratio ∧ (j ∈ c.fixed → fs.prod = x)

private theorem upper_bound {σ} {M : Machine σ} {c : Certificate}
    (dual : DualOK c) (checked : ∀ j, UpperOK M c j) :
    M.Admits c.fixed (Real.logb 2 c.ratio / c.divisor) := by
  have hn : (0 : ℝ) < c.divisor := by exact_mod_cast dual.1
  have hc : (0 : ℝ) < c.ratio := by exact_mod_cast dual.2.1
  have per_word (j : Address) :
      |M.score (weighting M c) j - target j| ≤ Real.logb 2 c.ratio / c.divisor ∧
      (j ∈ c.fixed → M.score (weighting M c) j = target j) := by
    obtain ⟨pos, shift, lo, hi, pins⟩ := checked j
    let p := ((path M j).map (factor M c)).prod
    let x := point j ^ c.divisor
    have hp : (0 : ℝ) < p := by exact_mod_cast product_pos pos
    have hx : (0 : ℝ) < x := by exact_mod_cast pow_pos (point_pos j) c.divisor
    have mono (a b : ℚ) (ha : (0 : ℝ) < a) (hb : (0 : ℝ) < b) (h : a ≤ b * c.ratio) :
        Real.logb 2 a ≤ Real.logb 2 b + Real.logb 2 c.ratio := by
      rw [← Real.logb_mul hb.ne' hc.ne']
      exact Real.logb_le_logb_of_le (by norm_num) ha (by exact_mod_cast h)
    have lower := mono x p hx hp lo
    have upper := mono p x hp hx hi
    have diff : M.score (weighting M c) j - target j =
        (Real.logb 2 p - Real.logb 2 x) / c.divisor := by
      rw [factored_score _ _ _ pos, shift, target]
      dsimp only [p, x]
      rw [Rat.cast_pow, Real.logb_pow]
      field_simp
      ring
    refine ⟨?_, fun hj => sub_eq_zero.mp ?_⟩
    · rw [diff, abs_div, abs_of_pos hn]
      exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) hn.le
    · rw [diff, show p = x from pins hj]
      simp
  exact ⟨weighting M c, fun j => (per_word j).1, fun j => (per_word j).2⟩

private theorem sharp {σ} (M : Machine σ) (c : Certificate) (τ : ℝ)
    (dual : DualOK c) (balance : Balanced M c.high c.low) (checked : ∀ j, UpperOK M c j) :
    M.Admits c.fixed τ ↔ Real.logb 2 c.ratio / c.divisor ≤ τ := by
  refine ⟨lower_bound dual balance, fun h => ?_⟩
  obtain ⟨w, fit, pins⟩ := upper_bound dual checked
  exact ⟨w, fun j => (fit j).trans h, pins⟩

private def heldCert : Certificate :=
  ⟨∅, [7, 24], [0, 31], 781 / 760, 4, Factors.uniformHeld⟩

private def originCert : Certificate :=
  {heldCert with fixed := {0}, divisor := 3, factors := Factors.exactOrigin}

private def marksCert : Certificate :=
  ⟨marked, [1, 6, 24], [0, 0, 31], 5005 / 4864, 3, Factors.exactMarks⟩

private def overwriteCert : Certificate :=
  ⟨∅, [7, 48], [0, 55], 71 / 68, 4, Factors.uniformOverwrite⟩

private def finalCert : Certificate :=
  ⟨∅, [1, 24], [0, 25], 715 / 712, 4, Factors.finalLabels⟩

private def everyCert : Certificate :=
  ⟨∅, [39, 56], [32, 63], 515 / 508, 4, Factors.everyLabel⟩

private theorem held_balance (fifth : Bool) : Balanced (register true fifth) heldCert.high heldCert.low := by
  cases fifth <;> decide

theorem origin_balance (fifth : Bool) (w : Reader.Charge Division.DigitState) :
    let s := (register true fifth).score w
    s 7 + s 24 = s 0 + s 31 := by
  simpa [heldCert] using score_balance (held_balance fifth) w

noncomputable def originGap : ℝ := Real.logb 2 (781 / 760)

theorem origin_gap :
    target 7 + target 24 - (target 0 + target 31) = originGap ∧ 0 < originGap := by
  constructor
  · have gap := target_gap (p := [7, 24]) (q := [0, 31]) (ratio := 781 / 760)
      (by decide +kernel) (by decide +kernel)
    simpa [originGap] using gap
  · exact Real.logb_pos (by norm_num) (by norm_num)

theorem forced_errors (fifth : Bool) (w : Reader.Charge Division.DigitState)
    (fit : Uniform ((register true fifth).score w) (originGap / 4)) :
    let s := (register true fifth).score w
    s 0 = originGap / 4 ∧ s 7 - target 7 = -(originGap / 4) ∧
      s 24 - target 24 = -(originGap / 4) ∧ s 31 - target 31 = originGap / 4 := by
  have b := origin_balance fifth w
  have d := origin_gap.1
  have h₀ := abs_le.mp (fit 0)
  have h₇ := abs_le.mp (fit 7)
  have h₂₄ := abs_le.mp (fit 24)
  have h₃₁ := abs_le.mp (fit 31)
  rw [target_zero] at d h₀
  dsimp only at b ⊢
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith only [b, d, h₀.2, h₇.1, h₂₄.1, h₃₁.2]

theorem uniform_held_optimum (fifth : Bool) (τ : ℝ) :
    (register true fifth).Admits ∅ τ ↔ originGap / 4 ≤ τ := by
  simpa [heldCert, originGap] using sharp (register true fifth) heldCert τ
    (by decide +kernel) (held_balance fifth) (by cases fifth <;> decide +kernel)

theorem exact_origin_optimum (τ : ℝ) :
    (register true true).Admits {0} τ ↔ originGap / 3 ≤ τ := by
  simpa [originCert, heldCert, originGap] using sharp (register true true) originCert τ
    (by decide +kernel) (held_balance true) (by decide +kernel)

theorem exact_origin_errors (w : Reader.Charge Division.DigitState)
    (at_zero : (register true true).score w 0 = 0)
    (fit : Uniform ((register true true).score w) (originGap / 3)) :
    let s := (register true true).score w
    s 7 - target 7 = -(originGap / 3) ∧ s 24 - target 24 = -(originGap / 3) ∧
      s 31 - target 31 = originGap / 3 := by
  have b := origin_balance true w
  have d := origin_gap.1
  dsimp only at b ⊢
  rw [at_zero] at b
  rw [target_zero] at d
  have h₇ := (abs_le.mp (fit 7)).1
  have h₂₄ := (abs_le.mp (fit 24)).1
  have h₃₁ := (abs_le.mp (fit 31)).2
  refine ⟨?_, ?_, ?_⟩ <;> linarith only [b, d, h₇, h₂₄, h₃₁]

theorem marked_words : ∀ j : Address, j ∈ marked ↔ ∃ u v, bits j = LastBit.word u v := by decide

theorem marked_table_exact (t : Table) :
    ∃ w : Reader.Charge Division.DigitState, ∀ u v,
      Reader.run (register true true).step w 0 Division.initial (LastBit.word u v) = t u v := by
  refine ⟨fun i s b => if i = 5 then t s.quotient b else 0, fun u v => ?_⟩
  cases u <;> cases v <;> simp [LastBit.word, LastBit.cutPrefix, Reader.run, register] <;> rfl

theorem marked_balance (w : Reader.Charge Division.DigitState) :
    let s := (register true true).score w
    s 1 + s 6 + s 24 = 2 * s 0 + s 31 := by
  have h : Balanced (register true true) marksCert.high marksCert.low := by decide
  simpa [marksCert, two_mul, add_assoc] using score_balance h w

theorem exact_marks_optimum (τ : ℝ) :
    (register true true).Admits marked τ ↔ Real.logb 2 (5005 / 4864) / 3 ≤ τ := by
  simpa [marksCert] using sharp (register true true) marksCert τ
    (by decide +kernel) (by decide) (by decide +kernel)

theorem first_two_exact_optimum (τ : ℝ) :
    (register true true).Admits {0, 1} τ ↔ Real.logb 2 (5005 / 4864) / 3 ≤ τ := by
  let c := {marksCert with fixed := {0, 1}}
  constructor
  · intro fit
    have h := lower_bound (M := register true true) (c := c) (τ := τ)
      (by dsimp only [c]; decide +kernel) (by decide) fit
    simpa [c, marksCert] using h
  · intro h
    obtain ⟨w, fit, pins⟩ := (exact_marks_optimum τ).mpr h
    have sub : ({0, 1} : Finset Address) ⊆ marked := by decide
    exact ⟨w, fit, fun j hj => pins j (sub hj)⟩

theorem uniform_overwrite_optimum (fifth : Bool) (τ : ℝ) :
    (register false fifth).Admits ∅ τ ↔ Real.logb 2 (71 / 68) / 4 ≤ τ := by
  simpa [overwriteCert] using sharp (register false fifth) overwriteCert τ
    (by decide +kernel) (by cases fifth <;> decide) (by cases fifth <;> decide +kernel)

theorem final_labels_optimum (τ : ℝ) :
    (observer true).Admits ∅ τ ↔ Real.logb 2 (715 / 712) / 4 ≤ τ := by
  simpa [finalCert] using sharp (observer true) finalCert τ
    (by decide +kernel) (by decide) (by decide +kernel)

theorem every_label_optimum (τ : ℝ) :
    (observer false).Admits ∅ τ ↔ Real.logb 2 (515 / 508) / 4 ≤ τ := by
  simpa [everyCert] using sharp (observer false) everyCert τ
    (by decide +kernel) (by decide) (by decide +kernel)

theorem hundredth_between : originGap / 4 < 1 / 100 ∧ (1 : ℝ) / 100 < originGap / 3 := by
  have left := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2)
    (show (0 : ℝ) < (781 / 760 : ℝ) ^ 25 by positivity)
    (show (781 / 760 : ℝ) ^ 25 < 2 by norm_num)
  have right := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2)
    (by norm_num : (0 : ℝ) < 2) (show (2 : ℝ) < (781 / 760 : ℝ) ^ 32 by norm_num)
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at left right
  unfold originGap
  constructor <;> linarith

/-- Two weightings on the same machine can meet the demands separately. Requiring the
    origin alone to be exact already rules out a uniform tolerance of one hundredth. -/
theorem hundredth_tradeoff :
    let M := register true true
    M.Admits ∅ (1 / 100) ∧ (∃ w, ExactOn (M.score w) marked) ∧
      ¬ M.Admits {0} (1 / 100) ∧ ¬ M.Admits marked (1 / 100) := by
  have uniform := (uniform_held_optimum true _).mpr hundredth_between.1.le
  obtain ⟨w, _, pins⟩ := (exact_marks_optimum _).mpr le_rfl
  have origin : ¬ (register true true).Admits {0} (1 / 100) :=
    fun fit => hundredth_between.2.not_ge ((exact_origin_optimum _).mp fit)
  refine ⟨uniform, ⟨w, pins⟩, origin, ?_⟩
  rintro ⟨v, hv, fixed⟩
  exact origin ⟨v, hv, fun j hj => fixed j (by simp [Finset.mem_singleton.mp hj, marked])⟩

end Landfall.SixBit
