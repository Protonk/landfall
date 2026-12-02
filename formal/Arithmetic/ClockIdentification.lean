import Arithmetic.AnchoredFit
import Arithmetic.SquareCarry

namespace Landfall.ClockIdentification

noncomputable def reflected (x : ℝ) := 2 * (x-1) - Real.logb 2 x

theorem normalized : reflected 1 = 0 ∧ reflected 2 = 1 := by
  norm_num [reflected, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]

theorem increasing : StrictMonoOn reflected (Set.Icc 1 2) := by
  intro x hx y hy hxy
  have xpos : 0 < x := zero_lt_one.trans_le hx.1
  have ypos : 0 < y := xpos.trans hxy
  have gt : 1 < y/x := (one_lt_div xpos).2 hxy
  have slope := Real.log_lt_sub_one_of_pos (div_pos ypos xpos) gt.ne'
  rw [Real.log_div ypos.ne' xpos.ne'] at slope
  have dx : y/x - 1 ≤ y-x := by
    rw [sub_le_iff_le_add, div_le_iff₀ xpos]
    nlinarith [mul_nonneg (sub_nonneg.mpr hxy.le) (sub_nonneg.mpr hx.1)]
  have lower := Real.one_sub_inv_le_log_of_pos (by norm_num : 0 < (2 : ℝ))
  have twice : 1 ≤ 2 * Real.log 2 := by norm_num at lower; linarith
  have grow := mul_le_mul_of_nonneg_left twice (sub_nonneg.mpr hxy.le)
  have secant : Real.log y - Real.log x < (2 * (y-x)) * Real.log 2 := by
    linarith only [slope, dx, grow]
  have h := (div_lt_iff₀ (Real.log_pos (by norm_num : 1 < (2 : ℝ)))).2 secant
  rw [sub_div] at h
  unfold reflected Real.logb
  linarith

def negateCharges (c : Charges) : Charges := ⟨fun u => -c.row u, fun v => -c.col v⟩

noncomputable def reflectedTarget (p : Probes) (a b : ℝ) : Table :=
  fun u v => let z := p.sample a b u v; reflected z - (z-1)

theorem negated_error (p : Probes) (a b : ℝ) (c : Charges) (u v : Bool) :
    reflectedTarget p a b u v - (negateCharges c).score u v =
      -(p.target a b u v - c.score u v) := by
  unfold reflectedTarget reflected Probes.target correction negateCharges Charges.score
  ring

theorem negated_fit (p : Probes) (a b : ℝ) (c : Charges) (τ : ℝ) :
    Fits (reflectedTarget p a b) (negateCharges c).score τ ↔ Fits (p.target a b) c.score τ := by
  simp only [Fits, negated_error, abs_neg]

private theorem twice (c : Charges) : negateCharges (negateCharges c) = c := by
  cases c; simp [negateCharges]

theorem same_partition_tolerances {n : ℕ} (P : Partition n) (p : Probes) (τ : ℝ) :
    (∃ c : Fin n → Charges, ∀ j, Fits (reflectedTarget p (P.vertex j.castSucc) (P.vertex j.succ)) (c j).score τ)
      ↔ P.Admits p τ := by
  constructor <;> rintro ⟨c,h⟩ <;> refine ⟨fun j => negateCharges (c j), fun j => ?_⟩
  · exact (negated_fit ..).1 (by simpa only [twice] using h j)
  · exact (negated_fit ..).2 (h j)

/-- The same raw endpoint and gluing requirements, applied to the reflected clock. -/
def ReflectedAnchors {n : ℕ} (P : Partition n) (τ : ℝ) (e : Fin (n+1) → ℝ) (c : Fin n → Charges) :=
  e 0=0 ∧ e (Fin.last n)=0 ∧ ∀ j,
    let t := reflectedTarget FittedMarks.midpoint (P.vertex j.castSucc) (P.vertex j.succ)
    Fits t (c j).score τ ∧ (c j).score false false = t false false + e j.castSucc ∧
      (c j).score true true = t true true + e j.succ

theorem reflected_anchors {n : ℕ} (P : Partition n) (τ : ℝ) (e : Fin (n+1) → ℝ) (c : Fin n → Charges) :
    ReflectedAnchors P τ (fun k => -e k) (fun j => negateCharges (c j)) ↔ AnchoredFit.Realizes P τ e c := by
  have neg (p : Probes) (a b : ℝ) (u v : Bool) :
      reflectedTarget p a b u v = -p.target a b u v := by
    unfold reflectedTarget reflected Probes.target correction; ring
  simp only [ReflectedAnchors, AnchoredFit.Realizes, AnchoredFit.target, neg_eq_zero]
  simp only [negated_fit]
  simp only [neg, negateCharges, Charges.score, ← neg_add, neg_inj]

theorem reflected_vertices {n : ℕ} (P : Partition n) (p : Probes) (c : Fin n → Charges)
    (hn : 0<n) (cover : p.α+p.β=1)
    (fit : ∀ j, Fits (reflectedTarget p (P.vertex j.castSucc) (P.vertex j.succ)) (c j).score
      (p.loss (Partition.commonRatio n-1))) (j : Fin n) (side : Bool) :
    FittedMarks.relative P p c hn j side side = reflected (P.vertex (if side then j.succ else j.castSucc)) := by
  let neg := fun j => negateCharges (c j)
  have fitL : FittedMarks.OptimalFit P p neg := fun j =>
    (negated_fit p _ _ (neg j) _).1 (by simpa [neg, twice] using fit j)
  have logs := (FittedMarks.relative_vertices P p neg hn fitL cover j side).1
  have shift (i : Fin n) (s : Bool) :
      FittedMarks.placed P p c i s s + FittedMarks.placed P p neg i s s =
      2 * (P.vertex (if s then i.succ else i.castSucc) - 1) := by
    unfold FittedMarks.placed FittedMarks.reading
    rw [FittedMarks.diagonal_sample p cover]
    cases s <;> simp [neg, negateCharges, Charges.score] <;> ring
  have start := shift ⟨0,hn⟩ false
  change _ + _ = 2*(P.vertex 0-1) at start
  rw [P.first] at start
  unfold FittedMarks.relative at *
  unfold reflected
  linarith only [logs, shift j side, start]

theorem halfway :
    Real.logb 2 (Real.sqrt 2) = 1/2 ∧
    reflected (Real.sqrt 2) = 2 * Real.sqrt 2 - 5/2 ∧ reflected (Real.sqrt 2) < 1/2 := by
  have half : Real.logb 2 (Real.sqrt 2) = 1/2 := by
    rw [Real.logb, Real.log_sqrt (by norm_num)]
    field_simp [(Real.log_pos (by norm_num : 1 < (2 : ℝ))).ne']
  refine ⟨half, ?_, ?_⟩ <;> rw [reflected, half]
  · ring
  · have small : Real.sqrt 2 < 3/2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
    linarith

/-- Twice the signed vertical midpoint defect on an actual native dyadic cell. -/
noncomputable def defect (f : ℝ → ℝ) (n j : ℕ) :=
  2*f (SquareCarry.edge (n+1) (2*j+1))-f (SquareCarry.edge n j)-f (SquareCarry.edge n (j+1))

private theorem even_edge (n j : ℕ) : SquareCarry.edge (n+1) (2*j) = SquareCarry.edge n j := by
  simp [SquareCarry.edge,pow_succ]; ring

theorem signed_grid (f : ℝ → ℝ) (left : f 1=0) (right : f 2=1)
    (signed : ∀ n j, j<2^n → defect f n j = defect (Real.logb 2) n j)
    (n j : ℕ) (bound : j≤2^n) : f (SquareCarry.edge n j) = Real.logb 2 (SquareCarry.edge n j) := by
  induction n generalizing j with
  | zero =>
    norm_num at bound
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    all_goals norm_num [SquareCarry.edge, left, right, Real.logb_self_eq_one (by norm_num : (1:ℝ)<2)]
  | succ n ih =>
    rw [pow_succ] at bound
    obtain ⟨k,rfl|rfl⟩ : ∃ k, j=2*k ∨ j=2*k+1 := ⟨j/2,by omega⟩
    · rw [even_edge]; exact ih k (by omega)
    · have eq := signed n k (by omega)
      unfold defect at eq
      rw [ih k (by omega), ih (k+1) (by omega)] at eq
      linarith

open Filter Topology in
theorem signed_identifies (f : ℝ → ℝ) (cont : ContinuousOn f (Set.Icc 1 2)) (left : f 1=0) (right : f 2=1)
    (signed : ∀ n j, j<2^n → defect f n j = defect (Real.logb 2) n j) :
    Set.EqOn f (Real.logb 2) (Set.Icc 1 2) := by
  intro x hx
  let idx := fun n : ℕ => ⌊(x-1)*(2:ℝ)^n⌋₊
  let grid := fun n => SquareCarry.edge n (idx n)
  have lim := (tendsto_nat_floor_mul_div_atTop (sub_nonneg.mpr hx.1)).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2))
  have conv : Tendsto grid atTop (𝓝 x) := by
    have h := (tendsto_const_nhds (x := (1:ℝ))).add lim
    simpa [grid,idx,SquareCarry.edge,Function.comp_def] using h
  have bd (n : ℕ) : idx n ≤ 2^n := by
    apply Nat.floor_le_of_le
    push_cast
    exact mul_le_of_le_one_left (by positivity) (by linarith only [hx.2])
  have within : Tendsto grid atTop (𝓝[Set.Icc 1 2] x) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨conv,Eventually.of_forall fun n => ?_⟩
    have hn : (idx n : ℝ) ≤ (2:ℝ)^n := by exact_mod_cast bd n
    constructor
    · exact le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _) (by positivity))
    · change 1 + idx n/(2:ℝ)^n ≤ 2
      linarith only [(div_le_one (by positivity : 0<(2:ℝ)^n)).2 hn]
  have same : f ∘ grid = Real.logb 2 ∘ grid := funext fun n => signed_grid f left right signed n _ (bd n)
  have hf := (cont x hx).tendsto.comp within
  rw [same] at hf
  exact tendsto_nhds_unique hf ((Real.continuousAt_logb (zero_lt_one.trans_le hx.1).ne').tendsto.comp conv)

end Landfall.ClockIdentification
