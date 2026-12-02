import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Tactic.NormNum

/-! The Borel real projective boundary as a measurable disjoint union: an ordinary
Borel real line and one point at infinity. No topology on the sum is used. -/
namespace Landfall.BoundaryLaw

open MeasureTheory Set Function
open scoped ENNReal

abbrev Boundary := ℝ ⊕ Unit
def infinity : Boundary := Sum.inr ()
def origin : Boundary := Sum.inl 0

noncomputable def translate : Boundary → Boundary := Sum.elim (fun x => Sum.inl (x+1)) (fun _ => infinity)
noncomputable def double : Boundary → Boundary := Sum.elim (fun x => Sum.inl (2*x)) (fun _ => infinity)
noncomputable def turn : Boundary → Boundary := Sum.elim
  (fun x => if x = 0 then infinity else Sum.inl (-1/x)) (fun _ => origin)

theorem measurable_translate : Measurable translate :=
  (measurable_inl.comp (measurable_id.add_const 1)).sumElim measurable_const

theorem measurable_double : Measurable double :=
  (measurable_inl.comp (measurable_const.mul measurable_id)).sumElim measurable_const

theorem measurable_turn : Measurable turn := by
  apply Measurable.sumElim _ measurable_const
  exact Measurable.ite (measurableSet_singleton (0:ℝ)) measurable_const
    (measurable_inl.comp (measurable_const.div measurable_id))

def cell (n : ℤ) : Set Boundary := Sum.inl '' Ico (n : ℝ) (n+1)

private theorem measurable_cell (n : ℤ) : MeasurableSet (cell n) := measurableSet_Ico.inl_image

private theorem mem_cell (x : ℝ) (n : ℤ) : Sum.inl x ∈ cell n ↔ ⌊x⌋ = n := by
  simp [cell, Int.floor_eq_iff]

private theorem infinity_outside (n : ℤ) : infinity ∉ cell n := by simp [cell, infinity]

private theorem translate_preimage (n : ℤ) : translate ⁻¹' cell (n+1) = cell n := by
  ext x
  cases x with
  | inl x => change Sum.inl (x+1) ∈ cell (n+1) ↔ Sum.inl x ∈ cell n
             simp only [mem_cell, Int.floor_add_one, add_left_inj]
  | inr u => exact iff_of_false (infinity_outside _) (infinity_outside _)

theorem cell_mass_eq (ν : Measure Boundary) (inv : ν.map translate = ν) (n : ℤ) :
    ν (cell n) = ν (cell 0) := by
  have step (m : ℤ) : ν (cell (m+1)) = ν (cell m) := by
    calc ν (cell (m+1)) = ν.map translate (cell (m+1)) := by rw [inv]
         _ = ν (cell m) := by rw [Measure.map_apply measurable_translate (measurable_cell (m+1)), translate_preimage]
  induction n using Int.induction_on with
  | zero => rfl
  | succ i ih => exact (step _).trans ih
  | pred i ih =>
    calc ν (cell (-↑i-1)) = ν (cell ((-↑i-1)+1)) := (step _).symm
         _ = ν (cell 0) := by rwa [sub_add_cancel]

private theorem cells_disjoint : Pairwise (Disjoint on cell) := by
  intro n m ne
  apply Set.disjoint_left.2
  rintro _ ⟨x, hx, rfl⟩ hm
  apply ne
  exact (Int.floor_eq_iff.mpr hx).symm.trans
    ((mem_cell x m).1 hm)

private theorem cells_cover : (⋃ n : ℤ, cell n) = {infinity}ᶜ := by
  ext x
  cases x with
  | inl x =>
    have mem := (mem_cell x ⌊x⌋).2 rfl
    simp [mem_iUnion.mpr ⟨_, mem⟩, infinity]
  | inr u => simp [infinity, cell]

/-- Finiteness rules out a positive common mass on the countable partition of ℝ. -/
theorem real_line_null (ν : Measure Boundary) [IsFiniteMeasure ν] (inv : ν.map translate = ν) :
    ν {infinity}ᶜ = 0 := by
  rw [← cells_cover, measure_iUnion cells_disjoint measurable_cell]
  simp_rw [cell_mass_eq ν inv]
  by_cases zero : ν (cell 0) = 0
  · simp [zero]
  · have total := measure_ne_top ν (⋃ n : ℤ, cell n)
    rw [measure_iUnion cells_disjoint measurable_cell] at total
    simp_rw [cell_mass_eq ν inv] at total
    exact False.elim (total (ENNReal.tsum_const_eq_top_of_ne_zero zero))

theorem translate_eq_dirac (ν : Measure Boundary) [IsProbabilityMeasure ν]
    (inv : ν.map translate = ν) : ν = Measure.dirac infinity := by
  have null {s : Set Boundary} (outside : infinity ∉ s) : ν s = 0 := by
    apply measure_mono_null _ (real_line_null ν inv)
    intro x hx hinf
    exact outside (Set.mem_singleton_iff.mp hinf ▸ hx)
  ext s hs
  by_cases h : infinity ∈ s
  · have sum := prob_add_prob_compl (μ := ν) hs
    rw [null (by simpa : infinity ∉ sᶜ), add_zero] at sum
    rw [sum, Measure.dirac_apply' _ hs]
    simp [h]
  · rw [null h, Measure.dirac_apply' _ hs]
    simp [h]

theorem turn_dirac_infinity : (Measure.dirac infinity).map turn = Measure.dirac origin :=
  Measure.map_dirac' measurable_turn infinity

theorem no_common_invariant (ν : Measure Boundary) [IsProbabilityMeasure ν] :
    ¬ (ν.map translate = ν ∧ ν.map turn = ν) := by
  rintro ⟨hu, hs⟩
  rw [translate_eq_dirac ν hu, turn_dirac_infinity] at hs
  have values := congrArg (fun μ : Measure Boundary => μ (cell 0)) hs
  rw [Measure.dirac_apply' _ (measurable_cell _), Measure.dirac_apply' _ (measurable_cell _)] at values
  have inside : origin ∈ cell 0 := (mem_cell 0 0).2 (by simp)
  simp [inside, infinity_outside] at values

/-- The space, measurable maps, both equivariances and both invariances are hypotheses. -/
theorem no_equivariant_probability {X : Type*} [MeasurableSpace X] (u s : X → X) (e : X → Boundary)
    (hu : Measurable u) (hs : Measurable s) (he : Measurable e)
    (eu : ∀ t, e (u t) = translate (e t)) (es : ∀ t, e (s t) = turn (e t))
    (μ : Measure X) [IsProbabilityMeasure μ] : ¬ (μ.map u = μ ∧ μ.map s = μ) := by
  rintro ⟨ui, si⟩
  have : IsProbabilityMeasure (μ.map e) := Measure.isProbabilityMeasure_map he.aemeasurable
  apply no_common_invariant (μ.map e)
  have transport (f : X → X) (g : Boundary → Boundary) (hf : Measurable f) (hg : Measurable g)
      (eq : ∀ t, e (f t) = g (e t)) (inv : μ.map f = μ) : (μ.map e).map g = μ.map e := by
    rw [Measure.map_map hg he, show g ∘ e = e ∘ f from (funext eq).symm,
      ← Measure.map_map he hf, inv]
  exact ⟨transport _ _ hu measurable_translate eu ui, transport _ _ hs measurable_turn es si⟩

noncomputable def twoAtoms : Measure Boundary :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac origin + Measure.dirac infinity)

theorem two_atoms_probability : IsProbabilityMeasure twoAtoms := by
  constructor
  simp only [twoAtoms, Measure.smul_apply, Measure.add_apply, measure_univ, smul_eq_mul,
    one_add_one_eq_two]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

theorem doubling_turn_control : twoAtoms.map double = twoAtoms ∧ twoAtoms.map turn = twoAtoms := by
  constructor
  · rw [twoAtoms, Measure.map_smul, Measure.map_add _ _ measurable_double,
      Measure.map_dirac' measurable_double, Measure.map_dirac' measurable_double]
    simp [double, origin, infinity]
  · rw [twoAtoms, Measure.map_smul, Measure.map_add _ _ measurable_turn,
      Measure.map_dirac' measurable_turn, Measure.map_dirac' measurable_turn]
    simp [turn, origin, infinity, add_comm]

end Landfall.BoundaryLaw
