import Arithmetic.ClockFold

namespace Landfall.HalfGrid

open Suffix (pack Tail)
open WindowLaw ClockFold

theorem twice_half (e : ℕ) : half e + half e = 0 := by
  apply Fin.ext
  simp [Fin.val_add, half, pow_succ, Nat.mul_two]

theorem upper_pack {e : ℕ} (s : Tail e) : pack false s + half e = pack true s := by
  apply Fin.ext
  have bound := (pack true s).isLt
  simpa [Fin.val_add, pack, half, Nat.add_comm s.val] using Nat.mod_eq_of_lt bound

theorem opposite_answer {e : ℕ} (p : Cell e) (z : ℝ) :
    answer (p+half e) z = !answer p z := by
  obtain ⟨j,rfl⟩ := (windowShift_involutive e).surjective p
  have neg : -half e = half e := neg_eq_of_add_eq_zero_left (twice_half e)
  have shift : windowShift j + half e = windowShift (j+half e) := by
    unfold windowShift
    rw [sub_add_eq_sub_sub, sub_eq_add_neg (half e-j), neg]
  rw [shift, answer_window, answer_window, opposite_window]

/-- The peg numerators at a level of size 2H are exactly 0 through H-1. -/
def HalfLevels {ι κ : Type*} [Fintype ι] [Fintype κ] (w : ι → ℝ) (v : κ → ℝ) :
    (d : ℕ) → (ι → ℝ) → (κ → ℝ) → Prop
  | 0, _, _ => True
  | e+1, x, y =>
    (∀ p : Tail e, eventMass w (fun i => answer (pack false p) (x i)) =
      eventMass v (fun i => answer (pack false p) (y i))) ∧
      HalfLevels w v e (fun i => advance (x i)) (fun i => advance (y i))

private theorem complement_mass {ι : Type*} [Fintype ι] (w : ι → ℝ) (hit : ι → Bool) :
    eventMass w (fun i => !hit i) + eventMass w hit = ∑ i, w i := by
  simp only [eventMass, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : hit i = true <;> simp [h]

theorem supplies_levels {ι κ : Type*} [Fintype ι] [Fintype κ] (w : ι → ℝ) (v : κ → ℝ)
    (total : ∑ i, w i = ∑ i, v i) (d : ℕ) (x : ι → ℝ) (y : κ → ℝ)
    (h : HalfLevels w v d x y) : Levels w v d x y := by
  induction d generalizing x y with
  | zero => trivial
  | succ e ih =>
    obtain ⟨low,later⟩ := h
    refine ⟨?_,ih _ _ later⟩
    intro p
    obtain ⟨b,s,rfl⟩ := Suffix.address_cases p
    cases b
    · exact low s
    · simp only [← upper_pack, opposite_answer]
      linarith only [total, low s, complement_mass w (fun i => answer (pack false s) (x i)),
        complement_mass v (fun i => answer (pack false s) (y i))]

theorem reconstructs {ι κ : Type*} [Fintype ι] [Fintype κ] (w : ι → ℝ) (v : κ → ℝ)
    (total : ∑ i, w i = ∑ i, v i) (d : ℕ) (x : ι → ℝ) (y : κ → ℝ)
    (h : HalfLevels w v d x y) : mass d w x = mass d v y :=
  levels_reconstruct _ _ total _ _ _ (supplies_levels _ _ total _ _ _ h)

/-- Zero-based pulse index r, after a single registration on the original grid. -/
noncomputable def designated (d : ℕ) (p : Tail d) (r : ℕ) (z : ℝ) :=
  ((Registered.read d d p z).drop r).headD false

theorem first_designated {e : ℕ} (p : Cell e) (z : ℝ) :
    designated (e+1) p 0 z = answer p z := by
  have take : (Registered.read (e+1) (e+1) p z).take 1 = Registered.read 1 (e+1) p z :=
    Pulse.take_word _ (by omega) _
  simp only [designated, List.drop_zero, answer, ← take]
  cases Registered.read (e+1) (e+1) p z <;> rfl

theorem initial_registration {e : ℕ} (r : ℕ) (p : Tail e) (z : ℝ) :
    let peg := initialShift r (pack false p)
    peg.val = p.val ∧ designated (e+1+r) peg r z = answer (pack false p) (advance^[r] z) := by
  refine ⟨by simp [initial_shift_index,pack], ?_⟩
  unfold designated
  rw [registered_drop]
  exact first_designated _ _

/-- All settings here register once at the starting phase, before the clock advances. -/
theorem starting_reports_reconstruct {ι κ : Type*} [Fintype ι] [Fintype κ] (w : ι → ℝ) (v : κ → ℝ)
    (total : ∑ i, w i = ∑ i, v i) (d : ℕ) (x : ι → ℝ) (y : κ → ℝ)
    (reports : ∀ e r, e+1+r=d → ∀ p : Tail e,
      let peg := initialShift r (pack false p)
      eventMass w (fun j => designated (e+1+r) peg r (x j)) =
        eventMass v (fun j => designated (e+1+r) peg r (y j))) :
    mass d w x = mass d v y := by
  have levels (n r : ℕ) (hr : n+r=d) :
      HalfLevels w v n (fun j => advance^[r] (x j)) (fun j => advance^[r] (y j)) := by
    induction n generalizing r with
    | zero => trivial
    | succ e ih =>
      constructor
      · intro p
        simpa only [(initial_registration r p _).2] using reports e r hr p
      · simpa only [Function.iterate_succ_apply'] using ih (r+1) (by omega)
  exact reconstructs _ _ total _ _ _ (by simpa using levels d 0 (by omega))

/-- Count the settings consisting of a peg and a pulse index. -/
theorem settings_count (d : ℕ) : (∑ e ∈ Finset.range d, 2^e) + 1 = 2^d := by
  induction d with
  | zero => simp
  | succ d ih => rw [Finset.sum_range_succ, pow_succ]; omega

theorem distinct_pegs (d : ℕ) :
    (⋃ e ∈ Finset.range (d+1), Set.Iio (2^e : ℕ)) = Set.Iio (2^d : ℕ) := by
  ext p
  simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_Iio]
  constructor
  · rintro ⟨e,he,hp⟩
    exact hp.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  · exact fun hp => ⟨d,by omega,hp⟩

theorem complete_word_at_peg {e : ℕ} (p a b : Cell e) :
    Registered.read (e+1) (e+1) p (Registered.gridPhase _ a) =
    Registered.read (e+1) (e+1) p (Registered.gridPhase _ b) ↔ a=b := by
  refine ⟨fun h => ?_, by rintro rfl; rfl⟩
  have eq := congrArg Reader.address h
  simp only [Registered.read_address] at eq
  have val (k : Cell e) : Reader.address (Pulse.phaseWord (e+1) (Registered.gridPhase _ k)) = k.val :=
    congrArg Fin.val (cell_at_gridPhase k)
  have sum : a+p=b+p := Fin.ext (by simpa only [Fin.val_add, val] using eq)
  exact add_right_cancel sum

end Landfall.HalfGrid
