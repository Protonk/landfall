import Arithmetic.CarryClock
import FeedbackRegisters

/-! The producer can replay a represented cursor. The receiver gets only
two root-relative registers, with the carries 0 and 1 of this encounter. -/
namespace Landfall.StrideReport

open FeedbackRegisters

def sameValue (a b : Register) : Bool := decide (a.power^b.scale = b.power^a.scale)

theorem sameValue_iff {a b : Register} (ha : Valid a) (hb : Valid b) :
    sameValue a b = true ↔ value a = value b := by
  let d := difference a b
  have hd : Valid d := valid_difference ha hb
  have dz : d.power = 1 ↔ value d = 0 := by
    constructor
    · intro eq
      simp [value, eq]
    · intro eq
      have nz : (d.scale : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.2.ne'
      have logzero := (div_eq_zero_iff.mp eq).resolve_right nz
      have pos : 0 < (d.power : ℝ) := by exact_mod_cast hd.1
      exact_mod_cast Real.eq_one_of_pos_of_logb_eq_zero (by norm_num : (1:ℝ)<2) pos logzero
  rw [value_difference ha hb] at dz
  simpa [sameValue, d, difference, div_eq_one_iff_eq (pow_pos hb.1 _).ne', sub_eq_zero] using dz

structure Report where
  first : Register
  second : Register

def verdict (r : Report) : Bool :=
  sameValue r.first (append (difference r.second r.first) ⟨2,1⟩)

theorem verdict_iff {r : Report} (h₁ : Valid r.first) (h₂ : Valid r.second) :
    verdict r = true ↔ 2 * value r.first = 1 + value r.second := by
  have one : Valid ⟨2,1⟩ := by unfold Valid; decide +kernel
  rw [verdict, sameValue_iff h₁ (valid_append (valid_difference h₂ h₁) one),
    value_append (valid_difference h₂ h₁) one, value_difference h₂ h₁]
  have turn : value ⟨2,1⟩ = 1 := by norm_num [value, Real.logb_self_eq_one]
  rw [turn]
  constructor <;> intro h <;> linarith

section Replay
variable {σ : Type} (step : ℕ → σ → Bool → σ) (root : σ) (stored : σ → Register)

/-- Both native addresses start from the retained cursor in the same installation. -/
def atAddress (word : List Bool) := stored (Reader.stateAfter step 0 root word)

def publish : Report :=
  ⟨difference (atAddress step root stored [true]) (stored root),
   difference (atAddress step root stored [false,false,true]) (stored root)⟩

theorem replay_verdict (valid : ∀ word, Valid (atAddress step root stored word)) :
    verdict (publish step root stored) = true ↔
      2 * (value (atAddress step root stored [true]) - value (stored root)) =
        1 + (value (atAddress step root stored [false,false,true]) - value (stored root)) := by
  have root_ok : Valid (stored root) := valid []
  have relative (word : List Bool) :
      value (difference (atAddress step root stored word) (stored root)) =
      value (atAddress step root stored word) - value (stored root) :=
    value_difference (valid word) root_ok
  exact (verdict_iff (r := publish step root stored)
    (valid_difference (valid _) root_ok) (valid_difference (valid _) root_ok)).trans (by
      simp only [publish, relative])

/-- Identify the stored readings at the three physical marks. The fixed root
offset cancels before the two measured strides are compared. -/
theorem walk_verdict (valid : ∀ word, Valid (atAddress step root stored word)) (f : ℝ → ℝ)
    (start : value (stored root) = f 1)
    (first : value (atAddress step root stored [true]) = f (3/2))
    (second : value (atAddress step root stored [false,false,true]) = f (9/8)) :
    verdict (publish step root stored) = true ↔
      CarryClock.stride f (3/2) (CarryClock.orbit (3/2) 0) =
      CarryClock.stride f (3/2) (CarryClock.orbit (3/2) 1) := by
  rw [replay_verdict step root stored valid, start, first, second,
    (CarryClock.first_strides f).1, (CarryClock.first_strides f).2]
  constructor <;> intro h <;> linarith

end Replay

/-- An integer cell index can include a whole turn, or be negative. -/
def edge (p : ℕ) (j : ℤ) : Register := ⟨(2:ℚ)^j, 2^p⟩

private theorem edge_valid (p : ℕ) (j : ℤ) : Valid (edge p j) :=
  ⟨zpow_pos (by norm_num) _, pow_pos (by decide) _⟩

private theorem edge_value (p : ℕ) (j : ℤ) : value (edge p j) = (j:ℝ)/2^p := by
  simp only [value, edge, Rat.cast_zpow, Rat.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat]
  rw [← Real.rpow_intCast, Real.logb_rpow (by norm_num) (by norm_num)]

private theorem power_le {a b : Register} (ha : Valid a) (hb : Valid b) :
    (difference a b).power ≤ 1 ↔ value a ≤ value b := by
  let d := difference a b
  have hd : Valid d := valid_difference ha hb
  have pos : 0 < (d.power : ℝ) := by exact_mod_cast hd.1
  have scale : 0 < (d.scale : ℝ) := Nat.cast_pos.mpr hd.2
  calc
    d.power ≤ 1 ↔ (d.power:ℝ) ≤ 1 := by exact_mod_cast Iff.rfl
    _ ↔ Real.logb 2 (d.power:ℝ) ≤ 0 := (Real.logb_nonpos_iff (by norm_num) pos).symm
    _ ↔ value d ≤ 0 := by rw [value, div_le_iff₀ scale, zero_mul]
    _ ↔ value a ≤ value b := by rw [value_difference ha hb, sub_nonpos]

/-- The producer or verifier can check membership using rational powers alone. -/
def cellCheck (r : Register) (p : ℕ) (j : ℤ) : Bool :=
  decide ((difference (edge p j) r).power ≤ 1 ∧ ¬ (difference (edge p (j+1)) r).power ≤ 1)

theorem cellCheck_iff {r : Register} (valid : Valid r) (p : ℕ) (j : ℤ) :
    cellCheck r p j = true ↔ (j:ℝ)/2^p ≤ value r ∧ value r < ((j:ℝ)+1)/2^p := by
  simp only [cellCheck, decide_eq_true_eq, power_le (edge_valid p _) valid, edge_value,
    not_le, Int.cast_add, Int.cast_one]

end Landfall.StrideReport

#print axioms Landfall.StrideReport.sameValue_iff
#print axioms Landfall.StrideReport.verdict_iff
#print axioms Landfall.StrideReport.replay_verdict
#print axioms Landfall.StrideReport.walk_verdict
#print axioms Landfall.StrideReport.cellCheck_iff
