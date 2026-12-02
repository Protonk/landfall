import ReportDeadline

/-! The sender can measure a relative phase. The receiver sets a scalar using
only the word. The announced target horizon is fixed before the motion. -/
namespace Landfall.PulseFeedback

open AfterRelease Rendezvous RefinedTravel ReportDeadline Pulse Join

/-- The sole input used to set the actuator's displacement. -/
def setting (w : List Bool) : ℚ := (Reader.address w : ℚ) / 2^w.length

theorem cast_setting (w : List Bool) : (setting w : ℝ) = lower w := by
  simp [setting,lower]

theorem word_cell {z : ℝ} (hz : z ∈ Set.Ico 0 1) (h : ℕ) :
    z ∈ cell (phaseWord h z) := by
  rw [← Int.fract_eq_self.mpr hz]
  have len : (phaseWord h z).length = h := word_length ..
  simpa only [Int.fract_fract,phaseWord] using
    (phaseWord_iff_cell (phaseWord h z) z).1 (by rw [len])

theorem cell_width (w : List Bool) :
    upper w = lower w + 1/(2:ℝ)^w.length := by unfold upper lower; exact add_div ..

/-- The word requests its own lower edge. In particular its address is the
floor of 2^h times the actual unwrapped gap. -/
theorem report_bounds {e : ℝ} (he : e ∈ Set.Ico 0 1) (h : ℕ) :
    let w := phaseWord h e
    Reader.address w = ⌊(2:ℝ)^h*e⌋₊ ∧
    0 ≤ (setting w : ℝ) ∧ (setting w : ℝ) ≤ e ∧ e-(setting w : ℝ) < 1/(2:ℝ)^h := by
  dsimp only
  have len : (phaseWord h e).length = h := word_length ..
  obtain ⟨lo,hi⟩ := word_cell he h
  rw [cell_width,len] at hi
  rw [cast_setting]
  refine ⟨?_,by unfold lower; positivity,lo,by linarith⟩
  rw [phaseWord_normalized he]
  exact (word_floor he h).2

def targetWord (k : ℕ) := word squareStep k (pegRatio (oldEnd/C0))

theorem target_sound (k : ℕ) : targetWord k = phaseWord k outer := by
  rw [targetWord,measured_peg.2.1,measured_legs.1]
  simpa using RatioRecord.read_ratio k (3/2) (by constructor <;> norm_num)

private theorem target_normal : outer ∈ Set.Ico 0 1 := by
  rw [measured_legs.1]
  exact log_normalized (by constructor <;> norm_num)

theorem target_off_grid (k j : ℕ) : (2:ℝ)^k*outer ≠ j := by
  intro grid
  rw [measured_legs.1] at grid
  have lo := powers_le_iff 3 2 (2^k) j (by decide) (by decide)
  have lt := powers_lt_iff 3 2 (2^k) j (by decide) (by decide)
  push_cast at lo lt
  have eq := le_antisymm (lo.mpr grid.ge) (le_of_not_gt (lt.not.mpr (by linarith)))
  have odd : Odd ((3:ℕ)^(2^k)) := (by decide : Odd (3:ℕ)).pow
  have even := ((by decide : Even (2:ℕ)).pow_of_ne_zero (by positivity : (2:ℕ)^k ≠ 0)).mul_left (2^j)
  exact (Nat.not_even_iff_odd.mpr odd) (eq ▸ even)

private theorem target_cell (k : ℕ) : outer ∈ cell (targetWord k) := by
  rw [target_sound]; exact word_cell target_normal k

theorem positive_clearance (k : ℕ) : lower (targetWord k) < outer := by
  apply lt_of_le_of_ne (target_cell k).1
  intro eq
  apply target_off_grid k (Reader.address (targetWord k))
  have len : (targetWord k).length = k := word_length ..
  unfold lower at eq
  rw [len,div_eq_iff (by positivity)] at eq
  linarith

/-- Decidable certificate checked on rational square-carry words, entirely
before the choice of partition. Search starts at k. -/
def ready (k h : ℕ) := decide (setting (targetWord k) + 1/(2:ℚ)^h ≤ setting (targetWord h))

theorem ready_iff (k h : ℕ) : ready k h = true ↔
    lower (targetWord k) + 1/(2:ℝ)^h ≤ lower (targetWord h) := by
  rw [ready,decide_eq_true_eq,← cast_setting,← cast_setting]
  simpa only [Rat.cast_add,Rat.cast_div,Rat.cast_pow,Rat.cast_one,Rat.cast_ofNat] using
    (Rat.cast_le (K := ℝ) (p := setting (targetWord k) + 1/(2:ℚ)^h) (q := setting (targetWord h))).symm

theorem clearance_exists (k : ℕ) : ∃ n, ready k (k+n) = true := by
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one
    (half_pos (sub_pos.mpr (positive_clearance k))) (by norm_num : (1/2:ℝ)<1)
  rw [one_div_pow] at hn
  have small := one_div_pow_le_one_div_pow_of_le (by norm_num : (1:ℝ)≤2) (Nat.le_add_left n k)
  have hi := (target_cell (k+n)).2
  rw [cell_width,show (targetWord (k+n)).length = k+n from word_length ..] at hi
  exact ⟨n,(ready_iff ..).2 (by linarith)⟩

/-- Computable least additional depth. Only the termination proof uses real numbers. -/
def depth (k : ℕ) : ℕ := k + Nat.find (clearance_exists k)

theorem clearance (k : ℕ) : lower (targetWord k) + 1/(2:ℝ)^depth k ≤ outer :=
  ((ready_iff ..).1 (Nat.find_spec (clearance_exists k))).trans (target_cell _).1

/-- This result names the controller's actual report and scalar. The target
word and the residual bound concern the position after applying that scalar. -/
theorem finite_deadline (k : ℕ) {g : ℝ} (lo : 0 ≤ outer-g) (hi : outer-g ≤ gap) :
    let report := phaseWord (depth k) (outer-g)
    let u : ℝ := setting report
    0 ≤ u ∧ u ≤ outer-g ∧ 0 ≤ outer-(g+u) ∧ outer-(g+u) < 1/(2:ℝ)^depth k ∧
      phaseWord k (g+u) = targetWord k := by
  dsimp only
  have norm : outer-g ∈ Set.Ico 0 1 := ⟨lo,by linarith [gap_short]⟩
  obtain ⟨_,pos,le,err⟩ := report_bounds norm (depth k)
  refine ⟨pos,le,by linarith,by linarith,?_⟩
  let final := g+(setting (phaseWord (depth k) (outer-g)) : ℝ)
  have inside : final ∈ cell (targetWord k) := by
    constructor
    · dsimp [final]; linarith [clearance k]
    · dsimp [final]; linarith [(target_cell k).2]
  have normalized : final ∈ Set.Ico 0 1 := by
    constructor
    · exact (show 0 ≤ lower (targetWord k) by unfold lower; positivity).trans inside.1
    · dsimp [final]; linarith [target_normal.2]
  have len : (targetWord k).length = k := word_length ..
  have correct := (phaseWord_iff_cell (targetWord k) final).2 (by rwa [Int.fract_eq_self.mpr normalized])
  rwa [len] at correct

/-- For any real refinement the observer may reverse the arrival, compose
it with the peg made from the issued piece, then send only its h pulses. -/
theorem every_refinement {P : Finset ℝ} (hp : (3/2:ℝ) ∈ P) (k : ℕ) :
    let g := gross P
    let w := phaseWord (depth k) (forwardAdjustment g (d0+d0))
    let u : ℝ := setting w
    0 ≤ u ∧ u ≤ outer-g ∧ 0 ≤ outer-(g+u) ∧ outer-(g+u) < 1/(2:ℝ)^depth k ∧
      phaseWord k (g+u) = targetWord k := by
  dsimp only
  obtain ⟨lo,hi⟩ := gap_bounds hp
  rw [double_issue,forwardAdjustment_phase,Int.fract_eq_self.mpr ⟨lo,by linarith [gap_short]⟩]
  exact finite_deadline k lo hi

end Landfall.PulseFeedback
