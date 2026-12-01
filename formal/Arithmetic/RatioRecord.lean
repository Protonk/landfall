import Arithmetic.DepartureMass

/-! An alternative input to the receiver: the exact native ratio of a cell or piece. -/
namespace Landfall.RatioRecord

open Pulse (phaseWord word squareStep)

/-- With s = 1+u-a, this is the conditional mass from u to u+t*h for 0 ≤ t ≤ 1. -/
theorem initial_share (s h t : ℝ) (hs : 0 < s) (hh : 0 < h) :
    let r := (s+h)/s
    0 < Real.log r ∧ Real.logb 2 ((s+t*h)/s) / Real.logb 2 r =
      Real.log (1+t*(r-1)) / Real.log r := by
  dsimp only
  refine ⟨Real.log_pos ((one_lt_div hs).2 (by linarith)), ?_⟩
  rw [show (s+t*h)/s = 1+t*((s+h)/s-1) by field_simp; ring, Real.logb, Real.logb]
  exact div_div_div_cancel_right₀ (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne' _ _

def childRatio {K : Type*} [Field K] (r : K) (right : Bool) : K :=
  if right then 2*r/(1+r) else (1+r)/2

theorem halves (s h : ℝ) (hs : 0 < s) (hh : 0 < h) :
    let r := (s+h)/s
    (s+h/2)/s = childRatio r false ∧ (s+h)/(s+h/2) = childRatio r true ∧
    childRatio r false * childRatio r true = r := by
  dsimp [childRatio]
  have pos : 0 < s+(s+h) := by linarith
  constructor
  · field_simp; ring
  constructor
  · field_simp
    ring
  · field_simp

/-- Exact rational record for N = 2^d+j. -/
def fullRatio (N : ℕ) : ℚ := ((N:ℚ)+1)/N

theorem recover_index (N : ℕ) (hN : 0 < N) : 1/(fullRatio N-1) = (N:ℚ) := by
  have pos : (0:ℚ) < N := by exact_mod_cast hN
  unfold fullRatio
  field_simp
  ring

theorem cell_ratio (d j : ℕ) :
    SquareCarry.edge d (j+1) / SquareCarry.edge d j = (fullRatio (2^d+j) : ℝ) := by
  simp [SquareCarry.edge, fullRatio]
  field_simp
  ring

theorem child_index (d j : ℕ) (b : Bool) :
    2^(d+1) + (2*j+b.toNat) = 2*(2^d+j)+b.toNat := by rw [pow_succ]; ring

theorem indexed_child (N : ℕ) (hN : 0 < N) (b : Bool) :
    fullRatio (2*N+b.toNat) = childRatio (fullRatio N) b := by
  have pos : (0:ℚ) < N := by exact_mod_cast hN
  cases b <;> simp [fullRatio, childRatio] <;> field_simp <;> ring

theorem native_left (N : ℕ) (hN : 0 < N) :
    ((childRatio (fullRatio N) false : ℚ) : ℝ) = Pulse.nativeRatio N := by
  rw [← indexed_child N hN false]
  simp [fullRatio, Pulse.nativeRatio]

theorem shared_ratios (s : Bool) :
    let N := 2^1 + Reader.address (DepartureMass.entryWord s)
    let r := fullRatio N
    r = (if s then 3/2 else 4/3) ∧
    childRatio r false = (if s then 5/4 else 7/6) ∧
    DepartureMass.mass s (1/2) 1 = Real.logb 2 r ∧
    DepartureMass.mass s (1/2) (3/4) = Real.logb 2 (Pulse.nativeRatio N) := by
  cases s <;> norm_num [DepartureMass.entryWord, Reader.address, fullRatio, childRatio,
    Pulse.nativeRatio, (DepartureMass.interval_masses _).1, (DepartureMass.interval_masses _).2]

theorem share_from_record (a : Bool) (u h t : ℝ) (hs : 0 < 1+u-Departure.offset a) (hh : 0 < h) :
    let s := 1+u-Departure.offset a
    let r := (s+h)/s
    DepartureMass.mass a u (u+t*h) / DepartureMass.mass a u (u+h) =
      Real.log (1+t*(r-1)) / Real.log r := by
  dsimp only [DepartureMass.mass]
  rw [show 1+(u+t*h)-Departure.offset a = (1+u-Departure.offset a)+t*h by ring,
    show 1+(u+h)-Departure.offset a = (1+u-Departure.offset a)+h by ring]
  exact (initial_share _ h t hs hh).2

private theorem square_cast (r : ℚ) :
    squareStep (r : ℝ) = Prod.map id (fun q : ℚ => (q : ℝ)) (squareStep r) := by
  by_cases h : 2 ≤ r^2
  · have H : 2 ≤ (r:ℝ)^2 := by exact_mod_cast h
    simp [squareStep, h, H]
  · have H : ¬2 ≤ (r:ℝ)^2 := by exact_mod_cast h
    simp [squareStep, h, H]

private theorem word_cast (k : ℕ) (r : ℚ) :
    word squareStep k (r:ℝ) = word squareStep k r := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih => simp [word, square_cast, ih]

theorem read_ratio (k : ℕ) (r : ℚ) (hr : r ∈ Set.Ico 1 2) :
    word squareStep k r = phaseWord k (Real.logb 2 r) := by
  have range : (r:ℝ) ∈ Set.Ico 1 2 := ⟨by exact_mod_cast hr.1, by exact_mod_cast hr.2⟩
  rw [← word_cast, Pulse.phaseWord_normalized (Pulse.log_normalized range)]
  exact Pulse.square_word_eq_double range k

/-- Multiply the two supplied rational ratios, removing one whole turn if needed. -/
def readProduct (k : ℕ) (r s : ℚ) := word squareStep k (if 2 ≤ r*s then r*s/2 else r*s)

theorem product_pulses (k : ℕ) (r s : ℚ) (hr : r ∈ Set.Ico 1 2) (hs : s ∈ Set.Ico 1 2) :
    readProduct k r s = phaseWord k (Real.logb 2 r + Real.logb 2 s) := by
  have low : 1 ≤ r*s := one_le_mul_of_one_le_of_one_le hr.1 hs.1
  have high : r*s < 4 := by nlinarith [mul_lt_mul_of_pos_right hr.2 (zero_lt_one.trans_le hs.1), hs.2]
  have rp : (0:ℝ) < r := by exact_mod_cast zero_lt_one.trans_le hr.1
  have sp : (0:ℝ) < s := by exact_mod_cast zero_lt_one.trans_le hs.1
  rw [← Real.logb_mul rp.ne' sp.ne', readProduct]
  split
  next h =>
    rw [read_ratio _ _ (by constructor <;> linarith), Rat.cast_div, Rat.cast_mul,
      Rat.cast_ofNat, Real.logb_div (mul_pos rp sp).ne' (by norm_num), Real.logb_self_eq_one (by norm_num)]
    simp [phaseWord]
  next h => simpa using read_ratio k (r*s) ⟨low, lt_of_not_ge h⟩

theorem two_native_01 : readProduct 2 (5/4) (5/4) = [true, false] := by decide +kernel

end Landfall.RatioRecord
