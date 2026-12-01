import Arithmetic.ReadingPair

/-! A released segment is read as one pulse per squaring. -/

namespace Landfall.Pulse

open SixBit (Machine)

abbrev state {σ : Type} (M : Machine σ) (p : List Bool) := Reader.stateAfter M.step 0 M.start p

/-- The affine coordinate of the prefix mark plus the accumulated charge. -/
noncomputable def logEstimate {σ : Type} (M : Machine σ) (w : Reader.Charge σ) (p : List Bool) : ℝ :=
  ReadingPair.mark p - 1 + Reader.run M.step w 0 M.start p

/-- The oriented difference of the two log estimates across an incoming 1. -/
noncomputable def segment {σ : Type} (M : Machine σ) (w : Reader.Charge σ) (p : List Bool) : ℝ :=
  logEstimate M w (p ++ [true]) - logEstimate M w p

theorem segment_readingPair {σ} (M : Machine σ) (w : Reader.Charge σ) (p : List Bool) :
    segment M w p = LastBit.spacing p.length + (ReadingPair.readingPair M w p).2 - (ReadingPair.readingPair M w p).1 := by
  simp only [segment, logEstimate, ReadingPair.mark, LastBit.edge_snoc, Bool.toNat_true, Nat.cast_one, one_mul,
    ReadingPair.readingPair]
  ring

theorem segment_charge {σ} (M : Machine σ) (w : Reader.Charge σ) (p : List Bool) :
    segment M w p = LastBit.spacing p.length + w p.length (state M p) true := by
  rw [segment_readingPair, ReadingPair.next_reading]
  ring

theorem merged_segment {σ} {M : Machine σ} (w : Reader.Charge σ) {p q : List Bool}
    (depth : p.length = q.length) (merge : state M p = state M q) : segment M w p = segment M w q := by
  rw [segment_charge, segment_charge, depth, merge]

theorem translated_segment (first last c : ℝ) : (last + c) - (first + c) = last - first := by ring

/-- Pulse one reads the initial value. Later pulses read only the preceding update. -/
def word {X : Type*} (step : X → Bool × X) : ℕ → X → List Bool
  | 0, _ => []
  | k + 1, x => let s := step x; s.1 :: word step k s.2

theorem word_length {X} (step : X → Bool × X) (k : ℕ) (x : X) : (word step k x).length = k := by
  induction k generalizing x <;> simp [word, *]

theorem take_word {X} (step : X → Bool × X) {i k : ℕ} (h : i ≤ k) (x : X) :
    (word step k x).take i = word step i x := by
  induction i generalizing k x with
  | zero => simp [word]
  | succ i ih =>
    cases k with
    | zero => omega
    | succ k => simp [word, ih (by omega : i ≤ k)]

/-- Equality at the binade edge emits 1. This same step is used in ordered field extensions. -/
def squareStep {K : Type*} [Field K] [LinearOrder K] (x : K) : Bool × K :=
  if 2 ≤ x ^ 2 then (true, x ^ 2 / 2) else (false, x ^ 2)

noncomputable def doubleStep (z : ℝ) : Bool × ℝ :=
  if 1 ≤ 2 * z then (true, 2 * z - 1) else (false, 2 * z)

theorem square_normalized {x : ℝ} (hx : x ∈ Set.Ico 1 2) : (squareStep x).2 ∈ Set.Ico 1 2 := by
  obtain ⟨lo, hi⟩ := hx
  have sqlo : 1 ≤ x ^ 2 := by nlinarith [sq_nonneg (x - 1)]
  have sqhi : x ^ 2 < 4 := by nlinarith [mul_pos (sub_pos.mpr hi) (by linarith : 0 < 2 + x)]
  unfold squareStep
  split <;> simp only [Set.mem_Ico] <;> constructor <;> linarith

theorem double_normalized {z : ℝ} (hz : z ∈ Set.Ico 0 1) : (doubleStep z).2 ∈ Set.Ico 0 1 := by
  obtain ⟨lo, hi⟩ := hz
  unfold doubleStep
  split <;> simp only [Set.mem_Ico] <;> constructor <;> linarith

theorem log_normalized {x : ℝ} (hx : x ∈ Set.Ico 1 2) : Real.logb 2 x ∈ Set.Ico 0 1 := by
  refine ⟨Real.logb_nonneg (by norm_num) hx.1, ?_⟩
  simpa [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using
    Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (lt_of_lt_of_le zero_lt_one hx.1) hx.2

theorem log_step {x : ℝ} (pos : 0 < x) :
    doubleStep (Real.logb 2 x) = ((squareStep x).1, Real.logb 2 (squareStep x).2) := by
  have test := Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 2) (pow_pos pos 2)
  rw [Real.logb_self_eq_one (by norm_num), Real.logb_pow, Nat.cast_ofNat] at test
  by_cases h : 2 ≤ x ^ 2
  · simp [doubleStep, squareStep, h, test.mpr h, Real.logb_div (pow_pos pos 2).ne' (by norm_num : (2 : ℝ) ≠ 0),
      Real.logb_pow]
  · have low : ¬1 ≤ 2 * Real.logb 2 x := test.not.mpr h
    simp only [doubleStep, squareStep, if_neg h, if_neg low, Real.logb_pow, Nat.cast_ofNat]

theorem square_word_eq_double {x : ℝ} (hx : x ∈ Set.Ico 1 2) (k : ℕ) :
    word squareStep k x = word doubleStep k (Real.logb 2 x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [word, log_step (lt_of_lt_of_le zero_lt_one hx.1), ih (square_normalized hx)]

theorem address_cons (b : Bool) (w : List Bool) :
    Reader.address (b :: w) = b.toNat * 2 ^ w.length + Reader.address w := by
  induction w using List.reverseRecOn with
  | nil => cases b <;> rfl
  | append_singleton w c ih =>
    change Reader.address ((b :: w) ++ [c]) = _
    rw [Reader.address_snoc, ih, Reader.address_snoc]
    simp [pow_succ]
    ring

private theorem phase_interval {z : ℝ} (hz : z ∈ Set.Ico 0 1) (k : ℕ) :
    let d : ℝ := Reader.address (word doubleStep k z)
    d ≤ 2 ^ k * z ∧ 2 ^ k * z < d + 1 := by
  induction k generalizing z with
  | zero => simpa [word, Reader.address] using hz
  | succ k ih =>
    obtain ⟨lo, hi⟩ := ih (double_normalized hz)
    have step : 2 * z = ((doubleStep z).1.toNat : ℝ) + (doubleStep z).2 := by
      unfold doubleStep
      split <;> simp
    have scaled : 2 ^ (k + 1) * z =
        (doubleStep z).1.toNat * (2 : ℝ) ^ k + 2 ^ k * (doubleStep z).2 := by
      rw [pow_succ]
      linarith only [congrArg (fun t : ℝ => 2 ^ k * t) step]
    simp only [word, address_cons, word_length, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [scaled]
    constructor <;> linarith

/-- A fixed-length output, including all leading zeros, encodes the lower endpoint of its phase cell. -/
theorem word_floor {z : ℝ} (hz : z ∈ Set.Ico 0 1) (k : ℕ) :
    (word doubleStep k z).length = k ∧ Reader.address (word doubleStep k z) = ⌊2 ^ k * z⌋₊ :=
  ⟨word_length .., ((Nat.floor_eq_iff (mul_nonneg (by positivity) hz.1)).mpr (phase_interval hz k)).symm⟩

/-- The first k doubling pulses of a real length taken as a phase on the log-circle. A full turn is one unit. -/
noncomputable def phaseWord (k : ℕ) (length : ℝ) : List Bool := word doubleStep k (Int.fract length)

theorem phaseWord_normalized {z : ℝ} (hz : z ∈ Set.Ico 0 1) (k : ℕ) :
    phaseWord k z = word doubleStep k z := by rw [phaseWord, Int.fract_eq_self.mpr hz]

/-- Equivalently, initialize a significand from the phase and square on every pulse.
The only inputs are the length and the clock. -/
theorem phaseWord_by_squaring (k : ℕ) (length : ℝ) :
    word squareStep k ((2 : ℝ) ^ Int.fract length) = phaseWord k length := by
  have norm : (2 : ℝ) ^ Int.fract length ∈ Set.Ico 1 2 :=
    ⟨Real.one_le_rpow (by norm_num) (Int.fract_nonneg _), by
      simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (Int.fract_lt_one length)⟩
  rw [square_word_eq_double norm, Real.logb_rpow (by norm_num) (by norm_num), phaseWord]

theorem phaseWord_of_interval {z : ℝ} (hz : z ∈ Set.Ico 0 1) (k : ℕ) (bits : List Bool)
    (len : bits.length = k)
    (cell : (Reader.address bits : ℝ) ≤ 2 ^ k * z ∧ 2 ^ k * z < (Reader.address bits : ℝ) + 1) :
    phaseWord k z = bits := by
  rw [phaseWord_normalized hz]
  apply Reader.address_injective_at_length ((word_length ..).trans len.symm)
  rw [(word_floor hz k).2]
  exact (Nat.floor_eq_iff (mul_nonneg (by positivity) hz.1)).mpr cell

noncomputable def nativeRatio (n : ℕ) : ℝ := (2 * (n : ℝ) + 1) / (2 * n)

theorem ratio_at_marks (p : List Bool) :
    ReadingPair.mark (p ++ [true]) / ReadingPair.mark p = nativeRatio (2 ^ p.length + Reader.address p) := by
  simp [ReadingPair.mark, Reader.address_snoc, SquareCarry.edge, nativeRatio, pow_succ]
  field_simp
  ring

theorem ratio_normalized {n : ℕ} (hn : 0 < n) : nativeRatio n ∈ Set.Ico 1 2 := by
  have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have pos : 0 < 2 * (n : ℝ) := by linarith
  exact ⟨(le_div_iff₀ pos).mpr (by linarith), (div_lt_iff₀ pos).mpr (by linarith)⟩

noncomputable def reference (k : ℕ) (p : List Bool) : List Bool :=
  word squareStep k (nativeRatio (2 ^ p.length + Reader.address p))

theorem reference_log (k : ℕ) (p : List Bool) :
    reference k p = phaseWord k (Real.logb 2 (ReadingPair.mark (p ++ [true]) / ReadingPair.mark p)) := by
  have h := ratio_normalized (show 0 < 2 ^ p.length + Reader.address p by positivity)
  rw [ratio_at_marks, phaseWord_normalized (log_normalized h)]
  exact square_word_eq_double h k

def Agrees {σ} (M : Machine σ) (w : Reader.Charge σ) (p : List Bool) (k : ℕ) : Prop :=
  phaseWord k (segment M w p) = reference k p

theorem agrees_shorter {σ} {M : Machine σ} {w : Reader.Charge σ} {p : List Bool} {i k : ℕ}
    (h : i ≤ k) (fit : Agrees M w p k) : Agrees M w p i := by
  simpa only [Agrees, phaseWord, reference, take_word _ h] using congrArg (List.take i) fit

/-- Integer powers cross-multiplied at a phase endpoint. The lower edge includes equality. -/
theorem powers_le_iff (a b N d : ℕ) (ha : 0 < a) (hb : 0 < b) :
    2 ^ d * b ^ N ≤ a ^ N ↔ (d : ℝ) ≤ N * Real.logb 2 ((a : ℝ) / b) := by
  have aPos : 0 < (a : ℝ) := by exact_mod_cast ha
  have bPos : 0 < (b : ℝ) := by exact_mod_cast hb
  have logs := Real.logb_le_logb (by norm_num : (1 : ℝ) < 2)
    (pow_pos (by norm_num : (0 : ℝ) < 2) d) (pow_pos (div_pos aPos bPos) N)
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, Real.logb_pow] at logs
  rw [logs, div_pow, le_div_iff₀ (pow_pos bPos N)]
  exact_mod_cast Iff.rfl

theorem powers_lt_iff (a b N d : ℕ) (ha : 0 < a) (hb : 0 < b) :
    2 ^ d * b ^ N < a ^ N ↔ (d : ℝ) < N * Real.logb 2 ((a : ℝ) / b) := by
  have aPos : 0 < (a : ℝ) := by exact_mod_cast ha
  have bPos : 0 < (b : ℝ) := by exact_mod_cast hb
  have logs := Real.logb_lt_logb_iff (by norm_num : (1 : ℝ) < 2)
    (pow_pos (by norm_num : (0 : ℝ) < 2) d) (pow_pos (div_pos aPos bPos) N)
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, Real.logb_pow] at logs
  rw [logs, div_pow, lt_div_iff₀ (pow_pos bPos N)]
  exact_mod_cast Iff.rfl

/-- A native reference word can be checked by two integer comparisons, with no log oracle. -/
theorem square_word_of_powers (a b : ℕ) (hb : 0 < b) (hab : b ≤ a) (upper : a < 2 * b)
    (bits : List Bool) (k : ℕ) (len : bits.length = k)
    (lo : 2 ^ (Reader.address bits) * b ^ (2 ^ k) ≤ a ^ (2 ^ k))
    (hi : a ^ (2 ^ k) < 2 ^ (Reader.address bits + 1) * b ^ (2 ^ k)) :
    word squareStep k ((a : ℝ) / b) = bits := by
  have bp : (0 : ℝ) < b := by exact_mod_cast hb
  have norm : (a : ℝ) / b ∈ Set.Ico 1 2 := by
    constructor
    · rw [le_div_iff₀ bp, one_mul]; exact_mod_cast hab
    · rw [div_lt_iff₀ bp]; exact_mod_cast upper
  rw [square_word_eq_double norm]
  apply Reader.address_injective_at_length ((word_length ..).trans len.symm)
  rw [(word_floor (log_normalized norm) k).2, Nat.floor_eq_iff (mul_nonneg (by positivity) (log_normalized norm).1)]
  have low := (powers_le_iff a b (2 ^ k) _ (hb.trans_le hab) hb).mp lo
  have high := lt_of_not_ge (fun h => hi.not_ge ((powers_le_iff a b (2 ^ k) _ (hb.trans_le hab) hb).mpr h))
  exact_mod_cast And.intro low high

end Landfall.Pulse
