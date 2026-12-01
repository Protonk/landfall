import Arithmetic.Pulse

namespace Landfall.PulseHorizon

open Pulse
open SixBit (Machine)

/-- The k-bit address of the reference length for the j-th depth-m mark. -/
noncomputable def bucket (m k j : ℕ) : ℕ := ⌊2 ^ k * Real.logb 2 (nativeRatio (2 ^ m + j))⌋₊

private theorem phase_norm (m j : ℕ) : Real.logb 2 (nativeRatio (2 ^ m + j)) ∈ Set.Ico 0 1 :=
  log_normalized (ratio_normalized (by positivity))

theorem reference_bucket (k : ℕ) (p : List Bool) :
    Reader.address (reference k p) = bucket p.length k (Reader.address p) := by
  rw [reference, square_word_eq_double (ratio_normalized (by positivity))]
  exact (word_floor (phase_norm ..) _).2

theorem agrees_iff_bucket {σ} (M : Machine σ) (w : Reader.Charge σ) (p : List Bool) (k : ℕ) :
    Agrees M w p k ↔ ⌊2 ^ k * Int.fract (segment M w p)⌋₊ = bucket p.length k (Reader.address p) := by
  have delivered : Reader.address (phaseWord k (segment M w p)) = _ :=
    (word_floor ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ k).2
  rw [← delivered, ← reference_bucket]
  exact ⟨congrArg Reader.address, Reader.address_injective_at_length (by simp [phaseWord, reference, word_length])⟩

private theorem bucket_lt (m k j : ℕ) : bucket m k j < 2 ^ k := by
  unfold bucket
  apply (Nat.floor_lt (mul_nonneg (by positivity) (phase_norm m j).1)).mpr
  push_cast
  simpa using mul_lt_mul_of_pos_left (phase_norm m j).2 (by positivity : (0 : ℝ) < 2 ^ k)

/-- A dyadic strictly inside the half-open cell, also for the empty word. -/
noncomputable def midpoint (k d : ℕ) : ℝ := (2 * (d : ℝ) + 1) / 2 ^ (k + 1)

private theorem midpoint_cell {k d : ℕ} (h : d < 2 ^ k) :
    midpoint k d ∈ Set.Ico 0 1 ∧ ⌊2 ^ k * midpoint k d⌋₊ = d := by
  have bound : (d : ℝ) + 1 ≤ 2 ^ k := by exact_mod_cast h
  have pos : (0 : ℝ) < 2 ^ k := by positivity
  have val : 2 ^ k * midpoint k d = (d : ℝ) + 1 / 2 := by
    unfold midpoint
    rw [pow_succ]
    field_simp
  have norm : midpoint k d ∈ Set.Ico 0 1 := by
    constructor
    · unfold midpoint; positivity
    · unfold midpoint
      rw [div_lt_one (by positivity), pow_succ]
      linarith
  refine ⟨norm, ?_⟩
  rw [val, Nat.floor_eq_iff (by positivity)]
  constructor <;> linarith

def Correct {σ} (M : Machine σ) (w : Reader.Charge σ) (m k : ℕ) : Prop :=
  ∀ p : List Bool, p.length = m → Agrees M w p k

def ConstantOnStates {σ} (M : Machine σ) (m k : ℕ) : Prop :=
  ∀ p q : List Bool, p.length = m → q.length = m → state M p = state M q →
    bucket m k (Reader.address p) = bucket m k (Reader.address q)

/-- One offline weighting for all prefixes at this depth and horizon. Only the charge
on the known layer and the actual 1 needs to read the incoming state. -/
theorem weighting_iff {σ} (M : Machine σ) (m k : ℕ) :
    (∃ w, Correct M w m k) ↔ ConstantOnStates M m k := by
  constructor
  · rintro ⟨w, fit⟩ p q hp hq merge
    have same := merged_segment w (hp.trans hq.symm) merge
    have eq := (fit p hp).symm.trans ((congrArg (phaseWord k) same).trans (fit q hq))
    simpa only [reference_bucket, hp, hq] using congrArg Reader.address eq
  · intro constant
    classical
    let label (s : σ) := if h : ∃ p, p.length = m ∧ state M p = s
      then bucket m k (Reader.address h.choose) else 0
    have lookup (p : List Bool) (hp : p.length = m) : label (state M p) = bucket m k (Reader.address p) := by
      have hit : ∃ q, q.length = m ∧ state M q = state M p := ⟨p, hp, rfl⟩
      simp only [label, dif_pos hit]
      exact constant _ _ hit.choose_spec.1 hp hit.choose_spec.2
    let w : Reader.Charge σ := fun i s b =>
      if i = m ∧ b then midpoint k (label s) - LastBit.spacing m else 0
    refine ⟨w, fun p hp => ?_⟩
    rw [agrees_iff_bucket, segment_charge, hp]
    simp only [w, and_self, if_true, lookup _ hp, add_sub_cancel]
    obtain ⟨norm, code⟩ := midpoint_cell (bucket_lt m k (Reader.address p))
    rwa [Int.fract_eq_self.mpr norm]

private theorem ratio_add {n : ℕ} (hn : 0 < n) : nativeRatio n = 1 + 1 / (2 * (n : ℝ)) := by
  have pos : (0 : ℝ) < n := by exact_mod_cast hn
  unfold nativeRatio
  field_simp

/-- The whole range of native log lengths fits strictly below one depth-m mesh unit. -/
theorem log_ratio_lt_mesh (m j : ℕ) : Real.logb 2 (nativeRatio (2 ^ m + j)) < 1 / 2 ^ m := by
  let n := 2 ^ m + j
  have posM : 0 < (2 : ℝ) ^ m := by positivity
  have leN : (2 : ℝ) ^ m ≤ n := by simp [n]
  have posN := posM.trans_le leN
  have pos : 0 < 1 / (2 * (n : ℝ)) := by positivity
  have ln := Real.log_lt_sub_one_of_pos (by linarith : 0 < 1 + 1 / (2 * (n : ℝ))) (ne_of_gt (by linarith))
  have frac := one_div_le_one_div_of_le (by positivity : 0 < 2 * (2 : ℝ) ^ m)
    (mul_le_mul_of_nonneg_left leN (by norm_num : (0 : ℝ) ≤ 2))
  have small : Real.log (1 + 1 / (2 * (n : ℝ))) * (2 * 2 ^ m) < 1 :=
    (lt_div_iff₀ (by positivity)).mp (by linarith only [ln, frac])
  have logtwo := Real.lt_log_one_add_of_pos (by norm_num : (0 : ℝ) < 1)
  norm_num at logtwo
  change Real.logb 2 (nativeRatio n) < _
  rw [ratio_add (by dsimp [n]; positivity), Real.logb, div_lt_div_iff₀ (Real.log_pos (by norm_num)) posM]
  linarith

/-- At depth m + 1, every horizon shorter than twice the depth has at most 2^m possible words. -/
theorem bucket_lt_half (m k j : ℕ) (hk : k < 2 * (m + 1)) : bucket (m + 1) k j < 2 ^ m := by
  have powers : (2 : ℝ) ^ k ≤ 2 ^ m * 2 ^ (m + 1) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have scale := mul_lt_mul_of_pos_left (log_ratio_lt_mesh (m + 1) j) (by positivity : (0 : ℝ) < 2 ^ k)
  unfold bucket
  apply (Nat.floor_lt (mul_nonneg (by positivity) (phase_norm ..).1)).mpr
  push_cast
  apply scale.trans_le
  rw [mul_one_div, div_le_iff₀ (by positivity)]
  exact powers

theorem adjacent_ratio {n : ℕ} (hn : 0 < n) :
    nativeRatio n / nativeRatio (n + 1) = 1 + 1 / ((n : ℝ) * (2 * n + 3)) := by
  have pos : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [nativeRatio, Nat.cast_add_one]
  field_simp
  ring

private theorem pulse_power (m : ℕ) : 2 ^ (2 * m + 3) = 8 * (2 ^ m) ^ 2 := by
  rw [pow_add, show 2 * m = m * 2 by omega, pow_mul]
  ring

/-- Bernoulli separates even the closest adjacent native phases by more than one code unit. -/
theorem adjacent_gap (m j : ℕ) (hj : j + 1 < 2 ^ m) :
    1 < (2 : ℝ) ^ (2 * m + 3) * (Real.logb 2 (nativeRatio (2 ^ m + j)) - Real.logb 2 (nativeRatio (2 ^ m + j + 1))) := by
  let n := 2 ^ m + j
  let N := 2 ^ (2 * m + 3)
  have hn : 0 < n := by dsimp [n]; positivity
  have hden : n * (2 * n + 3) < N := by
    change n * (2 * n + 3) < 2 ^ (2 * m + 3)
    rw [pulse_power]
    calc
      _ < (2 * 2 ^ m) * (4 * 2 ^ m) := by
        apply Nat.mul_lt_mul_of_lt_of_le (by dsimp [n]; omega) (by dsimp [n]; omega) (by omega)
      _ = _ := by ring
  let d : ℝ := (n : ℝ) * (2 * n + 3)
  have dpos : 0 < d := by dsimp [d]; positivity
  have bound : d < N := by dsimp only [d]; exact_mod_cast hden
  have big : 1 < (N : ℝ) * (1 / d) := by rwa [mul_one_div, one_lt_div dpos]
  have bern := one_add_mul_le_pow (a := 1 / d) (by linarith [one_div_pos.mpr dpos]) N
  have crosses : 2 < (nativeRatio n / nativeRatio (n + 1)) ^ N := by
    rw [adjacent_ratio hn]
    change 2 < (1 + 1 / d) ^ N
    linarith
  have pos (t : ℕ) (ht : 0 < t) := zero_lt_one.trans_le (ratio_normalized ht).1
  have sep := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 2) crosses
  rw [Real.logb_self_eq_one (by norm_num), Real.logb_pow, Real.logb_div (pos n hn).ne' (pos _ (by omega)).ne'] at sep
  exact_mod_cast sep

private theorem adjacent_bucket (m j : ℕ) (hj : j + 1 < 2 ^ m) :
    bucket m (2 * m + 3) (j + 1) < bucket m (2 * m + 3) j := by
  let k := 2 * m + 3
  change ⌊(2 : ℝ) ^ k * Real.logb 2 (nativeRatio (2 ^ m + (j + 1)))⌋₊ < _
  rw [Nat.floor_lt (mul_nonneg (by positivity) (phase_norm ..).1)]
  have gap := adjacent_gap m j hj
  have high := Nat.lt_floor_add_one ((2 : ℝ) ^ k * Real.logb 2 (nativeRatio (2 ^ m + j)))
  change _ < (⌊(2 : ℝ) ^ k * Real.logb 2 (nativeRatio (2 ^ m + j))⌋₊ : ℝ)
  rw [← Nat.add_assoc]
  change 1 < (2 : ℝ) ^ k * _ at gap
  linarith

def Separates (m k : ℕ) : Prop :=
  Function.Injective (fun j : Fin (2 ^ m) => bucket m k j.val)

def index {m} (p : Fin m → Bool) : Fin (2 ^ m) :=
  ⟨Reader.address (List.ofFn p), by simpa using SquareCarry.address_lt (List.ofFn p)⟩

theorem index_bijective (m : ℕ) : Function.Bijective (index (m := m)) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  exact ⟨fun p q h => List.ofFn_injective (Reader.address_injective_at_length (by simp) (congrArg Fin.val h)), by simp⟩

/-- Addresses run over exactly the fixed-length native histories, including leading zeros. -/
theorem separates_iff_words (m k : ℕ) : Separates m k ↔
    Function.Injective (fun p : Fin m → Bool => reference k (List.ofFn p)) := by
  have code (p : Fin m → Bool) : Reader.address (reference k (List.ofFn p)) = bucket m k (index p) := by
    rw [reference_bucket, List.length_ofFn]; rfl
  constructor
  · intro separates p q eq
    apply (index_bijective m).1
    apply separates
    exact (code p).symm.trans ((congrArg Reader.address eq).trans (code q))
  · intro inj a b eq
    obtain ⟨p, rfl⟩ := (index_bijective m).2 a
    obtain ⟨q, rfl⟩ := (index_bijective m).2 b
    apply congrArg index
    apply inj
    exact Reader.address_injective_at_length (by simp [reference, word_length]) ((code p).trans (eq.trans (code q).symm))

theorem upper_separates (m : ℕ) : Separates m (2 * m + 3) := by
  have descending {j l : ℕ} (h : j < l) (hl : l < 2 ^ m) :
      bucket m (2 * m + 3) l < bucket m (2 * m + 3) j := by
    induction l with
    | zero => omega
    | succ l ih =>
      have adj := adjacent_bucket m l hl
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl | jl
      · exact adj
      · exact adj.trans (ih jl (by omega))
  intro a b eq
  rcases lt_trichotomy a.val b.val with ab | ab | ba
  · exact False.elim ((descending ab b.isLt).ne eq.symm)
  · exact Fin.ext ab
  · exact False.elim ((descending ba a.isLt).ne eq)

noncomputable def firstHorizon (m : ℕ) : ℕ :=
  open Classical in Nat.find (⟨_, upper_separates m⟩ : ∃ k, Separates m k)

theorem first_is_least (m : ℕ) : IsLeast {k | Separates m k} (firstHorizon m) := by
  classical
  exact ⟨Nat.find_spec _, fun _ h => Nat.find_min' _ h⟩

theorem separates_iff_horizon (m k : ℕ) : Separates m k ↔ firstHorizon m ≤ k := by
  refine ⟨fun h => (first_is_least m).2 h, fun le => (separates_iff_words m k).mpr ?_⟩
  intro p q eq
  apply (separates_iff_words m _).mp (first_is_least m).1
  simpa only [reference, take_word _ le] using congrArg (List.take (firstHorizon m)) eq

theorem horizon_zero : firstHorizon 0 = 0 := by
  apply Nat.le_zero.mp ((first_is_least 0).2 ?_)
  intro a b _
  have ha : a.val < 1 := a.isLt
  have hb : b.val < 1 := b.isLt
  exact Fin.ext (by omega)

theorem horizon_bounds (m : ℕ) (hm : 1 ≤ m) :
    2 * m ≤ firstHorizon m ∧ firstHorizon m ≤ 2 * m + 3 := by
  refine ⟨?_, (first_is_least m).2 (upper_separates m)⟩
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  by_contra! small
  let k := firstHorizon (t + 1)
  let pack (j : Fin (2 ^ (t + 1))) : Fin (2 ^ t) := ⟨bucket (t + 1) k j.val, bucket_lt_half t k _ small⟩
  have inj : Function.Injective pack := fun _ _ h => (first_is_least (t + 1)).1 (congrArg Fin.val h)
  have card := Fintype.card_le_of_injective pack inj
  simp only [Fintype.card_fin, pow_succ] at card
  have : 0 < 2 ^ t := by positivity
  omega

/-- On a separating horizon, all fixed-length prefixes reach distinct readable states. -/
theorem distinct_states {σ} {M : Machine σ} {w : Reader.Charge σ} {m k}
    (separates : Separates m k) (fit : Correct M w m k) :
    Function.Injective (fun p : Fin m → Bool => state M (List.ofFn p)) := by
  intro p q merge
  have same := merged_segment w (p := List.ofFn p) (q := List.ofFn q) (by simp) merge
  apply (separates_iff_words m k).mp separates
  exact (fit _ List.length_ofFn).symm.trans ((congrArg (phaseWord k) same).trans (fit _ List.length_ofFn))

theorem states_at_horizon {σ} [Fintype σ] {M : Machine σ} {w : Reader.Charge σ} {m k}
    (enough : firstHorizon m ≤ k) (fit : Correct M w m k) : 2 ^ m ≤ Fintype.card σ := by
  simpa using Fintype.card_le_of_injective _ (distinct_states ((separates_iff_horizon m k).mpr enough) fit)

end Landfall.PulseHorizon
