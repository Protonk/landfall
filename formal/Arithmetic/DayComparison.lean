import Arithmetic.MovePassage
import Arithmetic.AffinePower

/-! Comparing the Day correction at two identified endpoints. The first
identity is for the verifier. A finite displacement word can certify a sign
when the native affine span is also available in the same unit. -/
namespace Landfall.DayComparison

open CarryClock

local notation "L" => Real.logb 2

theorem advance_difference (u v : ℝ) :
    correction v - correction u = (L v - L u) - (v - u) := by
  unfold correction
  ring

/-- A displacement word gives a half-open cell. Its upper endpoint can
equal the affine difference and still certify a strict decrease. -/
theorem compare_displacement_word {u v : ℝ} {p : ℕ} {k : ℤ}
    (word : ⌊(2 : ℝ) ^ p * (L v - L u)⌋ = k) :
    ((2 : ℝ) ^ p * (v - u) < k → correction u < correction v) ∧
    ((k : ℝ) + 1 ≤ (2 : ℝ) ^ p * (v - u) → correction v < correction u) := by
  obtain ⟨lo, hi⟩ := Int.floor_eq_iff.mp word
  have pos : 0 < (2 : ℝ) ^ p := by positivity
  constructor
  · intro h
    have lt := (mul_lt_mul_iff_right₀ pos).mp (h.trans_le lo)
    linarith [advance_difference u v]
  · intro h
    have lt := (mul_lt_mul_iff_right₀ pos).mp (hi.trans_le h)
    linarith [advance_difference u v]

/-- Projection that forgets the endpoints and their identities. -/
noncomputable def carryAndAdvance (m : ℝ) (n : ℕ) : ℕ × ℝ :=
  (carry m (orbit m n), stride L m (orbit m n))

local notation "m" => (3 / 2 : ℝ)
local notation "X" => orbit m

/-- The native four-bit stride word 1001 follows by integer comparisons. -/
theorem four_bit_stride : ⌊16 * L m⌋ = 9 := by
  have lo := (Pulse.powers_le_iff 3 2 16 9 (by decide) (by decide)).mp (by decide)
  have hi := lt_of_not_ge (mt (Pulse.powers_le_iff 3 2 16 10 (by decide) (by decide)).mpr
    (by decide))
  apply Int.floor_eq_iff.mpr
  exact ⟨by exact_mod_cast lo, by exact_mod_cast hi⟩

/-- The two unhalved moves have identical projected records, opposite Day
error changes, and distinguishable opening marks on the logarithmic scale. -/
theorem two_move_witness :
    (X 0, X 1, X 4, X 5) = (1, 3 / 2, 81 / 64, 243 / 128) ∧
    carryAndAdvance m 0 = (0, L m) ∧ carryAndAdvance m 4 = (0, L m) ∧
    X 1 - X 0 = 1 / 2 ∧ X 5 - X 4 = 81 / 128 ∧
    correction (X 0) < correction (X 1) ∧ correction (X 5) < correction (X 4) ∧
    L (X 0) < L (X 4) ∧ MovePassage.HalvingGap 3 .H ∧ MovePassage.HalvingGap 5 .G := by
  have bin : m ∈ Set.Ico 1 2 := by constructor <;> norm_num
  have record (n : ℕ) (hc : carry m (X n) = 0) : carryAndAdvance m n = (0, L m) := by
    simp only [carryAndAdvance, hc, log_stride bin (orbit_mem bin n)]
  have word (n : ℕ) (hc : carry m (X n) = 0) : ⌊(2 : ℝ) ^ 4 * (L (X (n + 1)) - L (X n))⌋ = 9 := by
    have step := log_stride bin (orbit_mem bin n)
    change L (X (n + 1)) - L (X n) + carry m (X n) = L m at step
    simp only [hc, Nat.cast_zero, add_zero] at step
    rw [step]
    norm_num1
    exact four_bit_stride
  have first : carry m (X 0) = 0 := by norm_num [orbit, carry]
  have later : carry m (X 4) = 0 := by norm_num [orbit, step, carry]
  have a : X 1 - X 0 = 1 / 2 := by norm_num [orbit, step]
  have b : X 5 - X 4 = 81 / 128 := by norm_num [orbit, step]
  refine ⟨by norm_num [orbit, step], record 0 first, record 4 later, a, b,
    (compare_displacement_word (word 0 first)).1 (by rw [a]; norm_num),
    (compare_displacement_word (word 4 later)).2 (by rw [b]; norm_num), ?_, ?_, ?_⟩
  · exact Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num [orbit, step])
  all_goals norm_num [MovePassage.HalvingGap, orbit, step, carry]

/-- No rule on this projection decides even strict increases on unhalved moves. -/
theorem no_carry_advance_judge : ¬ ∃ judge : ℕ × ℝ → Bool, ∀ n : ℕ, carry m (X n) = 0 →
    (judge (carryAndAdvance m n) = true ↔ correction (X n) < correction (X (n + 1))) := by
  rintro ⟨judge, correct⟩
  obtain ⟨_, first, later, _, _, rise, fall, _⟩ := two_move_witness
  have yes := (correct 0 (congrArg Prod.fst first)).mpr rise
  rw [first, ← later] at yes
  exact fall.not_gt ((correct 4 (congrArg Prod.fst later)).mp yes)

private theorem h_positions {n : ℕ} (gap : MovePassage.HalvingGap n .H) :
    X (n + 2) = m * X (n + 1) ∧ X (n + 3) = 9 / 8 * X (n + 1) := by
  have first := step_carry m (X (n + 1))
  have second := step_carry m (X (n + 2))
  rw [gap.2.1, pow_zero, mul_one] at first
  rw [gap.2.2, pow_one] at second
  change X (n + 2) = _ at first
  change X (n + 3) * 2 = _ at second
  exact ⟨first, by linarith⟩

/-- At two consecutive witnessed halving endpoints the public tag decides
which endpoint has the greater Day error. This uses Eve's moves alone. -/
theorem return_comparison {n : ℕ} {tag : MovePassage.Tag} (gap : MovePassage.HalvingGap n tag) :
    match tag with
    | .G => X (n + 2) < X (n + 1) ∧ correction (X (n + 2)) < correction (X (n + 1))
    | .H => X (n + 1) < X (n + 3) ∧ correction (X (n + 1)) < correction (X (n + 3)) := by
  have bin : m ∈ Set.Ico 1 2 := by constructor <;> norm_num
  have moved (i : ℕ) : X (i + 1) * 2 ^ carry m (X i) = m * X i := step_carry m (X i)
  have logged (i : ℕ) : L (X (i + 1)) - L (X i) + carry m (X i) = L m :=
    log_stride bin (orbit_mem bin i)
  have opening := moved n
  rw [gap.1, pow_one] at opening
  have gain := logged (n + 1)
  have x := orbit_mem bin (n + 1)
  cases tag with
  | G =>
    have first := moved (n + 1)
    rw [gap.2, pow_one] at first
    rw [gap.2, Nat.cast_one] at gain
    have hi := (Int.floor_eq_iff.mp four_bit_stride).2
    push_cast at hi
    constructor <;> linarith [x.1, (orbit_mem bin n).2, advance_difference (X (n + 1)) (X (n + 2))]
  | H =>
    obtain ⟨first, second⟩ := h_positions gap
    have gain' := logged (n + 2)
    rw [gap.2.1, Nat.cast_zero, add_zero] at gain
    rw [gap.2.2, Nat.cast_one] at gain'
    have lo := (Pulse.powers_lt_iff 3 2 12 7 (by decide) (by decide)).mp (by decide)
    norm_num at lo
    constructor <;> linarith [x.1, (orbit_mem bin (n + 2)).2,
      advance_difference (X (n + 1)) (X (n + 3))]

/-- If the next report after H is G, the opening of H was high enough that
its first (silent) move decreased the Day error. G supplies this bound later. -/
theorem silent_decrease_of_HG {n : ℕ} (h : MovePassage.HalvingGap n .H)
    (g : MovePassage.HalvingGap (n + 2) .G) : correction (X (n + 2)) < correction (X (n + 1)) := by
  obtain ⟨mid, close⟩ := h_positions h
  have half : carry m (X (n + 3)) = 1 := g.2
  have wraps : 2 ≤ m * X (n + 3) := by
    by_contra! stays
    rw [carry, if_pos stays] at half
    exact Nat.zero_ne_one half
  have hi := lt_of_not_ge (mt (Pulse.powers_le_iff 3 2 17 10 (by decide) (by decide)).mpr
    (by decide))
  norm_num at hi
  have bin : m ∈ Set.Ico 1 2 := by norm_num
  have advance := log_stride bin (orbit_mem bin (n + 1))
  change L (X (n + 2)) - L (X (n + 1)) + carry m (X (n + 1)) = L m at advance
  rw [h.2.1, Nat.cast_zero, add_zero] at advance
  linarith [advance_difference (X (n + 1)) (X (n + 2))]

/-- At five bits, on the native prefix 0111 followed by a one, use the
actual dyadic marks issued by the affine-power installation. -/
theorem retained_decrease :
    ⌊32 * (AffinePower.mark 5 47 5 - AffinePower.mark 5 23 4)⌋ = 0 ∧
      correction (47 / 32) < correction (23 / 16) := by
  have emitted : ⌊32 * (AffinePower.mark 5 47 5 - AffinePower.mark 5 23 4)⌋ = 0 := by decide +kernel
  have word := AffinePower.mark_displacement 5 23 4 47 5 (by decide) (by decide)
  have cell : ⌊(2 : ℝ) ^ 5 * (L (47 / 32) - L (23 / 16))⌋ = 0 := by
    rw [← Real.logb_div (by norm_num) (by norm_num)]
    norm_num only [Nat.cast_ofNat, Nat.reducePow, Nat.cast_pow] at word
    norm_num1 at word ⊢
    rw [← word]
    exact_mod_cast emitted
  exact ⟨emitted, (compare_displacement_word cell).2 (by norm_num)⟩

noncomputable def peak : ℝ := 1 / Real.log 2

/-- Each sound comparison cuts one side of a bracket for the maximizer.
At equal errors both inequalities apply. -/
theorem bracket_peak {u v : ℝ} (hu : 0 < u) (huv : u < v) :
    (correction u ≤ correction v → u < peak) ∧
    (correction v ≤ correction u → peak < v) := by
  have hv := hu.trans huv
  have width := sub_pos.mpr huv
  have base := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have upper : Real.log v - Real.log u < (v - u) / u := calc
    _ = Real.log (v / u) := (Real.log_div hv.ne' hu.ne').symm
    _ < v / u - 1 := Real.log_lt_sub_one_of_pos (div_pos hv hu) ((one_lt_div hu).mpr huv).ne'
    _ = _ := by field_simp
  have lower : (v - u) / v < Real.log v - Real.log u := by
    have h := Real.log_lt_sub_one_of_pos (div_pos hu hv) ((div_lt_one hv).mpr huv).ne
    rw [Real.log_div hu.ne' hv.ne'] at h
    rw [show (v - u) / v = 1 - u / v by field_simp]
    linarith
  have balance : (correction v - correction u) * Real.log 2 =
      (Real.log v - Real.log u) - (v - u) * Real.log 2 := by
    rw [advance_difference, Real.logb, Real.logb]
    field_simp
  constructor
  · intro h
    have nonneg := mul_nonneg (sub_nonneg.mpr h) base.le
    rw [balance] at nonneg
    have lt : (v - u) * Real.log 2 < (v - u) * (1 / u) := by linarith [upper, div_eq_mul_one_div (v - u) u]
    have bound := (lt_div_iff₀ hu).mp ((mul_lt_mul_iff_right₀ width).mp lt)
    exact (lt_div_iff₀ base).mpr (by linarith)
  · intro h
    have nonpos := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) base.le
    rw [balance] at nonpos
    have lt : (v - u) * (1 / v) < (v - u) * Real.log 2 := by linarith [lower, div_eq_mul_one_div (v - u) v]
    have bound := (div_lt_iff₀ hv).mp ((mul_lt_mul_iff_right₀ width).mp lt)
    exact (div_lt_iff₀ base).mpr (by linarith)

/-- The endpoint tie brackets the unique maximum in the open binade. -/
theorem strict_maximum : peak ∈ Set.Ioo 1 2 ∧
    ∀ x : ℝ, 0 < x → x ≠ peak → correction x < correction peak := by
  have tie : correction 1 = correction 2 := by norm_num [correction, Real.logb_self_eq_one]
  have ends := bracket_peak (u := 1) (v := 2) (by norm_num) (by norm_num)
  have inside := ends.1 tie.le
  refine ⟨⟨inside, ends.2 tie.ge⟩, fun x hx ne => ?_⟩
  rcases lt_or_gt_of_ne ne with lo | hi
  · exact lt_of_not_ge fun h => (lt_irrefl peak) ((bracket_peak hx lo).2 h)
  · exact lt_of_not_ge fun h => (lt_irrefl peak) ((bracket_peak (zero_lt_one.trans inside) hi).1 h)

/-- The affine reading at the peak is the logarithmic stride of e/2. -/
theorem exp_half_stride : L (Real.exp 1 / 2) = peak - 1 := by
  rw [Real.logb_div (Real.exp_pos _).ne' (by norm_num), Real.logb_self_eq_one (by norm_num),
    Real.logb, Real.log_exp, peak]

end Landfall.DayComparison
