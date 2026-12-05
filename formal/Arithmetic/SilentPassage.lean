import Arithmetic.MovePassage

/-! Three installations of the same walk. They agree on the entire halving report
from 2 to 4, including its two marks, and differ on the two locally armed pegs. -/
namespace Landfall.SilentPassage

open CarryClock ConsecutiveCopies MovePassage

local notation "m" => (3 / 2 : ℝ)
local notation "lg" => Real.logb 2
local notation "X" => orbit m

noncomputable def upperBend (x : ℝ) : ℝ := 2 * x - bend x
noncomputable def upperReading (x : ℝ) : ℝ := lg (upperBend x)

private theorem hm : m ∈ Set.Ico 1 2 := by constructor <;> norm_num
private theorem subturn : lg m ∈ Set.Ioo 0 1 := ⟨Real.logb_pos (by norm_num) (by norm_num), (log_mem hm).2⟩

private theorem upper_order : StrictMonoOn upperBend (Set.Icc 1 2) := by
  intro x _ y hy hxy
  unfold upperBend bend
  split_ifs with hx hy' hy'
  · linarith
  · nlinarith [mul_pos (sub_pos.mpr (lt_of_not_ge hy')) (show 0 < 5 / 2 - y by linarith [hy.2])]
  · linarith
  · nlinarith [mul_pos (sub_pos.mpr hxy) (show 0 < 4 - x - y by linarith [hy.2])]

private theorem log_agrees : Set.EqOn lg lg (Set.Icc 1 m) := fun _ _ => rfl

private theorem lower_agrees : Set.EqOn rival lg (Set.Icc 1 m) := by
  intro x hx
  simp [rival, bend, hx.2]

theorem upper_agrees : Set.EqOn upperReading lg (Set.Icc 1 m) := by
  intro x hx
  simp [upperReading, upperBend, bend, hx.2, two_mul]

private theorem calibration {f : ℝ → ℝ} (low : Set.EqOn f lg (Set.Icc 1 m)) :
    firstPiece f = lg m := by
  rw [firstPiece, low (Set.right_mem_Icc.mpr hm.1), low (Set.left_mem_Icc.mpr hm.1),
    Real.logb_one, sub_zero]

theorem upper_installed :
    Rooted upperReading ∧ StrictMonoOn upperReading (Set.Ico 1 2) ∧ firstPiece upperReading = lg m := by
  have one : upperBend 1 = 1 := by norm_num [upperBend, bend]
  have two : upperBend 2 = 2 := by norm_num [upperBend, bend]
  have maps {x : ℝ} (hx : x ∈ Set.Ico 1 2) : upperBend x ∈ Set.Ico 1 2 := by
    have closed := Set.Ico_subset_Icc_self hx
    refine ⟨one ▸ upper_order.monotoneOn (by norm_num) closed hx.1, ?_⟩
    exact two ▸ upper_order closed (by norm_num) hx.2
  refine ⟨⟨by simp [upperReading, one], fun x hx => Set.Ico_subset_Icc_self (log_mem (maps hx))⟩,
    ?_, calibration upper_agrees⟩
  intro x hx y hy hxy
  exact Real.logb_lt_logb (by norm_num) (zero_lt_one.trans_le (maps hx).1)
    (upper_order (Set.Ico_subset_Icc_self hx) (Set.Ico_subset_Icc_self hy) hxy)

theorem middle_inputs : bend (X 3) = 201 / 128 ∧ X 3 = 216 / 128 ∧ upperBend (X 3) = 231 / 128 := by
  obtain ⟨_, mid, _, _, _, _, lower⟩ := three_arrivals
  rw [upperBend, lower, mid]
  norm_num

/-- The opening halving is at 2 for H and at 6 for G. -/
theorem actual_returns : HalvingGap 1 .H ∧ HalvingGap 5 .G := by
  norm_num [HalvingGap, orbit, carry, step]

private theorem native_ends {f : ℝ → ℝ} (low : Set.EqOn f lg (Set.Icc 1 m)) :
    lifted f 2 = lifted lg 2 ∧ lifted f 4 = lifted lg 4 := by
  obtain ⟨x₂, _, x₄, _⟩ := three_arrivals
  constructor <;> unfold lifted
  · rw [x₂, low (by norm_num : (9 / 8 : ℝ) ∈ Set.Icc 1 m)]
  · rw [x₄, low (by norm_num : (81 / 64 : ℝ) ∈ Set.Icc 1 m)]

/-- A mark left two copies from the opening, regardless of the middle arrival. -/
noncomputable def twoCopyPeg (f : ℝ → ℝ) := lifted f 2 + 2 * firstPiece f

theorem finish_at_two_copy_peg {f : ℝ → ℝ} (low : Set.EqOn f lg (Set.Icc 1 m)) :
    lifted f 4 = twoCopyPeg f := by
  rw [twoCopyPeg, (native_ends low).1, (native_ends low).2, calibration low, log_lifted, log_lifted]
  norm_num
  ring

theorem same_span_passages (p : ℝ) :
    copies (lifted rival 2) (lifted rival 4) p = copies (lifted lg 2) (lifted lg 4) p ∧
    copies (lifted upperReading 2) (lifted upperReading 4) p = copies (lifted lg 2) (lifted lg 4) p := by
  rw [(native_ends lower_agrees).1, (native_ends lower_agrees).2,
    (native_ends upper_agrees).1, (native_ends upper_agrees).2]
  exact ⟨rfl, rfl⟩

private theorem holdings {f : ℝ → ℝ} (low : Set.EqOn f lg (Set.Icc 1 m)) :
    returnRecord f 1 .H = ⟨lg m, lg (9 / 8), lg (81 / 64), .H⟩ := by
  obtain ⟨x₂, _, x₄, _⟩ := three_arrivals
  change ReturnRecord.mk (firstPiece f) (f (X 2)) (f (X 4)) .H = _
  rw [calibration low, x₂, x₄, low (by norm_num : (9 / 8 : ℝ) ∈ Set.Icc 1 m),
    low (by norm_num : (81 / 64 : ℝ) ∈ Set.Icc 1 m)]

theorem common_return :
    returnRecord rival 1 .H = returnRecord lg 1 .H ∧
    returnRecord upperReading 1 .H = returnRecord lg 1 .H :=
  ⟨(holdings lower_agrees).trans (holdings log_agrees).symm,
    (holdings upper_agrees).trans (holdings log_agrees).symm⟩

private theorem upper_strides :
    firstPiece upperReading < stride upperReading m (X 2) ∧
    stride upperReading m (X 3) < firstPiece upperReading := by
  have mid : lg (X 3) < upperReading (X 3) := by
    rw [upperReading, middle_inputs.2.2, middle_inputs.2.1]
    exact Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
  have over : lifted lg 3 < lifted upperReading 3 := add_lt_add_of_lt_of_le mid le_rfl
  obtain ⟨same₂, same₄⟩ := native_ends upper_agrees
  rw [calibration upper_agrees]
  constructor
  · linarith only [over, same₂, lifted_succ upperReading 2, lifted_succ lg 2,
      log_stride hm (orbit_mem hm 2)]
  · linarith only [over, same₄, lifted_succ upperReading 3, lifted_succ lg 3,
      log_stride hm (orbit_mem hm 3)]

/-- Rearming from the held mark puts the second peg on opposite sides of the
fixed two-copy target in the two rivals. -/
theorem middle_pegs :
    oneCopyPeg rival 3 < twoCopyPeg rival ∧ oneCopyPeg lg 3 = twoCopyPeg lg ∧
    twoCopyPeg upperReading < oneCopyPeg upperReading 3 := by
  obtain ⟨_, _, _, _, _, _, under, _⟩ := halving_endpoint_counterexample
  simp only [oneCopyPeg, twoCopyPeg]
  refine ⟨by linarith only [lifted_succ rival 2, under], ?_,
    by linarith only [lifted_succ upperReading 2, upper_strides.1]⟩
  linarith only [lifted_succ lg 2, log_stride hm (orbit_mem hm 2),
    calibration log_agrees]

/-- Diagnostic table columns. The first verdict uses the old return record.
The two separate move bits are visible here to audit the apparatus. -/
noncomputable def witnessRow (f : ℝ → ℝ) : Bool × Bool × Bool := by
  classical
  exact (decide (returnRecord f 1 .H).SpanExact, reached (moveStrikes f 2), reached (moveStrikes f 3))

theorem three_rows :
    witnessRow rival = (true, false, true) ∧ witnessRow lg = (true, true, true) ∧
    witnessRow upperReading = (true, true, false) := by
  have span {f : ℝ → ℝ} (low : Set.EqOn f lg (Set.Icc 1 m)) : (returnRecord f 1 .H).SpanExact := by
    apply (return_span_iff f actual_returns.1).mpr
    change lifted f 4 - lifted f 2 = (2 : ℕ) * firstPiece f
    rw [finish_at_two_copy_peg low, twoCopyPeg]
    push_cast
    ring
  have leg {f : ℝ → ℝ} (low : Set.EqOn f lg (Set.Icc 1 m)) (n : ℕ) :
      reached (moveStrikes f n) = true ↔ firstPiece f ≤ stride f m (X n) :=
    move_reached_iff (by rw [calibration low]; exact subturn) n
  obtain ⟨_, _, _, _, _, _, short, long⟩ := halving_endpoint_counterexample
  have native (n : ℕ) : reached (moveStrikes lg n) = true :=
    (leg log_agrees n).mpr (by rw [calibration log_agrees, log_stride hm (orbit_mem hm n)])
  simp only [witnessRow, span lower_agrees, span log_agrees, span upper_agrees,
    decide_true, Bool.eq_false_iff.mpr (fun h => short.not_ge ((leg lower_agrees 2).mp h)),
    (leg lower_agrees 3).mpr long.le, native, (leg upper_agrees 2).mpr upper_strides.1.le,
    Bool.eq_false_iff.mpr (fun h => upper_strides.2.not_ge ((leg upper_agrees 3).mp h)), and_self]

/-- Even among rooted strictly increasing installations, an H report with both
halving marks and the piece cannot decide whether both actual moves were exact. -/
theorem no_return_decoder : ¬ ∃ judge : ReturnRecord → Bool, ∀ f, Rooted f →
    StrictMonoOn f (Set.Ico 1 2) → (judge (returnRecord f 1 .H) = true ↔
      stride f m (X 2) = firstPiece f ∧ stride f m (X 3) = firstPiece f) := by
  rintro ⟨judge, correct⟩
  have mono : StrictMonoOn lg (Set.Ico 1 2) :=
    fun _ hx _ _ hxy => Real.logb_lt_logb (by norm_num) (zero_lt_one.trans_le hx.1) hxy
  have native := correct lg (log_passes hm).1 mono
  have pass := native.mpr (by rw [calibration log_agrees, log_stride hm (orbit_mem hm 2),
    log_stride hm (orbit_mem hm 3)]; exact ⟨rfl, rfl⟩)
  rw [← common_return.2] at pass
  exact upper_strides.2.ne ((correct upperReading upper_installed.1 upper_installed.2.1).mp pass).2

end Landfall.SilentPassage
