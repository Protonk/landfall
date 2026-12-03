import Arithmetic.ClockIdentification
import Arithmetic.ReadingControls
import FeedbackRegisters

/-! Competing clocks on the midpoint-fit `01` record. Experiment scratch, checked
by `check-rendezvous.sh` and separate from the maintained library.

It imports the maintained library and the `benford-extract` experiment
objects unchanged. Every statement keeps the physical coordinates
`1, 5/4, 3/2, 2`, the input histories `01` and `1`, the gate, the horizon and the
pulse reader fixed, and varies only the clock: the map from a physical coordinate
in the binade to a phase on the circle of circumference one.

Notation carried from the repository:
* `L = log₂`, `reflected x = 2(x-1) - log₂ x` (`ClockIdentification.reflected`);
* `d0 = L(3/2)/2` the piece issued on `01`, `d1 = L(5/4)` its native length;
* `outer = L(3/2)` the peg obtained by doubling the issue, `gap = d1 - d0`;
* `defect f n j = 2 f(mid) - f(left) - f(right)` on the native dyadic cell `(n,j)`;
* `B P` the chord interpolant of `L` on the knots `P ∪ {1,2}`.
-/
namespace Landfall.CompetingClocks

open AfterRelease Rendezvous RefinedTravel ReportDeadline Pulse ClockIdentification
local notation "L" => Real.logb 2

/-! ### The suggested witness and the register rescaling -/

/-- `25/16 = (5/4)^2` stays inside the binade. The logarithm turns the square into a
doubling. The reflected clock misses by an eighth of a turn. -/
theorem square_witness :
    L (25/16) = 2 * L (5/4) ∧ reflected (25/16) - 2 * reflected (5/4) = 1/8 := by
  have sq : L (25/16) = 2 * L (5/4) := by
    rw [show (25/16:ℝ) = (5/4)^2 by norm_num, Real.logb_pow]
    norm_num
  refine ⟨sq, ?_⟩
  unfold reflected
  rw [sq]
  ring

/-- The registers `(5/4 @ 1)` and `(25/16 @ 2)` store the same length. If the register
power were instead read as a physical coordinate by the reflected clock, with the same
division by the scale, the two would differ by a sixteenth of a turn. -/
theorem register_rescaling :
    FeedbackRegisters.value ⟨5/4,1⟩ = FeedbackRegisters.value ⟨25/16,2⟩ ∧
    reflected (25/16) / 2 - reflected (5/4) / 1 = 1/16 := by
  constructor
  · have sq := square_witness.1
    simp only [FeedbackRegisters.value]
    norm_num
    linarith
  · have h := square_witness.2
    linarith

/-! ### A one-parameter family through the logarithm and its reflection -/

/-- `family 1 = log₂`, `family (-1) = reflected`, `family 0` is the affine clock. -/
noncomputable def family (c x : ℝ) := c * Real.logb 2 x + (1-c) * (x-1)

theorem family_normalized (c : ℝ) : family c 1 = 0 ∧ family c 2 = 1 := by
  constructor
  · simp [family]
  · rw [family, Real.logb_self_eq_one (by norm_num)]
    ring

theorem family_log : family 1 = Real.logb 2 := by funext x; simp [family]

theorem family_reflected : family (-1) = reflected := by
  funext x
  unfold family reflected
  ring

/-- The fitting objective of each member is the logarithmic objective times `c`. -/
theorem family_correction (c x : ℝ) : family c x - (x-1) = c * correction x := by
  unfold family correction
  ring

/-- Scaling a target and its charges scales the unsigned tolerance by `|c|`. -/
theorem family_fit (t s : Table) (c τ : ℝ) (hc : c ≠ 0) :
    Fits (fun u v => c * t u v) (fun u v => c * s u v) (|c| * τ) ↔ Fits t s τ := by
  simp only [Fits, ← mul_sub, abs_mul]
  constructor <;> intro h u v
  · exact le_of_mul_le_mul_left (h u v) (abs_pos.mpr hc)
  · exact mul_le_mul_of_nonneg_left (h u v) (abs_nonneg c)

private theorem midpoint_edge (n j : ℕ) :
    2 * SquareCarry.edge (n+1) (2*j+1) = SquareCarry.edge n j + SquareCarry.edge n (j+1) := by
  simp only [SquareCarry.edge, pow_succ]
  push_cast
  field_simp
  ring

/-- Signed midpoint defects are linear in `c`. They see the sign. -/
theorem family_defect (c : ℝ) (n j : ℕ) :
    defect (family c) n j = c * defect (Real.logb 2) n j := by
  have mid := midpoint_edge n j
  unfold defect family
  linear_combination (1-c) * mid

theorem defect_reflected (n j : ℕ) : defect reflected n j = -defect (Real.logb 2) n j := by
  rw [← family_reflected, family_defect]
  ring

/-! ### The frozen-departure contact test is the signed midpoint defect on `[1,3/2]` -/

private theorem first_cell (f : ℝ → ℝ) : defect f 1 0 = 2 * f (5/4) - f 1 - f (3/2) := by
  unfold defect
  rw [show SquareCarry.edge (1+1) (2*0+1) = 5/4 by norm_num [SquareCarry.edge],
    show SquareCarry.edge 1 0 = 1 by norm_num [SquareCarry.edge],
    show SquareCarry.edge 1 (0+1) = 3/2 by norm_num [SquareCarry.edge]]

private theorem binade_cell (f : ℝ → ℝ) : defect f 0 0 = 2 * f (3/2) - f 1 - f 2 := by
  unfold defect
  rw [show SquareCarry.edge (0+1) (2*0+1) = 3/2 by norm_num [SquareCarry.edge],
    show SquareCarry.edge 0 0 = 1 by norm_num [SquareCarry.edge],
    show SquareCarry.edge 0 (0+1) = 2 by norm_num [SquareCarry.edge]]

/-- Replace `log₂` by an arbitrary clock `f` in the three experimental definitions:
the piece issued on `01` is the root-relative chord value at `5/4`, the peg is two
copies of it, and Eve's inserted right motion runs from `5/4` to `3/2`. The signed
distance from the arrival forward to the peg is half the signed defect. -/
theorem gap_is_half_defect (f : ℝ → ℝ) :
    let issue := (f (3/2) - f 1) / 2
    let peg := issue + issue
    let right := f (3/2) - f (5/4)
    peg - (issue + right) = defect f 1 0 / 2 := by
  dsimp only
  rw [first_cell]
  ring

theorem log_defect : defect (Real.logb 2) 1 0 = 2 * gap ∧ 0 < gap := by
  have bal := refined_balance.1
  have pos : 0 < gap := sub_pos.mpr decoded_correction.2
  refine ⟨?_, pos⟩
  rw [first_cell, Real.logb_one]
  unfold gap
  unfold d0 d1 at *
  linarith

/-- On the logarithmic clock the arrival is short of the peg and one fixed forward
command of length at least `gap` passes through it. (Frozen-departure audit result,
restated here without its scratch import.) -/
theorem log_inserted_run {q : ℝ} (hq : gap ≤ q) :
    gross inserted = outer - gap ∧ ∃ s ∈ Set.Icc (0:ℝ) 1, Meets (gross inserted) (s*q) outer := by
  have pos : 0 < gap := sub_pos.mpr decoded_correction.2
  have qpos := pos.trans_le hq
  refine ⟨inserted_arrival, gap/q, ⟨div_nonneg pos.le qpos.le, (div_le_one qpos).2 hq⟩, ?_⟩
  rw [inserted_arrival, div_mul_cancel₀ _ qpos.ne']
  exact congrArg (fun z : ℝ => (z : Wheel)) (by ring)

/-- A marker that starts strictly past a stationary peg and only moves forward by
less than the rest of the turn never meets it. -/
theorem forward_sweep_misses {peg e q s : ℝ} (he : 0 < e) (hq : 0 ≤ q) (short : e + q < 1)
    (hs : s ∈ Set.Icc (0:ℝ) 1) : ¬ Meets (peg + e) (s*q) peg := by
  rw [backwards]
  have lo : 0 ≤ s*q := mul_nonneg hs.1 hq
  have hi : s*q ≤ q := mul_le_of_le_one_left hq hs.2
  have a : peg + e ∈ Set.Ico (peg - s*q) (peg - s*q + 1) := by constructor <;> linarith
  have b : peg - s*q ∈ Set.Ico (peg - s*q) (peg - s*q + 1) := by constructor <;> linarith
  rw [AddCircle.coe_eq_coe_iff_of_mem_Ico a b]
  intro h
  linarith

/-- The same three definitions on the reflected clock. The peg by doubling is again the
exact reflected vertex phase, the inserted arrival is `gap` *past* it, and no forward
command shorter than `1 - gap` ever meets it. -/
theorem reflected_inserted_run :
    let issue := 1/2 - d0
    let peg := issue + issue
    let right := reflected (3/2) - reflected (5/4)
    issue = (reflected (3/2) - reflected 1) / 2 ∧ peg = reflected (3/2) - reflected 1 ∧
    issue + right = peg + gap ∧
    ∀ q s : ℝ, 0 ≤ q → gap + q < 1 → s ∈ Set.Icc (0:ℝ) 1 → ¬ Meets (issue + right) (s*q) peg := by
  dsimp only
  have pos : 0 < gap := sub_pos.mpr decoded_correction.2
  have root : reflected 1 = 0 := normalized.1
  have top : reflected (3/2) = 1 - 2 * d0 := by unfold reflected d0; ring
  have mid : reflected (5/4) = 1/2 - d1 := by unfold reflected d1; ring
  have arrive : 1/2 - d0 + (reflected (3/2) - reflected (5/4)) = (1/2 - d0 + (1/2 - d0)) + gap := by
    rw [top, mid]
    unfold gap
    ring
  refine ⟨by rw [top, root]; ring, by rw [top, root]; ring, arrive, ?_⟩
  intro q s hq short hs
  rw [arrive]
  exact forward_sweep_misses pos hq short hs

/-! ### The runner with negated charges -/

theorem run_neg {σ : Type} (step : ℕ → σ → Bool → σ) (w : Reader.Charge σ) (i : ℕ) (s : σ)
    (p : List Bool) :
    Reader.run step (fun i s b => -(w i s b)) i s p = -(Reader.run step w i s p) := by
  induction p generalizing i s with
  | nil => simp [Reader.run]
  | cons b rest ih =>
    simp only [Reader.run, ih]
    ring

/-- Negating every charge reflects every running estimate through the affine coordinate
of the physical mark. An estimate `L(x)+e` becomes `reflected x - e`. -/
theorem reflected_estimate {σ : Type} (M : SixBit.Machine σ) (w : Reader.Charge σ) (p : List Bool) :
    logEstimate M (fun i s b => -(w i s b)) p = 2 * (ReadingPair.mark p - 1) - logEstimate M w p := by
  unfold logEstimate
  rw [run_neg]
  ring

noncomputable def negCharge : Reader.Charge Bool := fun i s b => -(charge i s b)

private theorem quarter : LastBit.spacing 1 = 1/4 := by norm_num [LastBit.spacing]
private theorem half : LastBit.spacing 0 = 1/2 := by norm_num [LastBit.spacing]

theorem reflected_tied_01 (start : ℝ) :
    Release.endpoints DepartureMass.latest gate negCharge 0 false start [false,true] =
      some ⟨start, start + (1/2 - d0), 3⟩ := by
  have stay : negCharge 0 false false = 0 := by simp [negCharge,charge,tickFactor,read4,Bool.toNat]
  have advance : LastBit.spacing 1 + negCharge 1 false true = 1/2 - d0 := by
    rw [negCharge, charge, show tickFactor 1 true = oldEnd/C0 by decide +kernel, decoded_old, quarter]
    simp only [Bool.toNat_true, Nat.cast_one, one_mul]
    ring
  change some (⟨start + false.toNat * LastBit.spacing 0 + negCharge 0 false false,
    start + false.toNat * LastBit.spacing 0 + negCharge 0 false false +
      true.toNat * LastBit.spacing 1 + negCharge 1 false true, 3⟩ : Release.EndpointRecord) = _
  simp [stay,Bool.toNat,add_assoc,advance]

/-- The ordinary runner with the reflected installation issues `1/2 - d0` on `01`. -/
theorem reflected_issued_01 :
    Release.run DepartureMass.latest gate negCharge [false,true] = some (1/2 - d0, 3) := by
  rw [Release.run, show DepartureMass.latest.start = false from rfl, reflected_tied_01]
  simp [Release.EndpointRecord.output]

private theorem first_tick : read4 (tickFactor 0 true) = outer := by
  rw [measured_legs.1, show tickFactor 0 true = (3/2 : ℚ)^4 by decide +kernel, read4,
    Rat.cast_pow, Real.logb_pow]
  norm_num

theorem issued_1 : Release.run DepartureMass.latest gate charge [true] = some (outer, 3) := by
  have advance : LastBit.spacing 0 + charge 0 false true = outer := by
    rw [charge, first_tick, half]
    simp only [Bool.toNat_true, Nat.cast_one, one_mul]
    ring
  rw [Release.run, show DepartureMass.latest.start = false from rfl]
  change (some (⟨0, 0 + true.toNat * LastBit.spacing 0 + charge 0 false true, 3⟩ :
    Release.EndpointRecord)).map Release.EndpointRecord.output = _
  simp [Release.EndpointRecord.output, Bool.toNat, advance]

theorem reflected_issued_1 :
    Release.run DepartureMass.latest gate negCharge [true] = some (1 - outer, 3) := by
  have advance : LastBit.spacing 0 + negCharge 0 false true = 1 - outer := by
    rw [negCharge, charge, first_tick, half]
    simp only [Bool.toNat_true, Nat.cast_one, one_mul]
    ring
  rw [Release.run, show DepartureMass.latest.start = false from rfl]
  change (some (⟨0, 0 + true.toNat * LastBit.spacing 0 + negCharge 0 false true, 3⟩ :
    Release.EndpointRecord)).map Release.EndpointRecord.output = _
  simp [Release.EndpointRecord.output, Bool.toNat, advance]

/-- Both reflected pieces are the reflected clock's own root-relative chord and vertex. -/
theorem reflected_targets :
    reflected (5/4) - reflected 1 = 1/2 - d1 ∧ reflected (3/2) - reflected 1 = 1 - outer ∧
    (1/2 - d0) + (1/2 - d0) = reflected (3/2) - reflected 1 := by
  rw [normalized.1, measured_legs.1]
  refine ⟨?_, ?_, ?_⟩
  · unfold reflected d1; ring
  · unfold reflected; ring
  · unfold reflected d0; ring

/-! ### Pulse words: own target against the squaring reference -/

theorem strict_cells : 4/16 < d0 ∧ d0 < 5/16 ∧ 5/16 < d1 ∧ d1 < 6/16 := by
  have a := (powers_lt_iff 3 2 2 1 (by decide) (by decide)).1 (by decide)
  have b := (powers_lt_iff 5 4 16 5 (by decide) (by decide)).1 (by decide +kernel)
  obtain ⟨old,new,_⟩ := displacement_cells
  have old2 := old.2
  have new2 := new.2
  norm_num at a b
  unfold d0 d1 at *
  refine ⟨by linarith, old2, by linarith, new2⟩

/-- The reflected piece agrees with its own exact target on three pulses and differs on
the fourth, exactly as the logarithmic piece does against its own target. -/
theorem reflected_words :
    phaseWord 3 (1/2 - d0) = [false,false,true] ∧ phaseWord 3 (1/2 - d1) = [false,false,true] ∧
    phaseWord 4 (1/2 - d0) = [false,false,true,true] ∧
    phaseWord 4 (1/2 - d1) = [false,false,true,false] := by
  obtain ⟨a,b,c,d⟩ := strict_cells
  refine ⟨phaseWord_of_interval (by constructor <;> linarith) 3 [false,false,true] rfl ?_,
    phaseWord_of_interval (by constructor <;> linarith) 3 [false,false,true] rfl ?_,
    phaseWord_of_interval (by constructor <;> linarith) 4 [false,false,true,true] rfl ?_,
    phaseWord_of_interval (by constructor <;> linarith) 4 [false,false,true,false] rfl ?_⟩
  all_goals
    norm_num [Reader.address, Bool.toNat]
    constructor <;> linarith

/-- The receiver's reference squares the ratio of the two physical marks. -/
theorem native_01 : reference 3 [false] = promise ∧ reference 4 [false] = nativeFour := by
  have ratio : ReadingPair.mark ([false] ++ [true]) / ReadingPair.mark [false] = 5/4 := by
    norm_num [ReadingPair.mark, SquareCarry.edge, Reader.address]
  rw [reference_log, reference_log, ratio]
  exact ⟨three_bits decoded_correction.2.le le_rfl, four_bits.2.1⟩

theorem native_1 : reference 1 [] = [true] := by
  obtain ⟨a,b,_,_⟩ := strict_cells
  have ratio : ReadingPair.mark ([] ++ [true]) / ReadingPair.mark [] = 3/2 := by
    norm_num [ReadingPair.mark, SquareCarry.edge, Reader.address]
  rw [reference_log, ratio]
  have norm : L (3/2) ∈ Set.Ico (0:ℝ) 1 := log_normalized ⟨by norm_num, by norm_num⟩
  refine phaseWord_of_interval norm 1 [true] rfl ?_
  unfold d0 at a b
  norm_num [Reader.address, Bool.toNat]
  constructor <;> linarith

theorem reflected_first_pulse_1 : phaseWord 1 (1 - outer) = [false] := by
  obtain ⟨a,b,_,_⟩ := strict_cells
  have o := measured_legs.1
  unfold d0 at a b
  refine phaseWord_of_interval (by constructor <;> linarith) 1 [false] rfl ?_
  norm_num [Reader.address, Bool.toNat]
  constructor <;> linarith

/-- The logarithmic piece passes the squaring reference at the promised horizon. The
reflected piece fails it at the second pulse on `01` and at the first pulse on `1`. -/
theorem squaring_separates :
    phaseWord 3 d0 = reference 3 [false] ∧ phaseWord 3 (1/2 - d0) ≠ reference 3 [false] ∧
    (phaseWord 3 (1/2 - d0)).take 2 ≠ (reference 3 [false]).take 2 ∧
    phaseWord 1 outer = reference 1 [] ∧ phaseWord 1 (1 - outer) ≠ reference 1 [] := by
  have o := measured_legs.1
  have ratio : ReadingPair.mark ([] ++ [true]) / ReadingPair.mark [] = 3/2 := by
    norm_num [ReadingPair.mark, SquareCarry.edge, Reader.address]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [native_01.1]
    exact three_bits le_rfl decoded_correction.2.le
  · rw [native_01.1, reflected_words.1]
    decide
  · rw [native_01.1, reflected_words.1]
    decide
  · rw [reference_log, ratio, o]
  · rw [native_1, reflected_first_pulse_1]
    decide

/-! ### The promised release test on three installations -/

theorem native_1_three : reference 3 [] = [true,false,false] := by
  obtain ⟨a,b,_,_⟩ := strict_cells
  have ratio : ReadingPair.mark ([] ++ [true]) / ReadingPair.mark [] = 3/2 := by
    norm_num [ReadingPair.mark, SquareCarry.edge, Reader.address]
  rw [reference_log, ratio]
  have norm : L (3/2) ∈ Set.Ico (0:ℝ) 1 := log_normalized ⟨by norm_num, by norm_num⟩
  refine phaseWord_of_interval norm 3 [true,false,false] rfl ?_
  unfold d0 at a b
  norm_num [Reader.address, Bool.toNat]
  constructor <;> linarith

/-- The gate of the experiment arms exactly the two releases `1` and `01`, both with
horizon three. Soundness for every source is two word comparisons. -/
theorem sound_of_two (w : Reader.Charge Bool)
    (h0 : phaseWord 3 (1/2 + w 0 false true) = reference 3 [])
    (h1 : phaseWord 3 (1/4 + w 1 false true) = reference 3 [false]) :
    Release.Sound DepartureMass.latest gate (fun _ => True) w := by
  intro m s k arm
  rw [Release.installed_sound_iff]
  intro p elig
  obtain ⟨len, st, live, _⟩ := elig
  have armed : m < 2 ∧ k = 3 := by
    by_cases h : m < 2
    · simp [gate, h] at arm
      exact ⟨h, arm.symm⟩
    · simp [gate, h] at arm
  obtain ⟨hm, rfl⟩ := armed
  interval_cases m
  · obtain rfl : p = [] := List.length_eq_zero_iff.mp len
    obtain rfl : false = s := st
    rw [half]
    exact h0
  · obtain ⟨b, rfl⟩ : ∃ b, p = [b] := List.length_eq_one_iff.mp len
    cases b
    · obtain rfl : false = s := st
      rw [quarter]
      exact h1
    · exfalso
      simp [Release.Live, Release.scan, gate] at live

theorem unsound_of_first (w : Reader.Charge Bool)
    (h0 : phaseWord 3 (1/2 + w 0 false true) ≠ reference 3 []) :
    ¬ Release.Sound DepartureMass.latest gate (fun _ => True) w := by
  intro sound
  have agree := sound 0 false 3 (by simp [gate]) [] ⟨rfl, rfl, rfl, trivial⟩
  rw [Agrees, segment_charge] at agree
  apply h0
  rw [← half]
  exact agree

/-- The fitted logarithmic installation passes the release test of the experiment. -/
theorem fitted_sound : Release.Sound DepartureMass.latest gate (fun _ => True) charge := by
  have right : (1/2 : ℝ) + charge 0 false true = outer := by
    rw [charge, first_tick, half]
    simp only [Bool.toNat_true, Nat.cast_one, one_mul]
    ring
  have mid : (1/4 : ℝ) + charge 1 false true = d0 := by
    rw [charge, show tickFactor 1 true = oldEnd/C0 by decide +kernel, decoded_old, quarter]
    simp only [Bool.toNat_true, Nat.cast_one, one_mul]
    ring
  apply sound_of_two
  · have o := measured_legs.1
    have ratio : ReadingPair.mark ([] ++ [true]) / ReadingPair.mark [] = 3/2 := by
      norm_num [ReadingPair.mark, SquareCarry.edge, Reader.address]
    rw [right, reference_log, ratio, o]
  · rw [mid]
    exact squaring_separates.1

/-- The installation with every charge zero issues the affine pieces `1/2` and `1/4`. It
passes the same release test, and on `01` its fourth pulse is the frozen `0100`. -/
theorem affine_sound :
    Release.Sound DepartureMass.latest gate (fun _ => True) (fun _ _ _ => (0:ℝ)) ∧
    phaseWord 4 (1/4) = frozenFour ∧ frozenFour ≠ reference 4 [false] := by
  have w3 : phaseWord 3 (1/2 : ℝ) = [true,false,false] :=
    phaseWord_of_interval (by constructor <;> norm_num) 3 [true,false,false] rfl
      (by norm_num [Reader.address, Bool.toNat])
  have w1 : phaseWord 3 (1/4 : ℝ) = promise :=
    phaseWord_of_interval (by constructor <;> norm_num) 3 promise rfl
      (by norm_num [Reader.address, Bool.toNat])
  have w4 : phaseWord 4 (1/4 : ℝ) = frozenFour :=
    phaseWord_of_interval (by constructor <;> norm_num) 4 frozenFour rfl
      (by norm_num [Reader.address, Bool.toNat])
  refine ⟨sound_of_two _ ?_ ?_, w4, ?_⟩
  · rw [add_zero, w3, native_1_three]
  · rw [add_zero, w1, native_01.1]
  · rw [native_01.2]
    decide

/-- The reflected installation fails it on the input `1`. -/
theorem reflected_unsound : ¬ Release.Sound DepartureMass.latest gate (fun _ => True) negCharge := by
  obtain ⟨a,b,_,_⟩ := strict_cells
  have o := measured_legs.1
  have piece : (1/2 : ℝ) + negCharge 0 false true = 1 - outer := by
    rw [negCharge, charge, first_tick, half]
    simp only [Bool.toNat_true, Nat.cast_one, one_mul]
    ring
  apply unsound_of_first
  rw [piece, native_1_three]
  unfold d0 at a b
  have word : phaseWord 3 (1 - outer) = [false,true,true] := by
    refine phaseWord_of_interval (by constructor <;> linarith) 3 [false,true,true] rfl ?_
    norm_num [Reader.address, Bool.toNat]
    constructor <;> linarith
  rw [word]
  decide

/-! ### The chord clock: the installation's own interpolant -/

/-- The chord interpolant of `log₂` on the supplied partition `(1, 3/2, 2)`. -/
noncomputable abbrev H := B ({3/2} : Finset ℝ)

/-- On the chord clock the issued piece is exact, the peg by doubling is exact, the
binade-level signed defect equals the logarithm's, and the defect on `[1,3/2]` is zero. -/
theorem chord_clock :
    H 1 = 0 ∧ H 2 = 1 ∧ H (5/4) - H 1 = d0 ∧ H (3/2) - H 1 = outer ∧
    defect H 0 0 = defect (Real.logb 2) 0 0 ∧ defect H 1 0 = 0 ∧
    defect (Real.logb 2) 1 0 = 2 * gap ∧ 0 < gap := by
  have one : H 1 = 0 := (binade_endpoints _).1
  have two : H 2 = 1 := (binade_endpoints _).2
  have mid : H (5/4) = d0 := coarse_midpoint
  have top : H (3/2) = L (3/2) :=
    at_vertex (by constructor <;> norm_num) (Finset.mem_singleton_self _)
  refine ⟨one, two, by rw [mid, one, sub_zero], by rw [top, one, sub_zero, measured_legs.1],
    ?_, ?_, log_defect.1, log_defect.2⟩
  · rw [binade_cell, binade_cell, top, one, two, Real.logb_one,
      Real.logb_self_eq_one (by norm_num)]
  · rw [first_cell, mid, one, top]
    unfold d0
    ring

/-- Same raw piece, same three promised pulses, a different fourth pulse. With the chord
clock as target the frozen piece has no error at any horizon. -/
theorem chord_words :
    phaseWord 3 (H (5/4) - H 1) = reference 3 [false] ∧
    phaseWord 4 (H (5/4) - H 1) = frozenFour ∧ reference 4 [false] = nativeFour ∧
    frozenFour ≠ nativeFour := by
  rw [chord_clock.2.2.1, native_01.1, native_01.2]
  exact ⟨three_bits le_rfl decoded_correction.2.le, four_bits.1, rfl, by decide⟩

/-- With Eve's inserted motion taken on the chord clock the arrival is on the peg. -/
theorem chord_inserted_run :
    let issue := (H (3/2) - H 1) / 2
    let peg := issue + issue
    let right := H (3/2) - H (5/4)
    issue = d0 ∧ peg = outer ∧ issue + right = peg := by
  dsimp only
  obtain ⟨one, _, mid, top, _, _, _, _⟩ := chord_clock
  rw [one, sub_zero] at mid top
  rw [top, mid, one, sub_zero, ← double_issue]
  refine ⟨by ring, by ring, by ring⟩

/-! ### What would identify the logarithm -/

private theorem within {z z' : ℝ} (hz : z ∈ Set.Ico 0 1) (hz' : z' ∈ Set.Ico 0 1) (k : ℕ)
    (same : phaseWord k z = phaseWord k z') : z' - z < (1/2:ℝ)^k := by
  rw [phaseWord_normalized hz, phaseWord_normalized hz'] at same
  have a := (word_floor hz k).2
  have b := (word_floor hz' k).2
  rw [same] at a
  have pos : (0:ℝ) < 2^k := by positivity
  have h1 := Nat.floor_le (mul_nonneg pos.le hz.1)
  have h4 := Nat.lt_floor_add_one ((2:ℝ)^k * z')
  rw [← b, a] at h4
  rw [one_div_pow, lt_div_iff₀ pos]
  linarith

/-- A length in one turn is determined by its pulse words at every horizon. -/
theorem words_determine {z z' : ℝ} (hz : z ∈ Set.Ico 0 1) (hz' : z' ∈ Set.Ico 0 1)
    (same : ∀ k, phaseWord k z = phaseWord k z') : z = z' := by
  have close : ∀ {u v : ℝ}, (∀ k : ℕ, v - u < (1/2:ℝ)^k) → v ≤ u := by
    intro u v h
    by_contra lt
    obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr (not_le.mp lt)) (by norm_num : (1/2:ℝ) < 1)
    linarith [h k]
  exact le_antisymm (close fun k => within hz' hz k (same k).symm) (close fun k => within hz hz' k (same k))

/-- Agreement with the squaring reference at every horizon forces the released segment to
be the exact logarithm of the ratio of its two physical marks. -/
theorem all_pulses_force_ratio {σ : Type} (M : SixBit.Machine σ) (w : Reader.Charge σ)
    (p : List Bool) (lift : segment M w p ∈ Set.Ico 0 1) (agree : ∀ k, Agrees M w p k) :
    segment M w p = L (ReadingPair.mark (p ++ [true]) / ReadingPair.mark p) := by
  have h := ratio_normalized (show 0 < 2 ^ p.length + Reader.address p by positivity)
  rw [ratio_at_marks]
  apply words_determine lift (log_normalized h)
  intro k
  rw [show phaseWord k (segment M w p) = reference k p from agree k, reference_log, ratio_at_marks]

/-- `signed_identifies` with the logarithm replaced by any continuous reference clock.
The theorem identifies whichever clock supplied the signed defects. -/
theorem signed_identifies_any (f g : ℝ → ℝ) (cf : ContinuousOn f (Set.Icc 1 2))
    (cg : ContinuousOn g (Set.Icc 1 2)) (left : f 1 = g 1) (right : f 2 = g 2)
    (signed : ∀ n j, j < 2^n → defect f n j = defect g n j) : Set.EqOn f g (Set.Icc 1 2) := by
  have clog : ContinuousOn (Real.logb 2) (Set.Icc 1 2) := fun x hx =>
    (Real.continuousAt_logb (zero_lt_one.trans_le hx.1).ne').continuousWithinAt
  have key := signed_identifies (fun x => f x - g x + Real.logb 2 x) ((cf.sub cg).add clog)
    (by simp [left]) (by simp only [right, sub_self, zero_add]; exact Real.logb_self_eq_one (by norm_num))
    (fun n j hj => by
      have e := signed n j hj
      simp only [defect] at e ⊢
      linarith)
  intro x hx
  have e := key hx
  simp only at e
  linarith

/-! ### This installation against the relative-vertex theorem -/

/-- The supplied split at `3/2` admits no fit at the global minimax tolerance, for any
probes and any charges. `FittedMarks.relative_vertices` has no instance on it. -/
theorem supplied_partition_not_optimal (P : Partition 2) (split : P.vertex 1 = 3/2) (p : Probes)
    (c : Fin 2 → Charges) : ¬ FittedMarks.OptimalFit P p c := by
  intro fit
  have h := (P.two_cell_split p).1 ⟨c, fit⟩
  rw [split] at h
  have sq : (3/2:ℝ)^2 = 2 := by rw [h]; exact Real.sq_sqrt (by norm_num)
  norm_num at sq

/-- No two-cell installation with a rational split is an optimal fit: the optimum needs
the irrational vertex `√2`, which a rational register cannot be supplied with. -/
theorem rational_split_not_optimal (P : Partition 2) (q : ℚ) (split : P.vertex 1 = q) (p : Probes)
    (c : Fin 2 → Charges) : ¬ FittedMarks.OptimalFit P p c := by
  intro fit
  have h := (P.two_cell_split p).1 ⟨c, fit⟩
  rw [split] at h
  exact irrational_sqrt_two ⟨q, h⟩

/-- Sharpness on the supplied partition: with midpoint probes it admits exactly the
tolerances from `log₂(25/24)/4` upward. -/
theorem supplied_tolerance (P : Partition 2) (split : P.vertex 1 = 3/2) (τ : ℝ) :
    P.Admits FittedMarks.midpoint τ ↔ L (25/24) / 4 ≤ τ := by
  have r0 : P.ratio 0 = 3/2 := by
    change P.vertex 1 / P.vertex 0 = _
    rw [split, P.first]
    norm_num
  have r1 : P.ratio 1 = 4/3 := by
    change P.vertex (Fin.last 2) / P.vertex 1 = _
    rw [split, P.last]
    norm_num
  have small : FittedMarks.D (4/3) ≤ FittedMarks.D (3/2) := by
    unfold FittedMarks.D
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
  have val : FittedMarks.D (3/2) = L (25/24) := by
    unfold FittedMarks.D
    norm_num
  rw [P.admits_iff, Fin.forall_fin_two, r0, r1, FittedMarks.midpoint_loss (r := 3/2) (by norm_num),
    FittedMarks.midpoint_loss (r := 4/3) (by norm_num), ← val]
  constructor
  · exact fun h => h.1
  · exact fun h => ⟨h, by linarith⟩

/-- The global two-cell optimum is strictly smaller, so the supplied tolerance is sharp
only for the supplied partition. -/
theorem supplied_above_minimax :
    FittedMarks.midpoint.loss (Partition.commonRatio 2 - 1) < L (25/24) / 4 := by
  let P : Partition 2 :=
    { vertex := ![1, 3/2, 2]
      first := rfl
      last := rfl
      increasing := by
        intro i j h
        fin_cases i <;> fin_cases j <;> simp_all <;> norm_num }
  have split : P.vertex 1 = 3/2 := rfl
  have least := Partition.minimax FittedMarks.midpoint (N := 2) (by decide)
  have admits : P.Admits FittedMarks.midpoint (L (25/24) / 4) := (supplied_tolerance P split _).2 le_rfl
  rcases (least.2 ⟨P, admits⟩).lt_or_eq with lt | eq
  · exact lt
  · exfalso
    rw [← eq] at admits
    have root := (P.two_cell_split FittedMarks.midpoint).1 admits
    rw [split] at root
    have sq : (3/2:ℝ)^2 = 2 := by rw [root]; exact Real.sq_sqrt (by norm_num)
    norm_num at sq

/-- The retained vertex of this installation is not at half a turn. -/
theorem supplied_vertex_phase : 1/2 < outer ∧ outer < 5/8 := by
  obtain ⟨a,b,_,_⟩ := strict_cells
  rw [measured_legs.1]
  unfold d0 at a b
  constructor <;> linarith

/-- What the rational construction repairs in `ReadingControls.probe_fit_changes`: keep
zero charges on every incoming zero and put the origin's sharp error in one seed held
outside the charge table. The seed is the tolerance itself and cancels in differences. -/
theorem seeded_consistent_sharp :
    let p := FittedMarks.midpoint
    let τ := p.loss (2/1-1)
    ∃ (seed : ℝ) (w : Reader.Charge Unit), CoordinateReading.zeroFalse w = w ∧ seed = τ ∧
      Fits (p.target 1 2) (fun u v => seed + ReadingControls.readTwo w u v) τ := by
  dsimp only
  let p := FittedMarks.midpoint
  obtain ⟨c, fit⟩ := (p.canFit_cell_iff (a := 1) (b := 2) (by norm_num) (by norm_num) _).2 le_rfl
  have origin := FittedMarks.cell_errors p (a := 1) (b := 2) (by norm_num) (by norm_num) c fit false false
  have e : FittedMarks.reading p 1 2 c false false - Real.logb 2 (p.sample 1 2 false false) =
      c.row false + c.col false := by
    simp [FittedMarks.reading, Probes.sample, Charges.score]
  rw [e, if_pos rfl] at origin
  refine ⟨c.row false + c.col false,
    fun i _ b => if b then (if i = 0 then c.row true - c.row false else c.col true - c.col false) else 0,
    ?_, origin, ?_⟩
  · funext i s b
    cases b <;> simp [CoordinateReading.zeroFalse]
  · intro u v
    have same : c.row false + c.col false + ReadingControls.readTwo
        (fun i _ b => if b then (if i = 0 then c.row true - c.row false else c.col true - c.col false) else 0)
        u v = c.score u v := by
      cases u <;> cases v <;> simp [ReadingControls.readTwo, Reader.run, Charges.score] <;> ring
    beta_reduce
    rw [same]
    exact fit u v

/-- The remaining gap of the frozen departure is twice the sharp tolerance of the supplied
partition: the root-relative reading at the midpoint `5/4` is low by `2τ`. -/
theorem gap_is_twice_supplied_tolerance : gap = 2 * (L (25/24) / 4) ∧ d0 - d1 = -gap := by
  have bal := refined_balance.1
  unfold gap
  unfold d0 d1 at *
  constructor <;> linarith

/-! ### Shifted logarithms: a control on the fitted-polygon route -/

/-- The logarithm of the binade measured from the origin `-s` instead of `0`. -/
noncomputable def shifted (s x : ℝ) := L ((x+s)/(1+s)) / L ((2+s)/(1+s))

theorem shifted_normalized {s : ℝ} (hs : -1 < s) : shifted s 1 = 0 ∧ shifted s 2 = 1 := by
  have pos : 0 < 1+s := by linarith
  have big : 1 < (2+s)/(1+s) := by rw [one_lt_div pos]; linarith
  constructor
  · simp [shifted, div_self pos.ne']
  · exact div_self (Real.logb_pos (by norm_num) big).ne'

theorem shifted_zero : shifted 0 = Real.logb 2 := by
  funext x
  simp [shifted]

/-- Both the phase increment of a cell and its signed midpoint defect depend only on the
shifted endpoint ratio `(b+s)/(a+s)`, through the same two functions as for `s = 0`. -/
theorem shifted_cell {s a b : ℝ} (hs : -1 < s) (ha : 1 ≤ a) (hab : a ≤ b) :
    shifted s b - shifted s a = L ((b+s)/(a+s)) / L ((2+s)/(1+s)) ∧
    2 * shifted s ((a+b)/2) - shifted s a - shifted s b =
      FittedMarks.D ((b+s)/(a+s)) / L ((2+s)/(1+s)) := by
  have pos : 0 < 1+s := by linarith
  have ap : 0 < a+s := by linarith
  have bp : 0 < b+s := by linarith
  have mp : 0 < (a+b)/2+s := by linarith
  have ea : L ((a+s)/(1+s)) = L (a+s) - L (1+s) := Real.logb_div ap.ne' pos.ne'
  have eb : L ((b+s)/(1+s)) = L (b+s) - L (1+s) := Real.logb_div bp.ne' pos.ne'
  have em : L (((a+b)/2+s)/(1+s)) = L ((a+b)/2+s) - L (1+s) := Real.logb_div mp.ne' pos.ne'
  have er : L ((b+s)/(a+s)) = L (b+s) - L (a+s) := Real.logb_div bp.ne' ap.ne'
  have shape : (1 + (b+s)/(a+s))^2/(4*((b+s)/(a+s))) = ((a+b)/2+s)^2/((a+s)*(b+s)) := by
    field_simp
    ring
  have ed : FittedMarks.D ((b+s)/(a+s)) = 2 * L ((a+b)/2+s) - L (a+s) - L (b+s) := by
    unfold FittedMarks.D
    rw [shape, Real.logb_div (pow_ne_zero 2 mp.ne') (mul_pos ap bp).ne', Real.logb_pow,
      Real.logb_mul ap.ne' bp.ne']
    push_cast
    ring
  unfold shifted
  rw [ea, eb, em, er, ed]
  constructor <;> ring

/-- For `s = 1` the split `√6 - 1` gives both cells the same shifted ratio, hence equal
phase increments and equal signed defects, and it sits at exactly half a turn. It is not
the logarithmic halfway mark `√2`. -/
theorem shifted_halfway :
    (Real.sqrt 6 - 1 + 1)/(1+1) = (2+1)/(Real.sqrt 6 - 1 + 1) ∧
    shifted 1 (Real.sqrt 6 - 1) = 1/2 ∧ Real.sqrt 6 - 1 ≠ Real.sqrt 2 := by
  have six : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have two : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have pos : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  have pos2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · rw [div_eq_div_iff (by norm_num) (by linarith)]
    nlinarith
  · have sq : (Real.sqrt 6 / 2)^2 = 3/2 := by rw [div_pow, six]; norm_num
    have h : L ((Real.sqrt 6 / 2)^2) = 2 * L (Real.sqrt 6 / 2) := by
      rw [Real.logb_pow]
      norm_num
    rw [sq] at h
    have top : 0 < L (3/2) := Real.logb_pos (by norm_num) (by norm_num)
    rw [shifted, show (Real.sqrt 6 - 1 + 1)/(1+1) = Real.sqrt 6 / 2 by ring,
      show ((2:ℝ)+1)/(1+1) = 3/2 by norm_num, h]
    have ne : L (Real.sqrt 6 / 2) ≠ 0 := by
      intro z
      rw [z] at h
      linarith
    field_simp
  · intro eq
    have e : Real.sqrt 6 = Real.sqrt 2 + 1 := by linarith
    have sq : Real.sqrt 6 ^ 2 = (Real.sqrt 2 + 1)^2 := by rw [e]
    rw [six] at sq
    have lin : 2 * Real.sqrt 2 = 3 := by nlinarith
    have bad : (2 * Real.sqrt 2)^2 = 9 := by rw [lin]; norm_num
    nlinarith

/-! ### A release tied away from the root -/

/-- A gate that offers three pulses only after the first bit. On `11` Dido ties at
`3/2`, away from the root. On `01` the tie is still at the root. -/
def laterGate : Release.Gate Bool := fun i _ => if i = 1 then some 3 else none

/-- The receiver's reference on `11` squares the ratio `7/6` of the marks `7/4` and `3/2`. -/
theorem native_11 : reference 3 [true] = [false,false,true] := by
  have ratio : ReadingPair.mark ([true] ++ [true]) / ReadingPair.mark [true] = 7/6 := by
    norm_num [ReadingPair.mark, SquareCarry.edge, Reader.address]
  have lo := (powers_le_iff 7 6 8 1 (by decide) (by decide)).1 (by decide)
  have hi := lt_of_not_ge ((powers_le_iff 7 6 4 1 (by decide) (by decide)).not.mp (by decide))
  norm_num at lo hi
  rw [reference_log, ratio]
  have norm : L (7/6) ∈ Set.Ico (0:ℝ) 1 := log_normalized ⟨by norm_num, by norm_num⟩
  refine phaseWord_of_interval norm 3 [false,false,true] rfl ?_
  norm_num [Reader.address, Bool.toNat]
  constructor <;> linarith

/-- Soundness for the later gate is one word comparison for each first bit. -/
theorem later_sound (w : Reader.Charge Bool)
    (h0 : phaseWord 3 (1/4 + w 1 false true) = reference 3 [false])
    (h1 : phaseWord 3 (1/4 + w 1 true true) = reference 3 [true]) :
    Release.Sound DepartureMass.latest laterGate (fun _ => True) w := by
  intro m s k arm
  rw [Release.installed_sound_iff]
  intro p elig
  obtain ⟨len, st, _, _⟩ := elig
  have armed : m = 1 ∧ k = 3 := by
    by_cases h : m = 1
    · simp [laterGate, h] at arm
      exact ⟨h, arm.symm⟩
    · simp [laterGate, h] at arm
  obtain ⟨rfl, rfl⟩ := armed
  obtain ⟨b, rfl⟩ : ∃ b, p = [b] := List.length_eq_one_iff.mp len
  cases b
  · obtain rfl : false = s := st
    rw [quarter]
    exact h0
  · obtain rfl : true = s := st
    rw [quarter]
    exact h1

/-- With the tie at `3/2` the table with every charge zero fails at three pulses.
Its piece `1/4` reads `010`, and the reference on `7/6` reads `001`. -/
theorem zero_table_fails_away_from_root :
    ¬ Release.Sound DepartureMass.latest laterGate (fun _ => True) (fun _ _ _ => (0:ℝ)) := by
  intro sound
  have agree := sound 1 true 3 (by simp [laterGate]) [true] ⟨rfl, rfl, rfl, trivial⟩
  rw [Agrees, segment_charge] at agree
  have w1 : phaseWord 3 (1/4 : ℝ) = promise :=
    phaseWord_of_interval (by constructor <;> norm_num) 3 promise rfl
      (by norm_num [Reader.address, Bool.toNat])
  simp only [List.length_singleton, add_zero] at agree
  rw [quarter, w1, native_11] at agree
  revert agree
  decide

/-- The chord table that knows the cell. After a first bit `1` it advances over half
of the cell from `3/2` to `2`. Elsewhere it is the installed table. -/
noncomputable def cellCharge : Reader.Charge Bool := fun i s b =>
  if i = 1 ∧ s = true ∧ b = true then L (4/3) / 2 - 1/4 else charge i s b

/-- The chord table passes the same gate on both releases. -/
theorem chord_passes_away_from_root :
    Release.Sound DepartureMass.latest laterGate (fun _ => True) cellCharge := by
  have mid : (1/4 : ℝ) + charge 1 false true = d0 := by
    rw [charge, show tickFactor 1 true = oldEnd/C0 by decide +kernel, decoded_old, quarter]
    simp only [Bool.toNat_true, Nat.cast_one, one_mul]
    ring
  apply later_sound
  · have same : cellCharge 1 false true = charge 1 false true := by simp [cellCharge]
    rw [same, mid]
    exact squaring_separates.1
  · have cell : cellCharge 1 true true = L (4/3) / 2 - 1/4 := by simp [cellCharge]
    have lo := (powers_le_iff 4 3 4 1 (by decide) (by decide)).1 (by decide)
    have hi := lt_of_not_ge ((powers_le_iff 4 3 2 1 (by decide) (by decide)).not.mp (by decide))
    norm_num at lo hi
    rw [cell, native_11]
    refine phaseWord_of_interval (by constructor <;> linarith) 3 [false,false,true] rfl ?_
    norm_num [Reader.address, Bool.toNat]
    constructor <;> linarith

end Landfall.CompetingClocks

#print axioms Landfall.CompetingClocks.square_witness
#print axioms Landfall.CompetingClocks.register_rescaling
#print axioms Landfall.CompetingClocks.family_defect
#print axioms Landfall.CompetingClocks.family_fit
#print axioms Landfall.CompetingClocks.gap_is_half_defect
#print axioms Landfall.CompetingClocks.log_inserted_run
#print axioms Landfall.CompetingClocks.reflected_inserted_run
#print axioms Landfall.CompetingClocks.reflected_estimate
#print axioms Landfall.CompetingClocks.reflected_issued_01
#print axioms Landfall.CompetingClocks.reflected_issued_1
#print axioms Landfall.CompetingClocks.reflected_words
#print axioms Landfall.CompetingClocks.squaring_separates
#print axioms Landfall.CompetingClocks.chord_clock
#print axioms Landfall.CompetingClocks.chord_words
#print axioms Landfall.CompetingClocks.chord_inserted_run
#print axioms Landfall.CompetingClocks.all_pulses_force_ratio
#print axioms Landfall.CompetingClocks.signed_identifies_any
#print axioms Landfall.CompetingClocks.supplied_partition_not_optimal
#print axioms Landfall.CompetingClocks.supplied_tolerance
#print axioms Landfall.CompetingClocks.supplied_above_minimax
#print axioms Landfall.CompetingClocks.seeded_consistent_sharp
#print axioms Landfall.CompetingClocks.gap_is_twice_supplied_tolerance
#print axioms Landfall.CompetingClocks.shifted_cell
#print axioms Landfall.CompetingClocks.shifted_halfway
#print axioms Landfall.CompetingClocks.fitted_sound
#print axioms Landfall.CompetingClocks.affine_sound
#print axioms Landfall.CompetingClocks.reflected_unsound
#print axioms Landfall.CompetingClocks.rational_split_not_optimal
#print axioms Landfall.CompetingClocks.native_11
#print axioms Landfall.CompetingClocks.zero_table_fails_away_from_root
#print axioms Landfall.CompetingClocks.chord_passes_away_from_root
