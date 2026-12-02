import AfterRelease
import Arithmetic.Reversal
import Mathlib.Topology.Instances.AddCircle.Defs

/-! A post-release experiment. A departure and an arrival are different events.
The arrival test compares a translated point with an independently installed peg. -/
namespace Landfall.Rendezvous

open AfterRelease Pulse
local notation "L" => Real.logb 2
abbrev Wheel := AddCircle (1 : ℝ)

/- What can a receiver infer from the ordinary output of the known producer? -/
noncomputable abbrev issue := Release.run DepartureMass.latest gate charge
noncomputable def heard (tape : List Bool) :=
  (issue tape).map fun (x,h) => phaseWord h x

theorem stopped (tape suffix : List Bool) {out : ℝ × ℕ} (h : issue tape = some out) :
    issue (tape ++ suffix) = some out := by
  unfold issue at *
  rw [Release.run_eq_scan] at h ⊢
  rw [Release.scan_append]
  cases e : Release.scan DepartureMass.latest gate 0 DepartureMass.latest.start tape <;> simp_all

private theorem disarmed (tail : List Bool) (i : ℕ) (s : Bool) (hi : 2 ≤ i) :
    Release.scan DepartureMass.latest gate i s tail = none := by
  induction tail generalizing i s with
  | nil => rfl
  | cons b tail ih =>
    have off : gate i s = none := if_neg (by omega)
    cases b <;> simp [Release.scan, off, ih _ _ (by omega : 2 ≤ i+1)]

private theorem issue_one : issue [true] = some (L (3/2),3) := by
  rw [issue, Release.run_eq_scan]
  change some (LastBit.spacing 0 + charge 0 false true,3) = _
  have power : tickFactor 0 true = (3/2 : ℚ)^4 := by decide +kernel
  simp [charge,power,read4,Real.logb_pow,Bool.toNat]

private theorem outer_word : phaseWord 3 (L (3/2)) = [true,false,false] := by
  have h := RatioRecord.read_ratio 3 (3/2) (by constructor <;> norm_num)
  rw [show word squareStep 3 (3/2 : ℚ) = [true,false,false] by decide +kernel] at h
  simpa using h.symm

/-- All finite tapes, including silence, dead gates, and unread suffixes. -/
theorem heard_cases (tape : List Bool) : heard tape =
    match tape with
    | true :: _ => some [true,false,false]
    | false :: true :: _ => some promise
    | _ => none := by
  cases tape with
  | nil => rfl
  | cons b tail =>
    cases b
    · cases tail with
      | nil => rfl
      | cons c rest =>
        cases c
        · unfold heard issue
          rw [Release.run_eq_scan]
          change ((Release.scan DepartureMass.latest gate 2 false rest).map _).map _ = none
          rw [disarmed rest 2 false (by decide)]
          rfl
        · change heard ([false,true] ++ rest) = _
          rw [heard, stopped _ _ issued_01]
          simp [three_bits le_rfl decoded_correction.2.le]
    · change heard ([true] ++ tail) = _
      rw [heard, stopped _ _ issue_one]
      simp [outer_word]

/-- Published three-bit wire from a normalized scale-four register.
The address j is characterized by 2^j ≤ V² < 2^(j+1). -/
def wire3 (V : ℚ) : Option (List Bool) := do
  let j ← (List.range 8).find? fun j => decide ((2:ℚ)^j ≤ V^2 ∧ V^2 < 2^(j+1))
  return [j.testBit 2,j.testBit 1,j.testBit 0]

theorem measured_wire (tail : List Bool) : wire3 (oldEnd/C0) = heard ([false,true]++tail) := by
  rw [heard_cases]
  change wire3 (oldEnd/C0) = some promise
  decide +kernel

def cellRatio (p : List Bool) := RatioRecord.fullRatio (2^p.length + Reader.address p)
def nativeWord (p : List Bool) := word squareStep 3 (RatioRecord.childRatio (cellRatio p) false)
def identify (w : List Bool) : Option (List Bool) :=
  [[],[false]].find? fun p => nativeWord p == w

theorem identify_words : identify promise = some [false] ∧
    identify [true,false,false] = some [] := by decide +kernel

theorem identifies_01 (tape : List Bool) :
    (heard tape).bind identify = some [false] ↔ [false,true].IsPrefix tape := by
  rw [heard_cases]
  cases tape with
  | nil => simp
  | cons b tail =>
    cases b <;> cases tail <;> simp [identify_words.2]
    next c rest => cases c <;> simp [identify_words.1]

/- The right leg and the outer peg are computed before learning the proposed departure. -/
inductive Travel | fittedHalf | physicalRatio deriving DecidableEq, Repr

def rightPower (r : ℚ) : Travel → ℚ
  | .fittedHalf => r^2
  | .physicalRatio => (RatioRecord.childRatio r true)^4

structure Ticket where
  parent : ℚ
  original : ℚ
  word : List Bool
  deriving DecidableEq, Repr

/-- Compile the retained data for this particular left-half experiment. -/
def receive (w : List Bool) : Option Ticket := do
  let p ← identify w
  if p != [false] then none else return ⟨cellRatio p, tickFactor p.length true, w⟩

def retained : Ticket := ⟨cellRatio [false], oldEnd/C0, promise⟩
theorem receives_actual (suffix : List Bool) :
    (heard ([false,true] ++ suffix)).bind receive = some retained := by
  rw [heard_cases]
  change receive promise = some retained
  decide +kernel

theorem physical_inputs :
    ReadingPair.mark [false] = 1 ∧ ReadingPair.mark [false,true] = 5/4 ∧
    retained.parent = 3/2 ∧ retained.original = 9/4 ∧
    RatioRecord.childRatio retained.parent false = 5/4 ∧
    RatioRecord.childRatio retained.parent true = 6/5 := by
  refine ⟨?_,?_,by decide +kernel⟩ <;>
    norm_num [ReadingPair.mark, SquareCarry.edge, Reader.address, Bool.toNat]

structure Desk where
  power : ℚ
  word : List Bool
  remainder : ℚ
  deriving DecidableEq, Repr

def openDesk (t : Ticket) : Desk :=
  let q := RatioRecord.childRatio t.parent false
  ⟨t.original, t.word, q^(2^t.word.length) / 2^(Reader.address t.word)⟩

inductive Service | pulse | insertMidpoint deriving DecidableEq, Repr

def corrected (t : Ticket) := t.original * (factor 1 t.parent)^2

def serve (t : Ticket) (s : Desk) : Service → Desk
  | .pulse =>
    let (b, r) := squareStep s.remainder
    {s with word := s.word ++ [b], remainder := r}
  | .insertMidpoint => {s with power := corrected t}

theorem serve_evidence (t : Ticket) (s : Desk) (jobs : List Service)
    (ev : Evidence (RatioRecord.childRatio t.parent false) s.word s.remainder) :
    let final := jobs.foldl (serve t) s
    Evidence (RatioRecord.childRatio t.parent false) final.word final.remainder := by
  induction jobs generalizing s with
  | nil => exact ev
  | cons j js ih =>
    apply ih
    cases j
    · exact append_square ev
    · exact ev

theorem served_power (t : Ticket) (s : Desk) (jobs : List Service) :
    (jobs.foldl (serve t) s).power =
      if Service.insertMidpoint ∈ jobs then corrected t else s.power := by
  induction jobs generalizing s with
  | nil => simp
  | cons j js ih =>
    rw [List.foldl_cons,ih]
    cases j <;> by_cases h : Service.insertMidpoint ∈ js <;> simp [serve,h]

/-- Eve departs between the two lists. Her departure is retained independently
of any further edits to Dido's desk. Travel uses the installed right leg. -/
structure Voyage where
  departure : ℚ
  arrival : ℚ
  finalDesk : Desk
  deriving DecidableEq, Repr

def sail (t : Ticket) (law : Travel) (before after : List Service) : Voyage :=
  let ready := before.foldl (serve t) (openDesk t)
  ⟨ready.power, ready.power * rightPower t.parent law, after.foldl (serve t) ready⟩

theorem native_report (law : Travel) (before after : List Service) :
    let s := (sail retained law before after).finalDesk
    Evidence (5/4) s.word s.remainder ∧ phaseWord s.word.length d1 = s.word := by
  have start : Evidence (RatioRecord.childRatio retained.parent false)
      (openDesk retained).word (openDesk retained).remainder := by unfold Evidence; decide +kernel
  have ev := serve_evidence retained _ after (serve_evidence retained _ before start)
  rw [physical_inputs.2.2.2.2.1] at ev
  exact ⟨ev,by simpa [d1,sail] using evidence_word (q := (5/4 : ℚ)) (by constructor <;> norm_num) ev⟩

def peg (t : Ticket) := t.parent^4

theorem arrives_iff (law : Travel) (before after : List Service) :
    (sail retained law before after).arrival = peg retained ↔
      match law with
      | .physicalRatio => Service.insertMidpoint ∈ before
      | .fittedHalf => Service.insertMidpoint ∉ before := by
  change (before.foldl (serve retained) (openDesk retained)).power * _ = _ ↔ _
  rw [served_power]
  cases law <;> by_cases h : Service.insertMidpoint ∈ before <;> simp only [h,if_true,if_false] <;>
    decide +kernel

/-- Same work, same final certificate and desk, same right leg. Only the
position read at departure differs. All quantities come from the return values. -/
theorem change_order :
    let early := sail retained .physicalRatio [.pulse,.insertMidpoint] []
    let late := sail retained .physicalRatio [.pulse] [.insertMidpoint]
    early.finalDesk = late.finalDesk ∧ late.finalDesk.word = nativeFour ∧
    early.departure = 625/256 ∧ late.departure = 9/4 ∧
    early.arrival = peg retained ∧ late.arrival ≠ peg retained := by decide +kernel

theorem final_desk_insufficient :
    ¬ ∃ verdict : Desk → Bool, ∀ before after,
      let trip := sail retained .physicalRatio before after
      verdict trip.finalDesk = true ↔ trip.arrival = peg retained := by
  rintro ⟨verdict,sound⟩
  have early := (sound [.pulse,.insertMidpoint] []).2 change_order.2.2.2.2.1
  rw [change_order.1] at early
  exact change_order.2.2.2.2.2 ((sound [.pulse] [.insertMidpoint]).1 early)

/- Exact point contact on the rooted, oriented circle, including its winding ambiguity. -/
def Meets (departure travel target : ℝ) : Prop :=
  (departure : Wheel) + (travel : Wheel) = (target : Wheel)

theorem backwards (x r t : ℝ) : Meets x r t ↔ (x : Wheel) = ((t-r : ℝ) : Wheel) :=
  eq_sub_iff_add_eq.symm

private theorem in_turn {x : ℝ} (hx : x ∈ Set.Icc d0 d1) : x ∈ Set.Ico 0 (0+1) := by
  obtain ⟨lo,hi,_⟩ := displacement_cells
  constructor <;> linarith [hx.1,hx.2,lo.1,hi.2]

noncomputable def required : Travel → ℝ
  | .fittedHalf => d0
  | .physicalRatio => d1

noncomputable abbrev leg (law : Travel) := read4 (rightPower retained.parent law)
noncomputable abbrev outer := read4 (peg retained)

theorem measured_legs : outer = L (3/2) ∧ leg .fittedHalf = d0 ∧ leg .physicalRatio = L (6/5) := by
  have total : peg retained = (3/2 : ℚ)^4 := by decide +kernel
  have coarse : rightPower retained.parent .fittedHalf = oldEnd/C0 := by decide +kernel
  have fine : rightPower retained.parent .physicalRatio = (6/5 : ℚ)^4 := by decide +kernel
  refine ⟨?_,by rw [leg,coarse,decoded_old],?_⟩
  · rw [outer,total,read4,Rat.cast_pow,Real.logb_pow]
    norm_num
  · rw [leg,fine,read4,Rat.cast_pow,Real.logb_pow]
    norm_num

theorem balance (law : Travel) : outer - leg law = required law := by
  cases law
  · rw [measured_legs.1,measured_legs.2.1]
    exact right_half_decreases.1
  · rw [measured_legs.1,measured_legs.2.2,← right_half_decreases.2.1]
    simp [required]

/-- The target mentions only the outer peg. The last motion forces the intermediate mark. -/
theorem departure_forced {x : ℝ} (hx : x ∈ Set.Icc d0 d1) (law : Travel) :
    Meets x (leg law) outer ↔ x = required law := by
  rw [backwards,balance]
  apply AddCircle.coe_eq_coe_iff_of_mem_Ico (in_turn hx)
  apply in_turn
  cases law <;> simp [required,decoded_correction.2.le]

/-- Trace one positively oriented arc at constant speed during its time slot. -/
def sweep (a b : ℝ) := (fun s : ℝ => a+s*(b-a)) '' Set.Icc 0 1

private theorem sweep_range {a b : ℝ} (lt : a < b) : sweep a b = Set.Icc a b := by
  ext x
  constructor
  · rintro ⟨s,⟨lo,hi⟩,rfl⟩
    have h := sub_pos.mpr lt
    constructor
    · linarith [mul_nonneg lo h.le]
    · linarith [mul_le_mul_of_nonneg_right hi h.le]
  · rintro ⟨lo,hi⟩
    have h := sub_pos.mpr lt
    refine ⟨(x-a)/(b-a),⟨div_nonneg (sub_nonneg.mpr lo) h.le,(div_le_one h).2 (by linarith)⟩,?_⟩
    dsimp only
    rw [div_mul_cancel₀ _ h.ne']
    ring

/-- With three successive time slots, any admissible intermediate point gives
one forward circuit through 0, x, outer, 1. Erasing the slots gives the same circle. -/
theorem unmarked_route {x : ℝ} (hx : x ∈ Set.Icc d0 d1) :
    (fun z : ℝ => (z : Wheel)) '' (sweep 0 x ∪ sweep x outer ∪ sweep outer 1) = Set.univ := by
  have bounds := displacement_cells
  have total : outer = d0+d0 := by linarith [measured_legs.1,right_half_decreases.1]
  have a : 0 < x := by linarith [hx.1,bounds.1.1]
  have b : x < outer := by linarith [hx.2,bounds.1.1,bounds.2.1.2]
  have c : outer < 1 := by linarith [bounds.1.2]
  rw [sweep_range a,sweep_range b,sweep_range c,Set.Icc_union_Icc_eq_Icc a.le b.le,
      Set.Icc_union_Icc_eq_Icc (a.trans b).le c.le]
  apply Set.eq_univ_of_forall
  intro y
  let s := AddCircle.equivIco (1:ℝ) 0 y
  exact ⟨(s:ℝ),⟨s.property.1,by simpa using s.property.2.le⟩,AddCircle.coe_equivIco ..⟩

private theorem corrected_reading : read4 (corrected retained) = d1 := by
  rw [show corrected retained = newEnd/C1 by decide +kernel, decoded_new]

private theorem read4_mul {a b : ℚ} (ha : 0<a) (hb : 0<b) :
    read4 (a*b) = read4 a + read4 b := by
  have ap : (a:ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  have bp : (b:ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  simp only [read4,Rat.cast_mul,Real.logb_mul ap bp,add_div]

theorem departure_reading (law : Travel) (before after : List Service) :
    read4 (sail retained law before after).departure =
      if Service.insertMidpoint ∈ before then d1 else d0 := by
  simp only [sail,served_power]
  split
  · exact corrected_reading
  · exact decoded_old

/-- The rational comparison performed on board agrees with contact of the actual circle points. -/
theorem contact_iff_test (law : Travel) (before after : List Service) :
    let trip := sail retained law before after
    Meets (read4 trip.departure) (leg law) outer ↔ trip.arrival = peg retained := by
  dsimp only
  rw [departure_reading,arrives_iff]
  have le := decoded_correction.2.le
  split <;> rename_i h
  · rw [departure_forced ⟨le,le_rfl⟩]
    cases law <;> simp [required,h,decoded_correction.2.ne']
  · rw [departure_forced ⟨le_rfl,le⟩]
    cases law <;> simp [required,h,decoded_correction.2.ne]

theorem arrival_reading (law : Travel) (before after : List Service) :
    let trip := sail retained law before after
    read4 trip.arrival = read4 trip.departure + leg law := by
  apply read4_mul
  · rw [served_power]
    split <;> decide +kernel
  · cases law <;> decide +kernel

/-- The ordinary reversal names the object that was actually issued. A return
to the original root by that recorded motion also forces the old departure. -/
theorem return_by_issued (tail : List Bool) {x : ℝ} (hx : x ∈ Set.Icc d0 d1) :
    Reversal.reverseRelease (issue ([false,true] ++ tail)) = some (Reversal.reverse d0) ∧
    (Meets x (Reversal.reverse d0).backward 0 ↔ x = d0) := by
  refine ⟨by rw [stopped _ _ issued_01]; rfl,?_⟩
  have h := displacement_cells.1
  have range : d0 ∈ Set.Ico 0 1 := by constructor <;> linarith [h.1,h.2]
  have f := Int.fract_eq_self.mpr range
  have neg := Int.fract_neg (show Int.fract d0 ≠ 0 by rw [f]; linarith [h.1])
  change Meets x (Int.fract (-d0)) 0 ↔ _
  rw [neg,f,backwards,show 0-(1-d0) = d0-1 by ring,AddCircle.coe_sub,AddCircle.coe_period,sub_zero]
  exact AddCircle.coe_eq_coe_iff_of_mem_Ico (in_turn hx) (in_turn ⟨le_rfl,decoded_correction.2.le⟩)

private theorem shift_steering (x r u t : ℝ) : Meets x (r+u) t ↔ Meets (x+u) r t := by
  change (((x+(r+u) : ℝ) : Wheel) = _) ↔ (((x+u+r : ℝ) : Wheel) = _)
  rw [show x+(r+u) = x+u+r by ring]

theorem steered_contact (x u : ℝ) (law : Travel) :
    Meets x (leg law+u) outer ↔ (x : Wheel) + (u : Wheel) = (required law : Wheel) := by
  rw [shift_steering,backwards,balance,AddCircle.coe_add]

/-- When an additional signed movement is legal after the departure, the
least absolute steering budget for the frozen piece is precisely the gap. -/
theorem steering_budget (budget : ℝ) :
    (∃ u : ℝ, |u| ≤ budget ∧ Meets d0 (leg .physicalRatio + u) outer) ↔ d1-d0 ≤ budget := by
  constructor
  · rintro ⟨u,hu,hit⟩
    by_contra! small
    have same := (steered_contact ..).1 hit
    change ((d0+u : ℝ) : Wheel) = (d1 : Wheel) at same
    obtain ⟨lo,hi,_⟩ := displacement_cells
    obtain ⟨lower,upper⟩ := abs_le.mp hu
    have range : d0+u ∈ Set.Ico 0 (0+1) := by
      constructor <;> linarith [lo.1,hi.2]
    have eq := (AddCircle.coe_eq_coe_iff_of_mem_Ico range (in_turn ⟨decoded_correction.2.le,le_rfl⟩)).1 same
    linarith
  · intro enough
    refine ⟨d1-d0,by rwa [abs_of_nonneg (sub_nonneg.mpr decoded_correction.2.le)],?_⟩
    rw [shift_steering,show d0+(d1-d0) = d1 by ring,departure_forced ⟨decoded_correction.2.le,le_rfl⟩]
    rfl

/-- One program can respond to a disclosed law before departure. Withholding
the law until after an unsteered departure makes a uniform catch impossible. -/
theorem disclosed_or_hidden :
    (∀ law : Travel, (sail retained law
      (match law with | .fittedHalf => [] | .physicalRatio => [.insertMidpoint]) []).arrival = peg retained) ∧
    ¬ ∃ x : ℝ, ∀ law : Travel, Meets x (leg law) outer := by
  constructor
  · intro law
    cases law <;> decide +kernel
  · rintro ⟨x,hit⟩
    have old := (backwards ..).1 (hit .fittedHalf)
    have new := (backwards ..).1 (hit .physicalRatio)
    rw [balance] at old new
    have le := decoded_correction.2.le
    exact decoded_correction.2.ne
      ((AddCircle.coe_eq_coe_iff_of_mem_Ico (in_turn ⟨le_rfl,le⟩) (in_turn ⟨le,le_rfl⟩)).1
        (old.symm.trans new))

private theorem gap_short : 0 ≤ d1-d0 ∧ d1-d0 < 1/2 := by
  obtain ⟨lo,hi,_⟩ := displacement_cells
  exact ⟨sub_nonneg.mpr decoded_correction.2.le, by linarith [lo.1,hi.2]⟩

/-- No other lift of this small positive gap can reduce the steering cost. -/
private theorem least_lift {v : ℝ} (same : (v : Wheel) = ((d1-d0 : ℝ) : Wheel)) :
    d1-d0 ≤ |v| := by
  by_contra! small
  obtain ⟨lower,upper⟩ := abs_lt.mp small
  have vr : v ∈ Set.Ico (-(1/2)) (-(1/2)+1) := by constructor <;> linarith [gap_short.2]
  have dr : d1-d0 ∈ Set.Ico (-(1/2)) (-(1/2)+1) := by constructor <;> linarith [gap_short.1,gap_short.2]
  have eq := (AddCircle.coe_eq_coe_iff_of_mem_Ico vr dr).1 same
  linarith

/-- The departure is chosen before Eve discloses the right-leg law. An actual
signed trim may be applied after disclosure and before testing point contact. -/
theorem late_choice_budget (budget : ℝ) :
    (∃ x : ℝ, ∀ law : Travel, ∃ u : ℝ, |u| ≤ budget ∧ Meets x (leg law+u) outer) ↔
      (d1-d0)/2 ≤ budget := by
  constructor
  · rintro ⟨x,respond⟩
    obtain ⟨u,hu,coarse⟩ := respond .fittedHalf
    obtain ⟨v,hv,fine⟩ := respond .physicalRatio
    have left := (steered_contact ..).1 coarse
    have right := (steered_contact ..).1 fine
    have same : ((v-u : ℝ) : Wheel) = ((d1-d0 : ℝ) : Wheel) := calc
      _ = ((x : Wheel) + (v : Wheel)) - ((x : Wheel) + (u : Wheel)) := by
        rw [AddCircle.coe_sub]; abel
      _ = _ := by rw [right,left]; rfl
    obtain ⟨ul,uu⟩ := abs_le.mp hu
    obtain ⟨vl,vu⟩ := abs_le.mp hv
    have cost : |v-u| ≤ 2*budget := abs_le.mpr ⟨by linarith,by linarith⟩
    linarith [least_lift same]
  · intro enough
    let x := (d0+d1)/2
    refine ⟨x,fun law => ⟨required law-x,?_,?_⟩⟩
    · cases law <;> dsimp [required,x]
      · rw [abs_of_nonpos (by linarith [gap_short.1])]
        linarith
      · rw [abs_of_nonneg (by linarith [gap_short.1])]
        linarith
    · rw [steered_contact,← AddCircle.coe_add]
      congr 1
      ring

/-- Scale eight represents the halfway deposition and either signed trim with
ordinary rational multiplication and division. The first operation gets no law. -/
def halfwayPower (t : Ticket) := t.original * corrected t
def trimPower (t : Ticket) : Travel → ℚ
  | .fittedHalf => 1 / (factor 1 t.parent)^2
  | .physicalRatio => (factor 1 t.parent)^2

theorem halfway_program (law : Travel) :
    halfwayPower retained * trimPower retained law * (rightPower retained.parent law)^2 =
      (peg retained)^2 := by cases law <;> decide +kernel

noncomputable def read8 (r : ℚ) : ℝ := read4 r / 2

theorem halfway_decodes :
    read8 (halfwayPower retained) = (d0+d1)/2 ∧
    read8 (trimPower retained .fittedHalf) = -(d1-d0)/2 ∧
    read8 (trimPower retained .physicalRatio) = (d1-d0)/2 := by
  constructor
  · unfold read8 halfwayPower
    rw [read4_mul (by decide +kernel) (by decide +kernel),corrected_reading,
      show read4 retained.original = d0 from decoded_old]
  · rw [show trimPower retained .fittedHalf = 1 / deltaFactor by decide +kernel,
      show trimPower retained .physicalRatio = deltaFactor by decide +kernel]
    unfold read8
    rw [one_div,show read4 deltaFactor⁻¹ = -read4 deltaFactor by
      simp [read4,Real.logb_inv,neg_div],decoded_correction.1]
    exact ⟨rfl,rfl⟩

theorem halfway_keeps_promise : phaseWord 3 (read8 (halfwayPower retained)) = promise := by
  rw [halfway_decodes.1]
  apply three_bits <;> linarith [decoded_correction.2]

/- How the controller obtains the bit it needs. Both instruments use an ordinary
pulse after adding a retained reversal. No law label is an input to either controller. -/
noncomputable def against (x ref : ℝ) := phaseWord 1 (x + Reversal.reversePhase ref)

private theorem against_sub (x ref : ℝ) : against x ref = phaseWord 1 (x-ref) := by
  unfold against phaseWord Reversal.reversePhase
  rw [show x+Int.fract (-ref) = (x-ref)-(⌊-ref⌋ : ℤ) by unfold Int.fract; ring,Int.fract_sub_intCast]

theorem side_pulse {x ref : ℝ} (lo : -(1/2) < x-ref) (hi : x-ref < 1/2) :
    against x ref = [decide (x < ref)] := by
  rw [against_sub,phaseWord]
  by_cases under : x < ref
  · have range : x-ref+1 ∈ Set.Ico 0 1 := by constructor <;> linarith
    rw [← Int.fract_add_one,Int.fract_eq_self.mpr range]
    simp [word,doubleStep,under,show 1 ≤ 2*(x-ref+1) by linarith]
  · have range : x-ref ∈ Set.Ico 0 1 := by constructor <;> linarith
    rw [Int.fract_eq_self.mpr range]
    simp [word,doubleStep,under,show ¬1 ≤ 2*(x-ref) by linarith]

def belowReference (actual ref : ℚ) := decide (actual < ref)
def prepare (t : Ticket) (under : Bool) := if under then corrected t else t.original

theorem ordinary_previews (law : Travel) : phaseWord 4 (leg law) = frozenFour := by
  cases law
  · rw [measured_legs.2.1,four_bits.1]
  · rw [measured_legs.2.2]
    have h := RatioRecord.read_ratio 4 (6/5) (by constructor <;> norm_num)
    rw [show word squareStep 4 (6/5 : ℚ) = frozenFour by decide +kernel] at h
    simpa using h.symm

/-- A preview of the independently specified right travel, against the actual
old piece, suffices before departure if that travel can subsequently be used. -/
theorem preview_program (law : Travel) :
    let r := rightPower retained.parent law
    let bit := belowReference r retained.original
    against (leg law) d0 = [bit] ∧ prepare retained bit * r = peg retained := by
  have width := gap_short
  have total := right_half_decreases.1
  have r := balance law
  rw [measured_legs.1] at r
  cases law <;> simp only [required] at r
  · rw [measured_legs.2.1,side_pulse (by linarith : -(1/2)<d0-d0) (by linarith)]
    simp only [lt_self_iff_false,decide_false]
    decide +kernel
  · rw [side_pulse (by linarith : -(1/2)<leg .physicalRatio-d0) (by linarith)]
    have sign : leg .physicalRatio < d0 := by linarith [decoded_correction.2]
    simp only [sign,decide_true]
    decide +kernel

/-- Keep the original departure even when the right leg is hidden. A pulse
after that leg can trigger a separate full correction before the arrival test. -/
theorem frozen_feedback (law : Travel) :
    let r := rightPower retained.parent law
    let gross := retained.original*r
    let bit := belowReference gross (peg retained)
    against (read4 gross) outer = [bit] ∧
      gross * (if bit then (factor 1 retained.parent)^2 else 1) = peg retained := by
  dsimp only
  have pos : 0 < rightPower retained.parent law := by cases law <;> decide +kernel
  have sum : outer = d0+d0 := by linarith [measured_legs.1,right_half_decreases.1]
  rw [read4_mul (by decide +kernel) pos,show read4 retained.original = d0 from decoded_old,
      against_sub,sum,show d0+leg law-(d0+d0) = leg law-d0 by ring,← against_sub]
  have sameBit : belowReference (retained.original * rightPower retained.parent law) (peg retained) =
      belowReference (rightPower retained.parent law) retained.original := by cases law <;> decide +kernel
  exact ⟨(preview_program law).1.trans (by rw [sameBit]),by cases law <;> decide +kernel⟩

def grossPower (t : Ticket) (law : Travel) := halfwayPower t * (rightPower t.parent law)^2
def trimFromPulse (t : Ticket) (under : Bool) :=
  if under then (factor 1 t.parent)^2 else 1 / (factor 1 t.parent)^2

theorem gross_reading (law : Travel) : read8 (grossPower retained law) = (d0+d1)/2 + leg law := by
  have pos : 0 < rightPower retained.parent law := by cases law <;> decide +kernel
  have sq (r : ℚ) : read4 (r^2) = 2*read4 r := by
    simp only [read4,Rat.cast_pow,Real.logb_pow]
    norm_num
    ring
  have half := halfway_decodes.1
  unfold read8 at half ⊢
  rw [grossPower,read4_mul (by decide +kernel) (sq_pos_of_pos pos),sq]
  change _ = _ + read4 (rightPower retained.parent law)
  linarith

/-- Apply the right motion just once. Compare the actual pre-trim arrival
with the peg, take one pulse, and use it to select a signed scale-eight trim. -/
theorem feedback_program (law : Travel) :
    let gross := grossPower retained law
    let bit := belowReference gross ((peg retained)^2)
    against (read8 gross) outer = [bit] ∧
      gross * trimFromPulse retained bit = (peg retained)^2 ∧
      |read8 (trimFromPulse retained bit)| = (d1-d0)/2 := by
  have width := gap_short
  have eq := balance law
  dsimp only
  rw [gross_reading]
  cases law <;> simp only [required] at eq
  · rw [side_pulse (by linarith : -(1/2)<(d0+d1)/2+leg .fittedHalf-outer) (by linarith)]
    have sign : ¬(d0+d1)/2 + leg .fittedHalf < outer := by linarith [decoded_correction.2]
    simp only [sign,decide_false]
    refine ⟨by decide +kernel,by decide +kernel,?_⟩
    rw [show trimFromPulse retained (belowReference (grossPower retained .fittedHalf) ((peg retained)^2)) =
      trimPower retained .fittedHalf by decide +kernel,
      halfway_decodes.2.1,abs_of_nonpos (by linarith)]
    ring
  · rw [side_pulse (by linarith : -(1/2)<(d0+d1)/2+leg .physicalRatio-outer) (by linarith)]
    have sign : (d0+d1)/2 + leg .physicalRatio < outer := by linarith [decoded_correction.2]
    simp only [sign,decide_true]
    refine ⟨by decide +kernel,by decide +kernel,?_⟩
    rw [show trimFromPulse retained (belowReference (grossPower retained .physicalRatio) ((peg retained)^2)) =
      trimPower retained .physicalRatio by decide +kernel,
      halfway_decodes.2.2,abs_of_nonneg (by linarith)]

/-- A third possible travel defeats that controller. At the mean right travel
the untrimmed arrival is already on the peg and gives the same bit as an overshoot. -/
theorem third_travel :
    let x := (d0+d1)/2
    let r := (leg .fittedHalf + leg .physicalRatio)/2
    Meets x r outer ∧ against (x+r) outer = [false] ∧
      ¬ Meets x (r + read8 (trimFromPulse retained false)) outer := by
  dsimp only
  have old := balance .fittedHalf
  have new := balance .physicalRatio
  simp only [required] at old new
  have onPeg : (d0+d1)/2 + (leg .fittedHalf + leg .physicalRatio)/2 = outer := by linarith
  have trim : read8 (trimFromPulse retained false) = -(d1-d0)/2 := halfway_decodes.2.1
  refine ⟨congrArg (fun t : ℝ => (t : Wheel)) onPeg,?_,?_⟩
  · rw [onPeg,side_pulse (by linarith) (by linarith)]
    simp
  · intro hit
    have wrong : ((outer-(d1-d0)/2 : ℝ) : Wheel) = (outer : Wheel) := by
      change (((d0+d1)/2 + ((leg .fittedHalf+leg .physicalRatio)/2 + _) : ℝ) : Wheel) = _ at hit
      rwa [trim,← add_assoc,onPeg,neg_div,← sub_eq_add_neg] at hit
    have total : outer = d0+d0 := by linarith [measured_legs.1,right_half_decreases.1]
    have b := displacement_cells.1
    have base : outer ∈ Set.Ico 0 (0+1) := by constructor <;> linarith [b.1,b.2]
    have off : outer-(d1-d0)/2 ∈ Set.Ico 0 (0+1) := by
      constructor <;> linarith [gap_short.1,gap_short.2,b.1,b.2]
    have eq := (AddCircle.coe_eq_coe_iff_of_mem_Ico off base).1 wrong
    linarith [decoded_correction.2]

/- A finite next tick of the *physical* tape. Eve's native coordinate keeps
advancing. The original first-release runner still returns the same issue. -/
def coordinate (p : List Bool) : ℚ := 1 + (Reader.address p : ℚ)/2^p.length

theorem coordinate_is_mark (p : List Bool) : (coordinate p : ℝ) = ReadingPair.mark p := by
  simp [coordinate,ReadingPair.mark,SquareCarry.edge]

theorem parent_is_external (tail : List Bool) :
    ReadingPair.mark ([false,true] ++ tail) ∈ Set.Ico (5/4) (3/2) := by
  have h := SquareCarry.append_mem [false,true] tail
  change ReadingPair.mark ([false,true] ++ tail) ∈
    Set.Ico (SquareCarry.edge 2 1) (SquareCarry.edge 2 2) at h
  rw [show SquareCarry.edge 2 1 = 5/4 by norm_num [SquareCarry.edge],
      show SquareCarry.edge 2 2 = 3/2 by norm_num [SquareCarry.edge]] at h
  exact h

def nextRatio (p : List Bool) (b : Bool) := coordinate (p++[b]) / coordinate p

theorem next_tick (b : Bool) :
    issue [false,true,b] = some (d0,3) ∧
    coordinate [false,true,b] = (if b then 11/8 else 5/4) ∧
    nextRatio [false,true] b = (if b then 11/10 else 1) := by
  refine ⟨stopped _ [b] issued_01,?_⟩
  cases b <;> decide +kernel

theorem ratio_backwards {x y : ℚ} (hx : 0<x) (hy : 0<y) (D : ℕ) (V : ℚ) :
    V*(y/x)^D = y^D ↔ V=x^D := by
  have lands : x^D*(y/x)^D = y^D := by rw [← mul_pow]; field_simp
  exact ⟨fun h => mul_right_cancel₀ (pow_ne_zero _ (div_pos hy hx).ne') (h.trans lands.symm),
    fun h => h ▸ lands⟩

/-- If both parties travel by the actual ratio of successive coordinates,
coincidence at the independently advanced next coordinate determines the start. -/
theorem next_contact (V : ℚ) (b : Bool) :
    V * (nextRatio [false,true] b)^4 = (coordinate [false,true,b])^4 ↔ V = corrected retained := by
  have pos : 0 < coordinate [false,true,b] := by cases b <;> decide +kernel
  change V * (coordinate [false,true,b] / coordinate [false,true])^4 =
    (coordinate [false,true,b])^4 ↔ _
  rw [ratio_backwards (by decide +kernel : 0 < coordinate [false,true]) pos,
    show coordinate [false,true]^4 = corrected retained by decide +kernel]

private theorem four_from_bin (v : ℚ) (n : ℕ) (w : List Bool) (x : ℝ)
    (pos : 0<v) (len : w.length=4) (bound : Reader.address w < 16)
    (units : 16*x = n*L (v : ℝ))
    (lo : (2 : ℚ)^(Reader.address w) ≤ v^n) (hi : v^n < (2 : ℚ)^(Reader.address w+1)) :
    phaseWord 4 x = w := by
  have vp : 0 < (v : ℝ) := by exact_mod_cast pos
  have rl : (2 : ℝ)^(Reader.address w) ≤ (v : ℝ)^n := by exact_mod_cast lo
  have rh : (v : ℝ)^n < (2 : ℝ)^(Reader.address w+1) := by exact_mod_cast hi
  have low := (Real.logb_le_logb (by norm_num : (1:ℝ)<2) (pow_pos (by norm_num) _) (pow_pos vp _)).2 rl
  have high := Real.logb_lt_logb (by norm_num : (1:ℝ)<2) (pow_pos vp _) rh
  simp only [Real.logb_pow,Real.logb_self_eq_one (by norm_num : (1:ℝ)<2),mul_one,
    Nat.cast_add,Nat.cast_one] at low high
  have upper : (Reader.address w : ℝ)+1 ≤ 16 := by exact_mod_cast bound
  apply phaseWord_of_interval _ _ _ len
  · constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (Reader.address w)]
  · norm_num
    constructor <;> linarith

/-- Finite observation at the named successor 011. The halfway strategy
passes the same four pulses on this leg while missing exact contact. -/
theorem successor_observations :
    let r := nextRatio [false,true] true
    phaseWord 4 (read4 (retained.original*r^4)) = [false,true,true,false] ∧
    phaseWord 4 (read4 (corrected retained*r^4)) = [false,true,true,true] ∧
    word squareStep 4 (coordinate [false,true,true]) = [false,true,true,true] ∧
    phaseWord 4 (read8 (halfwayPower retained*r^8)) = [false,true,true,true] ∧
    halfwayPower retained*r^8 ≠ (coordinate [false,true,true])^8 := by
  dsimp only
  refine ⟨?_,?_,by decide +kernel,?_,by decide +kernel⟩
  · apply four_from_bin (retained.original*(nextRatio [false,true] true)^4) 4 _ _
      (by decide +kernel) rfl (by decide) _ (by decide +kernel) (by decide +kernel)
    unfold read4
    push_cast
    ring
  · apply four_from_bin (corrected retained*(nextRatio [false,true] true)^4) 4 _ _
      (by decide +kernel) rfl (by decide) _ (by decide +kernel) (by decide +kernel)
    unfold read4
    push_cast
    ring
  · apply four_from_bin (halfwayPower retained*(nextRatio [false,true] true)^8) 2 _ _
      (by decide +kernel) rfl (by decide) _ (by decide +kernel) (by decide +kernel)
    unfold read8 read4
    push_cast
    ring

end Landfall.Rendezvous
