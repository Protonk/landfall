import PulseFeedback
import FeedbackRange

/-! Executable rational specialization of the finite-report receiver. The
movement is the installed right chord starting at the already issued 01 mark. -/
namespace Landfall.FeedbackRegisters

open AfterRelease Rendezvous RefinedTravel ReportDeadline FeedbackRange PulseFeedback Pulse
local notation "L" => Real.logb 2

structure Register where
  power : ℚ
  scale : ℕ
  deriving Repr, DecidableEq

def Valid (r : Register) := 0 < r.power ∧ 0 < r.scale
noncomputable def value (r : Register) := L (r.power : ℝ)/r.scale

/-- Product scales align both operands using integer powers. The Python
register uses their least common multiple to store the same length. -/
def append (r s : Register) : Register :=
  ⟨r.power^s.scale * s.power^r.scale, r.scale*s.scale⟩
def difference (r s : Register) : Register :=
  ⟨r.power^s.scale / s.power^r.scale, r.scale*s.scale⟩

theorem valid_append {r s} (hr : Valid r) (hs : Valid s) : Valid (append r s) :=
  ⟨mul_pos (pow_pos hr.1 _) (pow_pos hs.1 _),Nat.mul_pos hr.2 hs.2⟩
theorem valid_difference {r s} (hr : Valid r) (hs : Valid s) : Valid (difference r s) :=
  ⟨div_pos (pow_pos hr.1 _) (pow_pos hs.1 _),Nat.mul_pos hr.2 hs.2⟩

theorem value_append {r s} (hr : Valid r) (hs : Valid s) :
    value (append r s) = value r + value s := by
  have a : (r.power:ℝ) ≠ 0 := by exact_mod_cast hr.1.ne'
  have b : (s.power:ℝ) ≠ 0 := by exact_mod_cast hs.1.ne'
  simp only [append,value,Rat.cast_mul,Rat.cast_pow,Nat.cast_mul,
    Real.logb_mul (pow_ne_zero _ a) (pow_ne_zero _ b),Real.logb_pow]
  field_simp [Nat.cast_ne_zero.mpr hr.2.ne',Nat.cast_ne_zero.mpr hs.2.ne']

theorem value_difference {r s} (hr : Valid r) (hs : Valid s) :
    value (difference r s) = value r - value s := by
  have a : (r.power:ℝ) ≠ 0 := by exact_mod_cast hr.1.ne'
  have b : (s.power:ℝ) ≠ 0 := by exact_mod_cast hs.1.ne'
  simp only [difference,value,Rat.cast_div,Rat.cast_pow,Nat.cast_mul,
    Real.logb_div (pow_ne_zero _ a) (pow_ne_zero _ b),Real.logb_pow]
  field_simp [Nat.cast_ne_zero.mpr hr.2.ne',Nat.cast_ne_zero.mpr hs.2.ne']

def scaledStep (D : ℕ) (v : ℚ) : Bool × ℚ :=
  if (2:ℚ)^D ≤ v^2 then (true,v^2/2^D) else (false,v^2)

def readWord (h : ℕ) (r : Register) := word (scaledStep r.scale) h r.power

private theorem scaled_step {D : ℕ} {v : ℚ} (hd : 0<D) (hv : 0<v) :
    let next := scaledStep D v
    0 < next.2 ∧ doubleStep (value ⟨v,D⟩) = (next.1,value ⟨next.2,D⟩) := by
  have d : (0:ℝ) < D := by exact_mod_cast hd
  have vpos : 0 < (v:ℝ) := by exact_mod_cast hv
  have compare : (2:ℚ)^D ≤ v^2 ↔ 1 ≤ 2*value ⟨v,D⟩ := by
    have h := Real.logb_le_logb (by norm_num : (1:ℝ)<2)
      (pow_pos (by norm_num : 0<(2:ℝ)) D) (pow_pos vpos 2)
    rw [Real.logb_pow,Real.logb_pow,Real.logb_self_eq_one (by norm_num),mul_one] at h
    change _ ↔ 1 ≤ 2*(L (v:ℝ)/D)
    rw [← mul_div_assoc,le_div_iff₀ d,one_mul]
    norm_num at h
    exact_mod_cast h.symm
  by_cases hit : (2:ℚ)^D ≤ v^2
  · simp only [scaledStep,if_pos hit,doubleStep,if_pos (compare.1 hit),Prod.mk.injEq,true_and]
    refine ⟨div_pos (pow_pos hv _) (by positivity),?_⟩
    simp only [value,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat,
      Real.logb_div (pow_ne_zero _ vpos.ne') (pow_ne_zero _ (by norm_num : (2:ℝ)≠0)),
      Real.logb_pow,Real.logb_self_eq_one (by norm_num : (1:ℝ)<2),mul_one,Nat.cast_ofNat]
    field_simp [d.ne']
  · simp only [scaledStep,if_neg hit,doubleStep,if_neg (compare.not.1 hit),Prod.mk.injEq,true_and]
    refine ⟨pow_pos hv _,?_⟩
    simp only [value,Rat.cast_pow,Real.logb_pow,Nat.cast_ofNat]
    ring

theorem readWord_sound (h : ℕ) {r : Register} (hr : Valid r) (norm : value r ∈ Set.Ico 0 1) :
    readWord h r = phaseWord h (value r) := by
  rw [phaseWord_normalized norm]
  obtain ⟨v,D⟩ := r
  change word (scaledStep D) h v = word doubleStep h (value ⟨v,D⟩)
  have hd := hr.2
  have hv := hr.1
  change 0 < D at hd
  change 0 < v at hv
  clear hr norm
  induction h generalizing v with
  | zero => rfl
  | succ h ih =>
    have step := scaled_step hd hv
    simp only [word,step.2]
    exact congrArg (List.cons _) (ih _ step.1)

def issued : Register := ⟨oldEnd/C0,4⟩
def makePeg (r : Register) : Register := ⟨doubledPower r.power,r.scale⟩

theorem issue_and_peg :
    Valid issued ∧ Valid (makePeg issued) ∧ value issued = d0 ∧ value (makePeg issued) = outer :=
  ⟨by unfold Valid; decide +kernel,by unfold Valid; decide +kernel,decoded_old,
    congrArg read4 measured_peg.2.2.2⟩

/-- A traversed fraction of a cell, in integer-power coordinates. -/
def weighted (ratio fraction : ℚ) : Register := ⟨ratio^fraction.num.natAbs,fraction.den⟩

private theorem weighted_reading {r f : ℚ} (hr : 0<r) (hf : 0≤f) :
    Valid (weighted r f) ∧ value (weighted r f) = (f:ℝ)*L (r:ℝ) := by
  have hnum := Rat.num_nonneg.mpr hf
  have cast : (f.num.natAbs:ℝ)/(f.den:ℝ) = (f:ℝ) := by
    rw [Rat.cast_def f]
    rw [show (f.num.natAbs:ℝ) = (f.num:ℝ) by
      simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z:ℝ)) (Int.natAbs_of_nonneg hnum)]
  refine ⟨⟨pow_pos hr _,f.den_pos⟩,?_⟩
  simp only [weighted,value,Rat.cast_pow,Real.logb_pow]
  rw [← cast]
  ring

noncomputable def realKnots (P : Finset ℚ) : Finset ℝ := P.image (fun r : ℚ => (r:ℝ))

private def below (P : Finset ℚ) := insert 1 (P.filter (·≤5/4))
private def above (P : Finset ℚ) := insert 2 (P.filter (5/4≤·))
def leftVertex (P : Finset ℚ) := (below P).max' (Finset.insert_nonempty ..)
def rightVertex (P : Finset ℚ) := (above P).min' (Finset.insert_nonempty ..)

private theorem brackets (P : Finset ℚ) :
    1 ≤ leftVertex P ∧ leftVertex P ≤ 5/4 ∧ 5/4 ≤ rightVertex P := by
  refine ⟨Finset.le_max' _ _ (Finset.mem_insert_self ..),?_,?_⟩
  · apply Finset.max'_le
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | mem
    · norm_num
    · exact (Finset.mem_filter.mp mem).2
  · apply Finset.le_min'
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | mem
    · norm_num
    · exact (Finset.mem_filter.mp mem).2

private theorem actual_chord (P : Finset ℚ) :
    B (realKnots P) (5/4) = chord (leftVertex P) (rightVertex P) (5/4) := by
  let cast := fun r : ℚ => (r:ℝ)
  have left : insert 1 ((realKnots P).filter (·≤5/4)) = (below P).image cast := by
    simp only [realKnots,below,Finset.filter_image,Finset.image_insert,cast,Rat.cast_one]
    rw [show (5/4:ℝ) = ((5/4:ℚ):ℝ) by norm_num]
    simp only [Rat.cast_le]
  have right : insert 2 ((realKnots P).filter (5/4≤·)) = (above P).image cast := by
    simp only [realKnots,above,Finset.filter_image,Finset.image_insert,cast,Rat.cast_ofNat]
    rw [show (5/4:ℝ) = ((5/4:ℚ):ℝ) by norm_num]
    simp only [Rat.cast_le]
  change chord ((insert 1 ((realKnots P).filter (·≤5/4))).max' (Finset.insert_nonempty ..))
    ((insert 2 ((realKnots P).filter (5/4≤·))).min' (Finset.insert_nonempty ..)) _ = _
  have mono : Monotone cast := fun _ _ h => Rat.cast_le.mpr h
  simp only [left,right,Finset.max'_image mono,Finset.min'_image mono]
  rfl

private theorem real_parent {P : Finset ℚ} (hp : (3/2:ℚ) ∈ P) : (3/2:ℝ) ∈ realKnots P :=
  Finset.mem_image.mpr ⟨3/2,hp,by norm_num⟩

/-- On the rightward journey, all complete cell ratios telescope. With a,b
bracketing 5/4, remove the already covered share of [a,b] from L(parent/a).
At an installed vertex a=b and the removed ratio is one. -/
def partitionMotion (P : Finset ℚ) : Register :=
  let a := leftVertex P
  let b := rightVertex P
  difference ⟨(3/2)/a,1⟩ (weighted (b/a) ((5/4-a)/(b-a)))

theorem partition_reading {P : Finset ℚ} (hp : (3/2:ℚ) ∈ P) :
    Valid (partitionMotion P) ∧ value (partitionMotion P) = right (realKnots P) := by
  let a := leftVertex P
  let b := rightVertex P
  obtain ⟨one,ax,xb⟩ := brackets P
  have ha : 0<a := zero_lt_one.trans_le one
  have hb : 0<b := (by norm_num : (0:ℚ)<5/4).trans_le xb
  have ar : (a:ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  have br : (b:ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have full : Valid (⟨(3/2)/a,1⟩ : Register) := ⟨div_pos (by norm_num) ha,Nat.zero_lt_one⟩
  have part := weighted_reading (div_pos hb ha)
    (div_nonneg (sub_nonneg.mpr ax) (sub_nonneg.mpr (ax.trans xb)))
  refine ⟨valid_difference full part.1,?_⟩
  change value (difference _ _) = _
  rw [value_difference full part.1,part.2]
  have actual := required_by_partition (real_parent hp)
  rw [actual_chord,measured_legs.1] at actual
  change L (3/2)-right (realKnots P) = (1-(5/4-(a:ℝ))/(b-a))*L a + (5/4-(a:ℝ))/(b-a)*L b at actual
  simp only [value,Nat.cast_one,Rat.cast_div,Rat.cast_ofNat,Rat.cast_sub,div_one,
    Real.logb_div (by norm_num : (3/2:ℝ)≠0) ar,Real.logb_div br ar]
  change L (3/2)-L (a:ℝ) - ((5/4-a)/(b-a))*(L b-L a) = _
  linarith only [actual]

def motion (t : ℚ) := partitionMotion {t,3/2}

private theorem family_reading (t : ℚ) : Valid (motion t) ∧ value (motion t) = right (partition t) := by
  have h : (3/2:ℚ) ∈ ({t,3/2}:Finset ℚ) := by simp
  simpa [motion,realKnots,partition] using partition_reading h

/-- Retained-object control. Both exact records reach the operation that
constructs the relative segment. Cancellation works at any two valid registers. -/
def steer (arrived target : Register) := append arrived (difference target arrived)

theorem steer_value {arrived target : Register} (ha : Valid arrived) (ht : Valid target) :
    value (steer arrived target) = value target := by
  rw [steer,value_append ha (valid_difference ht ha),value_difference ht ha]
  ring

/-- The observer can form a relative record and publish its pulses. -/
def observe (h : ℕ) (arrived target : Register) := readWord h (difference target arrived)

/-- The controller gets only its word. At any fixed depth these settings are
the dyadic grid, determined before the motion. -/
def fromReport (w : List Bool) : Register := ⟨2^(Reader.address w),2^w.length⟩

theorem setting_reading (w : List Bool) : Valid (fromReport w) ∧
    value (fromReport w) = (setting w : ℝ) := by
  constructor
  · exact ⟨pow_pos (by norm_num) _,pow_pos (by decide) _⟩
  · simp [value,fromReport,setting,Real.logb_pow]

structure Plan where
  piece : Register
  offered : ℕ
  peg : Register
  targetDepth : ℕ
  reportDepth : ℕ

def prepare (k : ℕ) : Plan := ⟨issued,3,makePeg issued,k,depth k⟩

inductive ScoreAt | arrival | corrected

structure Flight where
  plan : Plan
  arrival : Register
  report : List Bool
  correction : Register
  position : Register
  scored : List Bool

def fly (p : Plan) (leg : Register) (when_ : ScoreAt) : Flight :=
  let g := append p.piece leg
  let w := observe p.reportDepth g p.peg
  let u := fromReport w
  let pos := append g u
  let sample := match when_ with | .arrival => g | .corrected => pos
  ⟨p,g,w,u,pos,readWord p.targetDepth sample⟩

structure Guarantee (k : ℕ) (P : Finset ℝ) (tape : List Bool) (f : Flight) : Prop where
  original : issue tape = some (value f.plan.piece,f.plan.offered)
  promised : phaseWord f.plan.offered (value f.plan.piece) = promise
  reread : phaseWord 4 (value f.plan.piece) = frozenFour
  peg : value f.plan.peg = outer
  arrived : value f.arrival = gross P
  observed : f.report = phaseWord (depth k) (outer-value f.arrival)
  set_by_word : f.correction = fromReport f.report
  applied : value f.position = value f.arrival + value f.correction
  forward : 0 ≤ value f.correction
  within_gap : value f.correction ≤ outer-value f.arrival
  within_budget : value f.correction ≤ gap
  no_overshoot : 0 ≤ outer-value f.position
  residual : outer-value f.position < 1/(2:ℝ)^depth k
  deadline : f.scored = targetWord k

private theorem register_guarantee {leg : Register} (valid : Valid leg)
    {P : Finset ℝ} (hp : (3/2:ℝ) ∈ P) (motion_eq : value leg = right P)
    (tail : List Bool) (k : ℕ) :
    Guarantee k P ([false,true]++tail) (fly (prepare k) leg .corrected) := by
  obtain ⟨piece_ok,peg_ok,piece_eq,peg_eq⟩ := issue_and_peg
  let g := append issued leg
  let w := observe (depth k) g (makePeg issued)
  let u := fromReport w
  have gvalid : Valid g := valid_append piece_ok valid
  have gvalue : value g = gross P := by rw [value_append piece_ok valid,piece_eq,motion_eq]; rfl
  obtain ⟨lo,hi⟩ := gap_bounds hp
  have eread : value (difference (makePeg issued) g) = outer-value g := by
    rw [value_difference peg_ok gvalid,peg_eq]
  have observed : w = phaseWord (depth k) (outer-value g) := by
    unfold w observe
    rw [readWord_sound _ (valid_difference peg_ok gvalid) (by
      rw [eread,gvalue]; exact ⟨lo,by linarith [gap_short]⟩),eread]
  have uv : value u = (setting (phaseWord (depth k) (outer-value g)) : ℝ) :=
    (setting_reading w).2.trans (congrArg (fun v => (setting v : ℝ)) observed)
  have law := finite_deadline k (g := value g) (gvalue ▸ lo) (gvalue ▸ hi)
  dsimp only at law
  rw [← uv] at law
  obtain ⟨forward,within,below,err,word_ok⟩ := law
  have pos_ok := valid_append gvalid (setting_reading w).1
  have applied := value_append gvalid (setting_reading w).1
  change value (append g u) = value g+value u at applied
  have norm : value (append g u) ∈ Set.Ico 0 1 := by
    rw [applied]
    constructor <;> linarith [deadline_bounds.1,deadline_bounds.2.1,gvalue,hi]
  refine ⟨?_,?_,?_,peg_eq,gvalue,observed,rfl,applied,forward,within,?_,?_,?_,?_⟩
  · change issue _ = some (value issued,3)
    rw [stopped _ _ issued_01,piece_eq]
  · change phaseWord 3 (value issued) = promise
    rw [piece_eq]; exact three_bits le_rfl decoded_correction.2.le
  · change phaseWord 4 (value issued) = frozenFour
    rw [piece_eq]; exact four_bits.1
  · exact within.trans (gvalue ▸ hi)
  · change 0 ≤ outer - value (append g u)
    rwa [applied]
  · change outer - value (append g u) < _
    rwa [applied]
  · change readWord k (append g u) = _
    rwa [readWord_sound _ pos_ok norm,applied]

/-- All finite target depths and all finite rational refinements retaining the
parent. The leg-reading identity comes from the register transition itself. -/
theorem issued_protocol (tail : List Bool) (k : ℕ) {P : Finset ℚ} (hp : (3/2:ℚ) ∈ P) :
    Guarantee k (realKnots P) ([false,true]++tail) (fly (prepare k) (partitionMotion P) .corrected) :=
  register_guarantee (partition_reading hp).1 (real_parent hp) (partition_reading hp).2 tail k

/-- Holding both objects stationary while preparing the report permits the
later score. Moving the score earlier records a different six-pulse result. -/
theorem score_order :
    let p := prepare 6
    let early := fly p (motion (5/4)) .arrival
    let late := fly p (motion (5/4)) .corrected
    early.report = late.report ∧ early.position = late.position ∧
    early.scored ≠ targetWord 6 ∧ late.scored = targetWord 6 := by
  dsimp only
  have travel := family_reading (5/4)
  have late := register_guarantee travel.1 (retains_parent _) travel.2 [] 6
  refine ⟨rfl,rfl,?_,late.deadline⟩
  let g := append issued (motion (5/4))
  have gval : value g = gross inserted := by
    have a := late.arrived
    change value g = gross (partition ((5/4:ℚ):ℝ)) at a
    norm_num at a
    rw [a,inserted_arrival]
    unfold gross
    have e := required_by_partition (retains_parent (5/4))
    change outer-right (partition (5/4)) = q (5/4) at e
    linarith [endpoints.2]
  change readWord 6 g ≠ targetWord 6
  rw [readWord_sound _ (valid_append issue_and_peg.1 travel.1)
    (by rw [gval,inserted_arrival]; constructor <;>
        linarith [deadline_bounds.1,deadline_bounds.2.1,deadline_bounds.2.2]),gval,target_sound]
  exact before_correction_misses

end Landfall.FeedbackRegisters
