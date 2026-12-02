import ContactCriterion
import FeedbackRegisters
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Bits

/-! A finite, variably sized motion message from the installation that moved
the marker. Only this message is passed to the terminal translation decoder. -/
namespace Landfall.SymbolicMotion

open AfterRelease Rendezvous RefinedTravel ReportDeadline FeedbackRegisters ContactCriterion
local notation "L" => Real.logb 2

structure Bracket where
  left : ℚ
  right : ℚ
  deriving DecidableEq, Repr

def describe (P : Finset ℚ) : Bracket := ⟨leftVertex P, rightVertex P⟩

/-- Pair the positive numerator and denominator of each knot, then pair the two results. -/
def packRat (r : ℚ) := Nat.pair r.num.natAbs r.den
def unpackRat (n : ℕ) : ℚ := (n.unpair.1 : ℚ) / n.unpair.2
def pack (b : Bracket) := Nat.pair (packRat b.left) (packRat b.right)
def unpack (n : ℕ) : Bracket := ⟨unpackRat n.unpair.1, unpackRat n.unpair.2⟩

private theorem numerator_cast {r : ℚ} (hr : 0 ≤ r) : (r.num.natAbs : ℚ) = (r.num : ℚ) := by
  simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z:ℚ))
    (Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hr))

private theorem unpack_rat {r : ℚ} (hr : 0 ≤ r) : unpackRat (packRat r) = r := by
  simp only [unpackRat,packRat,Nat.unpair_pair]
  rw [numerator_cast hr,r.num_div_den]

theorem received (P : Finset ℚ) : unpack (pack (describe P)) = describe P := by
  obtain ⟨a,_,b⟩ := brackets P
  simp [pack,unpack,describe,unpack_rat (by linarith : 0 ≤ leftVertex P),
    unpack_rat (by linarith : 0 ≤ rightVertex P)]

def share (b : Bracket) : ℚ :=
  if b.left = b.right then 0 else (5/4-b.left)/(b.right-b.left)

private theorem share_ratio (b : Bracket) : share b = (5/4-b.left)/(b.right-b.left) := by
  unfold share
  split <;> simp_all

private theorem share_unit (P : Finset ℚ) : share (describe P) ∈ Set.Icc 0 1 := by
  obtain ⟨_,ax,xb⟩ := brackets P
  rw [share_ratio]
  change (5/4-leftVertex P)/(rightVertex P-leftVertex P) ∈ Set.Icc 0 1
  rcases (ax.trans xb).eq_or_lt with eq | lt
  · simp [eq]
  exact ⟨div_nonneg (sub_nonneg.mpr ax) (sub_nonneg.mpr lt.le),
    (div_le_one (sub_pos.mpr lt)).mpr (by linarith)⟩

/-- Canonical formula, including m=0,n=1 at an inserted vertex. All four
arithmetic operands are obtained from the message or the fixed parent 3/2. -/
def translate (b : Bracket) : Register :=
  let f := share b
  let m := f.num.natAbs
  let n := f.den
  ⟨b.left^(2*(n-m)) * b.right^(2*m) / (3/2)^n, 2*n⟩

def decode (wire : ℕ) := translate (unpack wire)

/-- Send each low-to-high payload bit b as 1,b. A single 0 in tag position
ends the frame. The receiver can stop without observing silence or elapsed time. -/
def frame (n : ℕ) := n.bits.flatMap (fun b => [true,b]) ++ [false]

def readFrame : List Bool → Option (ℕ × List Bool)
  | false :: tail => some (0,tail)
  | true :: b :: more => do
    let (high,tail) ← readFrame more
    return (Nat.bit b high,tail)
  | _ => none

theorem read_frame (n : ℕ) (tail : List Bool) : readFrame (frame n ++ tail) = some (n,tail) := by
  induction n using Nat.binaryRec' with
  | zero => simp [frame,readFrame]
  | bit b n ok ih =>
    have cons : frame (Nat.bit b n) = true :: b :: frame n := by
      simp [frame,Nat.bits_append_bit n b ok]
    simp [cons,readFrame,ih]

private theorem formula (P : Finset ℚ) :
    Valid (translate (describe P)) ∧
    value (translate (describe P)) = B (realKnots P) (5/4) - d0 := by
  let a := leftVertex P
  let b := rightVertex P
  let f := share (describe P)
  have unit : f ∈ Set.Icc 0 1 := share_unit P
  have repr : (f.num.natAbs : ℚ)/(f.den : ℚ) = f := by
    rw [numerator_cast unit.1,f.num_div_den]
  have mn : f.num.natAbs ≤ f.den := by
    exact_mod_cast (div_le_one (by exact_mod_cast f.den_pos : 0 < (f.den:ℚ))).mp
      (repr.trans_le unit.2)
  obtain ⟨ha,_,hb⟩ := brackets P
  have ap : 0 < a := by dsimp [a]; linarith
  have bp : 0 < b := by dsimp [b]; linarith
  have ar : (a:ℝ) ≠ 0 := by exact_mod_cast ap.ne'
  have br : (b:ℝ) ≠ 0 := by exact_mod_cast bp.ne'
  have den : (f.den:ℝ) ≠ 0 := by exact_mod_cast f.den_nz
  have weight : (5/4-(a:ℝ))/((b:ℝ)-a) = (f.num.natAbs:ℝ)/f.den := by
    have rat : (5/4-a)/(b-a) = (f.num.natAbs:ℚ)/f.den :=
      (share_ratio (describe P)).symm.trans repr.symm
    simpa only [Rat.cast_div,Rat.cast_sub,Rat.cast_ofNat,Rat.cast_natCast] using
      congrArg (fun z : ℚ => (z:ℝ)) rat
  constructor
  · change 0 < a^(2*(f.den-f.num.natAbs))*b^(2*f.num.natAbs)/(3/2)^f.den ∧ 0 < 2*f.den
    exact ⟨by positivity,Nat.mul_pos (by decide) f.den_pos⟩
  · rw [actual_chord]
    change L ((a^(2*(f.den-f.num.natAbs))*b^(2*f.num.natAbs)/(3/2)^f.den : ℚ):ℝ) /
      ((2*f.den : ℕ):ℝ) = (1-(5/4-(a:ℝ))/(b-a))*L a + (5/4-(a:ℝ))/(b-a)*L b - L (3/2)/2
    push_cast
    rw [Real.logb_div (mul_ne_zero (pow_ne_zero _ ar) (pow_ne_zero _ br)) (by positivity),
      Real.logb_mul (pow_ne_zero _ ar) (pow_ne_zero _ br)]
    simp only [Real.logb_pow,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub mn]
    rw [weight]
    field_simp [den]

theorem decoded_gap {P : Finset ℚ} (hp : (3/2:ℚ) ∈ P) :
    let correction := decode (pack (describe P))
    Valid correction ∧ value correction = needed (realKnots P) := by
  dsimp only [decode]
  rw [received]
  have parent : (3/2:ℝ) ∈ realKnots P := Finset.mem_image.mpr ⟨3/2,hp,by norm_num⟩
  exact ⟨(formula P).1,(formula P).2.trans (by
    unfold needed gross
    linarith [required_by_partition parent])⟩

/-- Exact register comparison for verification. This operation has no
pulse-prefix implementation implied by the theorem. -/
def sameValue (r s : Register) := decide (r.power^s.scale = s.power^r.scale)

theorem sameValue_iff {r s : Register} (hr : Valid r) (hs : Valid s) :
    sameValue r s = true ↔ value r = value s := by
  rw [sameValue,decide_eq_true_eq,value,value,div_eq_div_iff
    (by exact_mod_cast hr.2.ne') (by exact_mod_cast hs.2.ne')]
  have pr : 0 < (r.power:ℝ) := by exact_mod_cast hr.1
  have ps : 0 < (s.power:ℝ) := by exact_mod_cast hs.1
  have inj := (Real.logb_injOn_pos (by norm_num : (1:ℝ)<2)).eq_iff
    (Set.mem_Ioi.mpr (pow_pos pr s.scale)) (Set.mem_Ioi.mpr (pow_pos ps r.scale))
  rw [Real.logb_pow,Real.logb_pow] at inj
  rw [mul_comm (L (r.power:ℝ)),mul_comm (L (s.power:ℝ)),inj]
  exact_mod_cast Iff.rfl

structure Trip where
  piece : Register
  arrival : Register
  wire : ℕ
  correction : Register
  position : Register

def travel (P : Finset ℚ) : Trip :=
  let arrival := append issued (partitionMotion P)
  let wire := pack (describe P)
  let correction := decode wire
  ⟨issued,arrival,wire,correction,append arrival correction⟩

/-- Only the parsed payload reaches the decoder. The actuator appends its
output to the occupied marker. Any subsequent bits belong to the next message. -/
def fromStream (arrival : Register) (bits : List Bool) : Option (Register × Register × List Bool) := do
  let (payload,tail) ← readFrame bits
  let correction := decode payload
  return (correction,append arrival correction,tail)

theorem delivered (P : Finset ℚ) (tail : List Bool) :
    let f := travel P
    fromStream f.arrival (frame f.wire ++ tail) = some (f.correction,f.position,tail) := by
  simp [travel,fromStream,read_frame]

/-- The same installed P produces the actual motion and the message. The
actuator appends a scalar and has no access to the target. -/
theorem terminal_run (tail : List Bool) {P : Finset ℚ} (hp : (3/2:ℚ) ∈ P) :
    let f := travel P
    issue ([false,true]++tail) = some (value f.piece,3) ∧
    value f.arrival = gross (realKnots P) ∧ f.correction = decode f.wire ∧
    value f.correction = needed (realKnots P) ∧
    sameValue f.correction (difference (makePeg f.piece) f.arrival) = true ∧
    value f.position = outer ∧ Meets d0 (right (realKnots P) + value f.correction) outer := by
  obtain ⟨iv,pv,ivalue,pvalue⟩ := issue_and_peg
  obtain ⟨lv,leg⟩ := partition_reading hp
  obtain ⟨cv,correction⟩ := decoded_gap hp
  have av := valid_append iv lv
  have arrived : value (append issued (partitionMotion P)) = gross (realKnots P) := by
    rw [value_append iv lv,ivalue,leg]; rfl
  dsimp only [travel]
  refine ⟨?_,arrived,rfl,correction,?_,?_,(terminal_iff ..).mpr (congrArg _ correction)⟩
  · rw [stopped _ _ issued_01,ivalue]
  · rw [sameValue_iff cv (valid_difference pv av),value_difference pv av,pvalue,arrived,correction]
    rfl
  · rw [value_append av cv,arrived,correction,needed]
    ring

/-- The message and the known peg can reconstruct the lifted arrival at a desk. -/
theorem recovers_arrival {P : Finset ℚ} (hp : (3/2:ℚ) ∈ P) :
    let f := travel P
    sameValue (difference (makePeg f.piece) (decode f.wire)) f.arrival = true := by
  obtain ⟨iv,pv,_,pvalue⟩ := issue_and_peg
  obtain ⟨cv,correction⟩ := decoded_gap hp
  have arr := (terminal_run [] hp).2.1
  dsimp only [travel] at arr ⊢
  rw [sameValue_iff (valid_difference pv cv) (valid_append iv (partition_reading hp).1),
    value_difference pv cv,pvalue,correction,needed,arr]
  ring

theorem unbounded_wire (limit : ℕ) : ∃ P : Finset ℚ, (3/2:ℚ) ∈ P ∧ limit ≤ pack (describe P) := by
  by_contra! bounded
  let P (n : ℕ) : Finset ℚ := {FeedbackRange.rationalKnot n,3/2}
  have hp (n) : (3/2:ℚ) ∈ P n := by simp [P]
  let report (n : ℕ) : Fin limit := ⟨pack (describe (P n)),bounded _ (hp n)⟩
  apply FeedbackRange.no_finite_report (Fin limit) d0 (fun s => value (decode s.val)) report
  intro n
  have hit := (terminal_run [] (hp n)).2.2.2.2.2.2
  change Meets d0 (right (realKnots (P n)) + value (decode (pack (describe (P n))))) outer at hit
  simpa [report,P,realKnots,FeedbackRange.partition] using hit

theorem vertex_case : share ⟨5/4,5/4⟩ = 0 ∧ translate ⟨5/4,5/4⟩ = ⟨25/24,2⟩ := by
  decide +kernel

end Landfall.SymbolicMotion
