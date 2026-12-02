import Arithmetic.RatioRecord
import Arithmetic.Join

/-! Post-release controls on the actual 01 event. All words are MSB first. -/
namespace Landfall.AfterRelease

open Pulse
local notation "L" => Real.logb 2
noncomputable def d0 : ℝ := L (3/2) / 2
noncomputable def d1 : ℝ := L (5/4)
noncomputable def read4 (r : ℚ) : ℝ := L (r : ℝ) / 4
abbrev promise := [false,true,false]
abbrev frozenFour := [false,true,false,false]
abbrev nativeFour := [false,true,false,true]

def factor (a b : ℚ) := ((a+b)/2)^2 / (a*b)
def C0 := max (factor 1 (3/2)) (factor (3/2) 2)
def C1 := max (max (factor 1 (5/4)) (factor (5/4) (3/2)))
  (max (factor (3/2) (7/4)) (factor (7/4) 2))

/-- The scale-four multipliers on live branches of the two-tick gate. -/
def tickFactor (i : ℕ) (b : Bool) : ℚ :=
  if b then (if i=0 then (3/2)^4 else (3/2)^2) else 1

def oldEnd := C0 * tickFactor 0 false * tickFactor 1 true
def deltaFactor := (factor 1 (3/2))^2
def newEnd := oldEnd * deltaFactor * (C1/C0)

theorem retained_registers :
    C0 = 25/24 ∧ oldEnd = 75/32 ∧ oldEnd/C0 = 9/4 ∧
    C1 = 81/80 ∧ C1/C0 = 243/250 ∧ deltaFactor = 625/576 ∧
    newEnd = 10125/4096 ∧ newEnd/C1 = 625/256 ∧ newEnd/C0 = 1215/512 ∧
    oldEnd*deltaFactor/C0 = newEnd/C1 ∧ C1 < C0 := by decide +kernel

/-- At an inserted physical midpoint, this correction turns the old half-cell
    factor into the actual vertex factor, with no absolute bias in the operation. -/
theorem midpoint_transport {a b : ℚ} (ha : 0<a) (hb : 0<b) :
    (b/a)^2 * (factor a b)^2 = (((a+b)/2)/a)^4 := by
  unfold factor
  field_simp

/-- At any refined vertex the retained old bias alone exceeds the new optimum. -/
theorem old_vertex_bias : read4 C1 < read4 C0 := by
  apply div_lt_div_of_pos_right _ (by norm_num : (0:ℝ) < 4)
  apply Real.logb_lt_logb (by norm_num)
  · exact_mod_cast (show 0 < C1 by decide +kernel)
  · exact_mod_cast (show C1 < C0 by decide +kernel)

theorem decoded_old : read4 (oldEnd/C0) = d0 := by
  rw [show oldEnd/C0 = (3/2 : ℚ)^2 by decide +kernel, read4, Rat.cast_pow, Real.logb_pow]
  norm_num [d0]
  ring

theorem decoded_new : read4 (newEnd/C1) = d1 := by
  rw [show newEnd/C1 = (5/4 : ℚ)^4 by decide +kernel, read4, Rat.cast_pow, Real.logb_pow]
  norm_num [d1]

theorem refined_balance : 2*d1 - L (3/2) = L (25/24) ∧ 0 < L (25/24) := by
  constructor
  · rw [show (25/24 : ℝ) = (5/4)^2/(3/2) by norm_num,
      Real.logb_div (x := (5/4:ℝ)^2) (y := 3/2) (by norm_num) (by norm_num), Real.logb_pow]
    norm_num [d1]
  · exact Real.logb_pos (by norm_num) (by norm_num)

theorem decoded_correction : read4 deltaFactor = d1-d0 ∧ d0 < d1 := by
  have h := refined_balance
  rw [show deltaFactor = (25/24 : ℚ)^2 by decide +kernel, read4, Rat.cast_pow, Real.logb_pow]
  norm_num [d0] at *
  constructor <;> linarith [h.1,h.2]

theorem combine_piece : read4 (oldEnd/C0) + read4 deltaFactor = read4 (newEnd/C1) := by
  rw [decoded_old,decoded_new,decoded_correction.1]
  ring

private def gate : Release.Gate Bool := fun i _ => if i < 2 then some 3 else none
private noncomputable def charge : Reader.Charge Bool := fun i _ b =>
  read4 (tickFactor i b) - b.toNat * LastBit.spacing i

/-- A zero on this run preserves the actual tie, for any initial bias. -/
theorem tied_01 (start : ℝ) : Release.endpoints DepartureMass.latest gate charge 0 false start
    [false,true] = some ⟨start,start+d0,3⟩ := by
  have stay : charge 0 false false = 0 := by simp [charge,tickFactor,read4,Bool.toNat]
  have advance : LastBit.spacing 1 + charge 1 false true = d0 := by
    rw [charge, show tickFactor 1 true = oldEnd/C0 by decide +kernel, decoded_old]
    simp [Bool.toNat]
  change some (⟨start + false.toNat * LastBit.spacing 0 + charge 0 false false,
    start + false.toNat * LastBit.spacing 0 + charge 0 false false +
      true.toNat * LastBit.spacing 1 + charge 1 false true, 3⟩ : Release.EndpointRecord) = _
  simp [stay,Bool.toNat,add_assoc,advance]

/-- The ordinary zero-origin runner emits the decoding of the saved raw quotient. -/
theorem issued_01 : Release.run DepartureMass.latest gate charge [false,true] = some (d0,3) := by
  rw [Release.run, show DepartureMass.latest.start = false from rfl, tied_01]
  simp [Release.EndpointRecord.output]

/-- The two rational checks performed by the receiver on a named endpoint ratio. -/
def Evidence (q : ℚ) (w : List Bool) (s : ℚ) : Prop :=
  s ∈ Set.Ico 1 2 ∧ q^(2^w.length) = (2:ℚ)^(Reader.address w)*s

theorem evidence_word {q s : ℚ} {w : List Bool} (hq : q ∈ Set.Ico 1 2) (ev : Evidence q w s) :
    phaseWord w.length (L (q : ℝ)) = w := by
  have hq' : (q : ℝ) ∈ Set.Ico 1 2 := ⟨by exact_mod_cast hq.1, by exact_mod_cast hq.2⟩
  have hs : (s : ℝ) ∈ Set.Ico 1 2 := ⟨by exact_mod_cast ev.1.1, by exact_mod_cast ev.1.2⟩
  have eq : (q : ℝ)^(2^w.length) = (2:ℝ)^(Reader.address w)*(s:ℝ) := by exact_mod_cast ev.2
  have logged := congrArg (Real.logb 2) eq
  rw [Real.logb_mul (pow_ne_zero _ (by norm_num)) (zero_lt_one.trans_le hs.1).ne'] at logged
  simp only [Real.logb_pow, Real.logb_self_eq_one (by norm_num : 1 < (2:ℝ)), mul_one,
    Nat.cast_pow, Nat.cast_ofNat] at logged
  have bounds := log_normalized hs
  apply phaseWord_of_interval (log_normalized hq') _ _ rfl
  constructor <;> linarith [bounds.1, bounds.2]

theorem append_square {q s : ℚ} {w : List Bool} (ev : Evidence q w s) :
    Evidence q (w++[(squareStep s).1]) (squareStep s).2 := by
  have p : q^(2^(w.length+1)) = ((2:ℚ)^(Reader.address w)*s)^2 := by
    rw [pow_succ (2:ℕ), pow_mul, ev.2]
  have sqlo : 1 ≤ s^2 := one_le_pow₀ ev.1.1
  have sqhi : s^2 < 4 := by
    nlinarith [mul_pos (sub_pos.mpr ev.1.2) (show 0 < 2+s by linarith [ev.1.1])]
  by_cases carry : 2 ≤ s^2
  · simp only [Evidence, squareStep, if_pos carry, Reader.address_snoc, Bool.toNat_true,
      List.length_append, List.length_singleton, Set.mem_Ico]
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    rw [p, pow_add (2:ℚ) (2 * Reader.address w) 1, Nat.mul_comm 2 (Reader.address w), pow_mul]
    ring
  · simp only [Evidence, squareStep, if_neg carry, Reader.address_snoc, Bool.toNat_false,
      Nat.add_zero, List.length_append, List.length_singleton, Set.mem_Ico]
    refine ⟨⟨sqlo,lt_of_not_ge carry⟩, ?_⟩
    rw [p, Nat.mul_comm 2 (Reader.address w), pow_mul, mul_pow]

theorem native_continuation :
    let q := (5/4 : ℚ)
    let s := q^8/2^2
    Evidence q promise s ∧ word squareStep 3 q = promise ∧ s = 390625/262144 ∧
    squareStep s = (true, 152587890625/137438953472) ∧
    word squareStep 4 q = promise ++ [true] := by unfold Evidence; decide +kernel

private theorem scaled_bounds (a b n j : ℕ) (ha : 0<a) (hb : 0<b)
    (lo : 2^j*b^n ≤ a^n) (hi : a^n < 2^(j+1)*b^n) :
    (j:ℝ) ≤ n*L (a/b) ∧ n*L (a/b) < (j:ℝ)+1 := by
  constructor
  · exact (powers_le_iff a b n j ha hb).1 lo
  · have h := not_le.mp (fun le => hi.not_ge ((powers_le_iff a b n (j+1) ha hb).2 le))
    simpa using h

theorem displacement_cells :
    d0 ∈ Set.Ico (4/16) (5/16) ∧ d1 ∈ Set.Ico (5/16) (6/16) ∧
    read4 (newEnd/C0) ∈ Set.Ico (4/16) (5/16) := by
  have old := scaled_bounds 3 2 8 4 (by decide) (by decide) (by decide) (by decide)
  have new := scaled_bounds 5 4 16 5 (by decide) (by decide) (by decide) (by decide)
  have mixed := scaled_bounds 1215 512 4 4 (by decide) (by decide) (by decide) (by decide)
  rw [show newEnd/C0 = (1215/512:ℚ) by decide +kernel]
  norm_num [d0,d1,read4,Set.mem_Ico] at *
  exact ⟨⟨by linarith [old.1], by linarith [old.2]⟩, ⟨by linarith [new.1], by linarith [new.2]⟩,
    by linarith [mixed.1], by linarith [mixed.2]⟩

private theorem in_cell (w : List Bool) {x : ℝ} (hx : x ∈ Set.Ico 0 1)
    (bounds : x ∈ Join.cell w) : phaseWord w.length x = w :=
  (Join.phaseWord_iff_cell w x).2 (by rwa [Int.fract_eq_self.mpr hx])

theorem three_bits {x : ℝ} (lo : d0 ≤ x) (hi : x ≤ d1) : phaseWord 3 x = promise := by
  obtain ⟨old,new,_⟩ := displacement_cells
  apply in_cell promise
  · constructor <;> linarith [old.1,new.2]
  · norm_num [promise,Join.cell,Join.lower,Join.upper,Reader.address,Bool.toNat]
    constructor <;> linarith [old.1,new.2]

theorem four_bits : phaseWord 4 d0 = frozenFour ∧ phaseWord 4 d1 = nativeFour ∧
    phaseWord 4 (read4 (newEnd/C0)) = frozenFour := by
  obtain ⟨old,new,mixed⟩ := displacement_cells
  constructor
  · apply in_cell frozenFour (by constructor <;> linarith [old.1,old.2])
    norm_num [Join.cell,Join.lower,Join.upper,Reader.address,Bool.toNat] at *
    exact old
  constructor
  · apply in_cell nativeFour (by constructor <;> linarith [new.1,new.2])
    norm_num [Join.cell,Join.lower,Join.upper,Reader.address,Bool.toNat] at *
    exact new
  · apply in_cell frozenFour (by constructor <;> linarith [mixed.1,mixed.2])
    norm_num [Join.cell,Join.lower,Join.upper,Reader.address,Bool.toNat] at *
    exact mixed

theorem mixed_promise : phaseWord 3 (read4 (newEnd/C0)) = promise := by
  simpa [phaseWord, take_word _ (by decide : 3 ≤ 4)] using congrArg (List.take 3) four_bits.2.2

theorem doubled_words : phaseWord 3 (d0+d0) = [true,false,false] ∧
    phaseWord 3 (d1+d1) = [true,false,true] := by
  obtain ⟨old,new,_⟩ := displacement_cells
  constructor
  · apply in_cell [true,false,false] (by constructor <;> linarith [old.1,old.2])
    norm_num [Join.cell,Join.lower,Join.upper,Reader.address,Bool.toNat]
    constructor <;> linarith [old.1,old.2]
  · apply in_cell [true,false,true] (by constructor <;> linarith [new.1,new.2])
    norm_num [Join.cell,Join.lower,Join.upper,Reader.address,Bool.toNat]
    constructor <;> linarith [new.1,new.2]

theorem registered_words :
    Registered.read 1 4 ⟨3,by decide⟩ d0 = [false] ∧
    Registered.read 1 4 ⟨3,by decide⟩ d1 = [true] := by
  rw [Registered.read_from_word 3, Registered.read_from_word 3, four_bits.1, four_bits.2.1]
  decide

theorem sum_certificate : Join.Certifies promise promise [true,false] := by
  apply (Join.certifies_iff_cell ..).2
  rintro _ ⟨s,hs,rfl⟩
  norm_num [Join.sumInterval,Join.lower,Join.upper,Reader.address,Bool.toNat] at hs
  rw [Int.fract_eq_self.mpr (show s ∈ Set.Ico 0 1 by constructor <;> linarith [hs.1,hs.2])]
  norm_num [Join.cell,Join.lower,Join.upper,Reader.address,Bool.toNat]
  exact hs

theorem extensions_certify_two {u v : List Bool} (hu : promise.IsPrefix u) (hv : promise.IsPrefix v) :
    Join.CanCertify u v 2 :=
  Join.refine_certificate hu hv ⟨[true,false],rfl,sum_certificate⟩

theorem no_three_bit_sum : ¬ Join.CanCertify promise promise 3 := by
  rintro ⟨out,len,h⟩
  have le := decoded_correction.2.le
  have old := h d0 d0 (three_bits le_rfl le) (three_bits le_rfl le)
  have new := h d1 d1 (three_bits le le_rfl) (three_bits le le_rfl)
  rw [len,doubled_words.1] at old
  rw [len,doubled_words.2] at new
  simp [← old] at new

section Interpolation

private def blend (t u v : ℝ) := (1-t)*u + t*v

noncomputable def chord (a b x : ℝ) := blend ((x-a)/(b-a)) (L a) (L b)

private theorem weights {a x b : ℝ} (ax : a ≤ x) (xb : x ≤ b) :
    let t := (x-a)/(b-a)
    t ∈ Set.Icc 0 1 ∧ blend t a b = x := by
  dsimp only
  rcases eq_or_lt_of_le (ax.trans xb) with rfl | lt
  · obtain rfl := le_antisymm ax xb
    simp [blend]
  · have pos := sub_pos.mpr lt
    refine ⟨⟨div_nonneg (sub_nonneg.mpr ax) pos.le, (div_le_one pos).2 (by linarith)⟩, ?_⟩
    unfold blend
    field_simp [pos.ne']
    ring

/-- The log tangent inequality applied at x bounds the chord from above. -/
theorem chord_le_log {a x b : ℝ} (ha : 0<a) (ax : a≤x) (xb : x≤b) : chord a b x ≤ L x := by
  let t := (x-a)/(b-a)
  obtain ⟨ht,loc⟩ := weights ax xb
  change t ∈ Set.Icc 0 1 at ht
  change (1-t)*a + t*b = x at loc
  have hx := ha.trans_le ax
  have hb := hx.trans_le xb
  have left := Real.log_le_sub_one_of_pos (div_pos ha hx)
  have right := Real.log_le_sub_one_of_pos (div_pos hb hx)
  rw [Real.log_div ha.ne' hx.ne'] at left
  rw [Real.log_div hb.ne' hx.ne'] at right
  have zero : (1-t)*(a/x-1) + t*(b/x-1) = 0 := calc
    _ = ((1-t)*a + t*b)/x - 1 := by ring
    _ = 0 := by rw [loc,div_self hx.ne',sub_self]
  have bound := add_le_add (mul_le_mul_of_nonneg_left left (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left right ht.1)
  calc
    chord a b x = ((1-t)*Real.log a + t*Real.log b)/Real.log 2 := by unfold chord blend Real.logb; dsimp [t]; ring
    _ ≤ L x := div_le_div_of_nonneg_right (by linarith only [bound,zero]) (Real.log_pos (by norm_num)).le

private theorem nested_chords {a u x v b : ℝ} (ha : 0<a)
    (au : a≤u) (ux : u≤x) (xv : x≤v) (vb : v≤b) : chord a b x ≤ chord u v x := by
  let t := (x-u)/(v-u)
  obtain ⟨ht,loc⟩ := weights ux xv
  change t ∈ Set.Icc 0 1 at ht
  change blend t u v = x at loc
  have left := chord_le_log ha au (ux.trans (xv.trans vb))
  have right := chord_le_log ha (au.trans (ux.trans xv)) vb
  calc
    chord a b x = chord a b (blend t u v) := congrArg (chord a b) loc.symm
    _ = blend t (chord a b u) (chord a b v) := by unfold chord blend; ring
    _ ≤ chord u v x := add_le_add (mul_le_mul_of_nonneg_left left (sub_nonneg.mpr ht.2))
      (mul_le_mul_of_nonneg_left right ht.1)

/- P lists the internal knots. The endpoints 1 and 2 are always installed. At a
   knot either adjacent affine formula gives L(x). The formula below also works
   when its two bracketing knots coincide. -/
private noncomputable def below (P : Finset ℝ) (x : ℝ) := insert 1 (P.filter (· ≤ x))
private noncomputable def above (P : Finset ℝ) (x : ℝ) := insert 2 (P.filter (x ≤ ·))
private noncomputable def leftKnot (P : Finset ℝ) (x : ℝ) :=
  (below P x).max' (Finset.insert_nonempty ..)
private noncomputable def rightKnot (P : Finset ℝ) (x : ℝ) :=
  (above P x).min' (Finset.insert_nonempty ..)

noncomputable def B (P : Finset ℝ) (x : ℝ) := chord (leftKnot P x) (rightKnot P x) x

private theorem bracket (P : Finset ℝ) {x : ℝ} (hx : x ∈ Set.Icc 1 2) :
    1 ≤ leftKnot P x ∧ leftKnot P x ≤ x ∧ x ≤ rightKnot P x ∧ rightKnot P x ≤ 2 := by
  refine ⟨Finset.le_max' (below P x) 1 (Finset.mem_insert_self ..), ?_, ?_,
    Finset.min'_le (above P x) 2 (Finset.mem_insert_self ..)⟩
  · apply Finset.max'_le
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | h
    · exact hx.1
    · exact (Finset.mem_filter.mp h).2
  · apply Finset.le_min'
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | h
    · exact hx.2
    · exact (Finset.mem_filter.mp h).2

/-- Global comparison for arbitrary finite nested sets of knots in the binade. -/
theorem nested_interpolation {P Q : Finset ℝ} (nested : P ⊆ Q) {x : ℝ} (hx : x ∈ Set.Icc 1 2) :
    B P x ≤ B Q x ∧ B Q x ≤ L x := by
  obtain ⟨one,_,_,_⟩ := bracket P hx
  obtain ⟨one',ux,xv,_⟩ := bracket Q hx
  have bl : below P x ⊆ below Q x := Finset.insert_subset_insert _ (Finset.filter_subset_filter _ nested)
  have ab : above P x ⊆ above Q x := Finset.insert_subset_insert _ (Finset.filter_subset_filter _ nested)
  have au : leftKnot P x ≤ leftKnot Q x := Finset.le_max' (below Q x) (leftKnot P x)
    (bl ((below P x).max'_mem (Finset.insert_nonempty ..)))
  have vb : rightKnot Q x ≤ rightKnot P x := Finset.min'_le (above Q x) (rightKnot P x)
    (ab ((above P x).min'_mem (Finset.insert_nonempty ..)))
  exact ⟨nested_chords (zero_lt_one.trans_le one) au ux xv vb, chord_le_log (zero_lt_one.trans_le one') ux xv⟩

theorem at_vertex {P : Finset ℝ} {x : ℝ} (hx : x ∈ Set.Icc 1 2) (vertex : x ∈ P) : B P x = L x := by
  obtain ⟨_,left,right,_⟩ := bracket P hx
  have xl : x ≤ leftKnot P x := Finset.le_max' (below P x) x (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨vertex, le_rfl⟩))
  have rx : rightKnot P x ≤ x := Finset.min'_le (above P x) x (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨vertex, le_rfl⟩))
  rw [B,le_antisymm left xl,le_antisymm rx right]
  simp [chord,blend]

theorem binade_endpoints (P : Finset ℝ) : B P 1 = 0 ∧ B P 2 = 1 := by
  obtain ⟨one,lower,_,_⟩ := bracket P (x := 1) (by constructor <;> norm_num)
  obtain ⟨_,le,two,upper⟩ := bracket P (x := 2) (by constructor <;> norm_num)
  constructor
  · rw [B, le_antisymm lower one]
    simp [chord,blend]
  · rw [B, le_antisymm upper two]
    rcases eq_or_lt_of_le le with eq | lt
    · rw [eq]
      norm_num [chord,blend]
    · simp [chord,blend, (sub_pos.mpr lt).ne']

theorem relative_reading (P : Finset ℝ) (x bias : ℝ) :
    (bias+B P x) - (bias+B P 1) = B P x := by rw [(binade_endpoints P).1]; ring

private theorem coarse_midpoint : B {3/2} (5/4) = d0 := by
  norm_num [B,leftKnot,rightKnot,below,above,Finset.filter_singleton,Finset.min'_pair,chord,blend,d0]
  ring

theorem midpoint_stability {P : Finset ℝ} (nested : (3/2 : ℝ) ∈ P) :
    d0 ≤ B P (5/4) ∧ B P (5/4) ≤ d1 ∧ phaseWord 3 (B P (5/4)) = promise := by
  obtain ⟨lo,hi⟩ := nested_interpolation (Finset.singleton_subset_iff.mpr nested)
    (x := (5/4 : ℝ)) (by constructor <;> norm_num)
  rw [coarse_midpoint] at lo
  exact ⟨lo,hi,three_bits lo hi⟩

theorem inserted_stays {P Q : Finset ℝ} (inserted : (5/4 : ℝ) ∈ P) (nested : P ⊆ Q) :
    B P (5/4) = d1 ∧ B Q (5/4) = d1 :=
  ⟨at_vertex (by constructor <;> norm_num) inserted, at_vertex (by constructor <;> norm_num) (nested inserted)⟩

theorem right_half_decreases :
    L (3/2)-d0 = d0 ∧ L (3/2)-d1 = L (6/5) ∧ L (6/5) < d0 := by
  have right : L (3/2)-d1 = L (6/5) := by
    rw [d1,← Real.logb_div (by norm_num) (by norm_num)]
    norm_num
  have old : L (3/2)-d0 = d0 := by unfold d0; ring
  exact ⟨old,right, by linarith only [old,right,decoded_correction.2]⟩

end Interpolation
end Landfall.AfterRelease
