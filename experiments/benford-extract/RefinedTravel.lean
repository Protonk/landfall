import Rendezvous

/-! Let the right motion come from any installed refinement of the original
cell. What precision of feedback is needed to meet the same outer peg? -/
namespace Landfall.RefinedTravel

open AfterRelease Rendezvous
local notation "L" => Real.logb 2

noncomputable def right (P : Finset ℝ) := B P (3/2) - B P (5/4)

theorem required_by_partition {P : Finset ℝ} (hP : (3/2:ℝ) ∈ P) :
    outer - right P = B P (5/4) := by
  rw [right, at_vertex (by constructor <;> norm_num) hP, measured_legs.1]
  ring

theorem trim_at_peg (x u : ℝ) {P : Finset ℝ} (hP : (3/2:ℝ) ∈ P) :
    Meets x (right P+u) outer ↔ (x : Wheel) + (u : Wheel) = (B P (5/4) : Wheel) := by
  change (((x+(right P+u) : ℝ) : Wheel) = _) ↔ _
  rw [show x+(right P+u) = (x+u)+right P by ring]
  change Meets (x+u) (right P) outer ↔ _
  rw [backwards,required_by_partition hP,AddCircle.coe_add]

/- Three actual nested installations. The split at 9/8 puts 5/4 one third
of the way across the remaining cell [9/8,3/2]. -/
noncomputable def coarse : Finset ℝ := {3/2}
noncomputable def partialGrid : Finset ℝ := insert (9/8) coarse
noncomputable def inserted : Finset ℝ := insert (5/4) partialGrid

private theorem evaluate_B (P : Finset ℝ) (x : ℝ) :
    B P x = chord ((insert 1 (P.filter (·≤x))).max' (Finset.insert_nonempty ..))
      ((insert 2 (P.filter (x≤·))).min' (Finset.insert_nonempty ..)) x := rfl

private theorem coarse_value : B coarse (5/4) = d0 := coarse_midpoint

private theorem partial_value : B partialGrid (5/4) = L (243/128)/3 := by
  have l : partialGrid.filter (· ≤ (5/4:ℝ)) = {9/8} := by
    ext y
    simp only [Finset.mem_filter,partialGrid,coarse,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨eq | rfl,hy⟩
      · exact eq
      · norm_num at hy
    · rintro rfl
      exact ⟨Or.inl rfl,by norm_num⟩
  have r : partialGrid.filter ((5/4:ℝ) ≤ ·) = {3/2} := by
    ext y
    simp only [Finset.mem_filter,partialGrid,coarse,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | eq,hy⟩
      · norm_num at hy
      · exact eq
    · rintro rfl
      exact ⟨Or.inr rfl,by norm_num⟩
  rw [evaluate_B,l,r]
  norm_num [Finset.min'_pair,Finset.max'_pair]
  change (1-((5/4:ℝ)-9/8)/(3/2-9/8))*L (9/8) + ((5/4:ℝ)-9/8)/(3/2-9/8)*L (3/2) = _
  rw [show (243/128 : ℝ) = (9/8)^2*(3/2) by norm_num,
    Real.logb_mul (x := (9/8:ℝ)^2) (y := 3/2) (by norm_num) (by norm_num),Real.logb_pow]
  norm_num
  ring

private theorem inserted_value : B inserted (5/4) = d1 :=
  at_vertex (by constructor <;> norm_num) (Finset.mem_insert_self ..)

theorem three_values :
    B coarse (5/4) < B partialGrid (5/4) ∧ B partialGrid (5/4) < B inserted (5/4) := by
  rw [coarse_value,partial_value,inserted_value,d0,d1]
  have small := Real.logb_lt_logb (by norm_num : (1:ℝ)<2)
    (by norm_num : (0:ℝ)<(3/2)^3) (by norm_num : (3/2:ℝ)^3 < (243/128)^2)
  have large := Real.logb_lt_logb (by norm_num : (1:ℝ)<2)
    (by norm_num : (0:ℝ)<(243/128)^2) (by norm_num : (243/128:ℝ)^2 < (5/4)^6)
  simp only [Real.logb_pow] at small large
  norm_num at small large
  constructor <;> linarith

private theorem coarse_leg : right coarse = leg .fittedHalf := by
  have h := required_by_partition (P := coarse) (Finset.mem_singleton_self _)
  linarith [coarse_value,show outer-leg .fittedHalf = d0 from balance .fittedHalf]

private theorem inserted_leg : right inserted = leg .physicalRatio := by
  have h := required_by_partition (P := inserted) (by simp [inserted,partialGrid,coarse])
  linarith [inserted_value,show outer-leg .physicalRatio = d1 from balance .physicalRatio]

/-- Append the retained reverse of the actual arrival to the peg, then take
its forward phase. This uses the two records without a partition label. -/
noncomputable def forwardAdjustment (arrival target : ℝ) :=
  Int.fract (target + Reversal.reversePhase arrival)

theorem forwardAdjustment_phase (arrival target : ℝ) :
    forwardAdjustment arrival target = Int.fract (target-arrival) := by
  unfold forwardAdjustment Reversal.reversePhase
  rw [show target + Int.fract (-arrival) = (target-arrival)-(⌊-arrival⌋ : ℤ) by
    unfold Int.fract; ring, Int.fract_sub_intCast]

/-- Keep the issued piece as the actual departure. Every right motion in this
family falls short or lands on the peg. A separate forward segment then suffices. -/
theorem frozen_refinement {P : Finset ℝ} (hP : (3/2:ℝ) ∈ P) :
    let u := forwardAdjustment (d0 + right P) outer
    u = B P (5/4)-d0 ∧ 0 ≤ u ∧ u ≤ d1-d0 ∧ Meets d0 (right P+u) outer := by
  dsimp only
  obtain ⟨lo,hi,_⟩ := midpoint_stability hP
  have eq := required_by_partition hP
  have range : outer-(d0+right P) ∈ Set.Ico 0 1 := by
    constructor <;> linarith [displacement_cells.1.1,displacement_cells.2.1.2]
  rw [forwardAdjustment_phase,Int.fract_eq_self.mpr range]
  refine ⟨by linarith,range.1,by linarith,?_⟩
  apply congrArg (fun z : ℝ => (z : Wheel))
  ring

theorem frozen_refinements_budget (budget : ℝ) :
    (∀ P : Finset ℝ, (3/2:ℝ) ∈ P → ∃ u : ℝ,
      0 ≤ u ∧ u ≤ budget ∧ Meets d0 (right P+u) outer) ↔ d1-d0 ≤ budget := by
  constructor
  · intro play
    obtain ⟨u,forward,cost,hit⟩ := play inserted (by simp [inserted,partialGrid,coarse])
    rw [inserted_leg] at hit
    exact (steering_budget budget).1 ⟨u,by rwa [abs_of_nonneg forward],hit⟩
  · intro enough P hp
    obtain ⟨_,forward,cost,hit⟩ := frozen_refinement hp
    exact ⟨_,forward,cost.trans enough,hit⟩

/-- Read the actual pre-adjustment arrival and subtract it from the peg.
The cost bound holds even for arbitrary real knots. -/
theorem full_feedback {P : Finset ℝ} (hP : (3/2:ℝ) ∈ P) :
    let x := (d0+d1)/2
    let u := outer - (x + right P)
    |u| ≤ (d1-d0)/2 ∧ Meets x (right P+u) outer := by
  obtain ⟨lo,hi,_⟩ := midpoint_stability hP
  have eq := required_by_partition hP
  refine ⟨abs_le.mpr ⟨by linarith,by linarith⟩,?_⟩
  apply congrArg (fun z : ℝ => (z : Wheel))
  ring

/-- The signed short arc uses only the two actual circle points.
The half-open convention also gives a definition at antipodes. -/
noncomputable def shortArc (arrival target : Wheel) : ℝ :=
  (AddCircle.equivIco (1:ℝ) (-(1/2)) (target-arrival) : ℝ)

theorem shortArc_of_close {g t : ℝ} (lo : -(1/2) ≤ t-g) (hi : t-g < 1/2) :
    shortArc (g : Wheel) (t : Wheel) = t-g := by
  have range := (AddCircle.equivIco (1:ℝ) (-(1/2)) ((t : Wheel)-(g : Wheel))).property
  apply (AddCircle.coe_eq_coe_iff_of_mem_Ico range ⟨lo,by linarith⟩).1
  rw [AddCircle.coe_sub]
  exact AddCircle.coe_equivIco ..

/-- The actuator may form a short oriented arc from two held points. Its input
contains no lifted arrival, partition, winding count or motion label. -/
theorem circle_feedback {P : Finset ℝ} (hP : (3/2:ℝ) ∈ P) :
    let x := (d0+d1)/2
    let g := x+right P
    let u := shortArc (g : Wheel) (outer : Wheel)
    |u| ≤ (d1-d0)/2 ∧ Meets x (right P+u) outer := by
  dsimp only
  have hit := full_feedback hP
  dsimp only at hit
  obtain ⟨lo,hi⟩ := abs_le.mp hit.1
  have width : (d1-d0)/2 < 1/2 := by
    linarith [displacement_cells.1.1,displacement_cells.2.1.2]
  rw [shortArc_of_close (by linarith) (by linarith)]
  exact hit

/-- When peg and actual arrival are available as positive rational powers
at a common scale, the full signed adjustment has a rational implementation. -/
theorem register_adjustment (D : ℕ) {arrived target : ℚ} (ha : 0<arrived) (ht : 0<target) :
    arrived*(target/arrived) = target ∧
    L ((target/arrived : ℚ) : ℝ)/D = L (target : ℝ)/D - L (arrived : ℝ)/D := by
  constructor
  · field_simp
  · rw [Rat.cast_div,Real.logb_div (by exact_mod_cast ht.ne') (by exact_mod_cast ha.ne'),sub_div]

theorem all_refinements_budget (budget : ℝ) :
    (∃ x : ℝ, ∀ P : Finset ℝ, (3/2:ℝ) ∈ P →
      ∃ u : ℝ, |u| ≤ budget ∧ Meets x (right P+u) outer) ↔ (d1-d0)/2 ≤ budget := by
  constructor
  · rintro ⟨x,play⟩
    apply (late_choice_budget budget).1
    refine ⟨x,?_⟩
    intro law
    cases law
    · rw [← coarse_leg]
      exact play coarse (Finset.mem_singleton_self _)
    · rw [← inserted_leg]
      exact play inserted (by simp [inserted,partialGrid,coarse])
  · intro enough
    exact ⟨(d0+d1)/2,fun _ hp => ⟨_,(full_feedback hp).1.trans enough,(full_feedback hp).2⟩⟩

/-- Even an omniscient sender may send only one bit to pick the trim. The
receiver fixes the departure and its two responses before the partition is chosen. -/
theorem one_bit_insufficient :
    ¬ ∃ (x : ℝ) (trim : Bool → ℝ) (signal : Finset ℝ → Bool),
      ∀ P : Finset ℝ, (3/2:ℝ) ∈ P → Meets x (right P + trim (signal P)) outer := by
  rintro ⟨x,trim,signal,hit⟩
  have separates {P Q : Finset ℝ} (hp : (3/2:ℝ) ∈ P) (hq : (3/2:ℝ) ∈ Q)
      (different : B P (5/4) ≠ B Q (5/4)) : signal P ≠ signal Q := by
    intro same
    have p := (trim_at_peg x _ hp).1 (hit P hp)
    have q := (trim_at_peg x _ hq).1 (hit Q hq)
    rw [same] at p
    have range {R : Finset ℝ} (h : (3/2:ℝ) ∈ R) : B R (5/4) ∈ Set.Ico 0 (0+1) := by
      obtain ⟨lo,hi,_⟩ := midpoint_stability h
      constructor <;> linarith [displacement_cells.1.1,displacement_cells.2.1.2]
    exact different ((AddCircle.coe_eq_coe_iff_of_mem_Ico (range hp) (range hq)).1 (p.symm.trans q))
  have hc : (3/2:ℝ) ∈ coarse := Finset.mem_singleton_self _
  have hp : (3/2:ℝ) ∈ partialGrid := Finset.mem_insert_of_mem hc
  have hi : (3/2:ℝ) ∈ inserted := Finset.mem_insert_of_mem hp
  have a := separates hc hp three_values.1.ne
  have b := separates hp hi three_values.2.ne
  have c := separates hc hi (three_values.1.trans three_values.2).ne
  cases ha : signal coarse <;> cases hb : signal partialGrid <;> cases hc' : signal inserted <;> simp_all

structure ContactRecord where
  issued : ℝ × ℕ
  arrival : ℝ
  adjustment : ℝ

/-- A receiver for the ordinary release pair with a supplied motion and peg. -/
noncomputable def afterMotion (travel target : ℝ) (issued : ℝ × ℕ) : ContactRecord :=
  let arrival := issued.1+travel
  ⟨issued,arrival,forwardAdjustment arrival target⟩

/-- Compose the receiver with the actual first-release runner, including any
unread suffix. The original, the gross arrival and the separate addition can
all be inspected after the contact. -/
theorem continue_issued (tail : List Bool) {P : Finset ℝ} (hP : (3/2:ℝ) ∈ P) :
    ∃ rec, (issue ([false,true]++tail)).map (afterMotion (right P) outer) = some rec ∧
      rec.issued = (d0,3) ∧ Pulse.phaseWord rec.issued.2 rec.issued.1 = promise ∧
      Pulse.phaseWord 4 rec.issued.1 = frozenFour ∧ rec.arrival = rec.issued.1 + right P ∧
      rec.adjustment = B P (5/4)-d0 ∧ 0 ≤ rec.adjustment ∧ rec.adjustment ≤ d1-d0 ∧
      rec.arrival + rec.adjustment = outer := by
  rw [stopped _ _ issued_01]
  obtain ⟨eq,lo,hi,_⟩ := frozen_refinement hP
  refine ⟨afterMotion (right P) outer (d0,3),rfl,rfl,three_bits le_rfl decoded_correction.2.le,
    four_bits.1,rfl,eq,lo,hi,?_⟩
  change d0 + right P + forwardAdjustment (d0+right P) outer = outer
  linarith [required_by_partition hP]

end Landfall.RefinedTravel
