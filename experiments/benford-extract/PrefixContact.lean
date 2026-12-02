import ContactCriterion
import FeedbackRange
import PulseFeedback

/-! The controller may stop at a different prefix length on every execution.
Its only input after departure is the successive ordinary pulses of the fixed gap. -/
namespace Landfall.PrefixContact

open AfterRelease Rendezvous RefinedTravel FeedbackRange ReportDeadline ContactCriterion Pulse

abbrev Policy := List Bool → Option ℝ

/-- None requests the next bit. Some u ends the interaction and applies u.
The time taken to compute a reply supplies no additional observation. -/
def Stops (controller : Policy) (e : ℝ) (h : ℕ) (u : ℝ) : Prop :=
  controller (phaseWord h e) = some u ∧ ∀ i < h, controller (phaseWord i e) = none

theorem same_execution {controller : Policy} {e f u : ℝ} {h : ℕ}
    (stop : Stops controller e h u) (same : phaseWord h e = phaseWord h f) :
    Stops controller f h u := by
  refine ⟨same ▸ stop.1, fun i hi => ?_⟩
  have shortWord : phaseWord i e = phaseWord i f := by
    simpa only [phaseWord,take_word _ hi.le] using congrArg (List.take i) same
  rw [← shortWord]
  exact stop.2 i hi

theorem unique_reply {controller : Policy} {e u v : ℝ} {i j : ℕ}
    (a : Stops controller e i u) (b : Stops controller e j v) : u = v := by
  rcases lt_trichotomy i j with lt | rfl | gt
  · exact (by simpa [a.1] using b.2 i lt : False).elim
  · exact Option.some.inj (a.1.symm.trans b.1)
  · exact (by simpa [b.1] using a.2 j gt : False).elim

/-- Rational knots immediately to the right of 1 give arbitrarily small
strictly positive actual gaps. The earlier rationalKnot sequence goes the other way. -/
theorem small_rational_gap (ε : ℝ) (positive : 0 < ε) :
    ∃ t : ℚ, (t:ℝ) ∈ Set.Ioc 1 (5/4) ∧
      0 < needed (partition t) ∧ needed (partition t) < ε := by
  have one : (1:ℝ) ∈ Set.Icc 1 (5/4) := by constructor <;> norm_num
  obtain ⟨radius,hr,near⟩ := Metric.continuousWithinAt_iff.mp (continuous_q 1 one) ε positive
  obtain ⟨t,ht,upper⟩ := exists_rat_btwn
    (lt_min (show (1:ℝ)<5/4 by norm_num) (show 1<1+radius by linarith))
  obtain ⟨maxT,within⟩ := lt_min_iff.mp upper
  have interval : (t:ℝ) ∈ Set.Icc 1 (5/4) := ⟨ht.le,maxT.le⟩
  have grows := strict_q one interval ht
  have dist : dist (t:ℝ) 1 < radius := by
    rw [Real.dist_eq,abs_of_pos (sub_pos.mpr ht)]
    linarith
  have close := near interval dist
  rw [Real.dist_eq,abs_of_pos (sub_pos.mpr grows)] at close
  have actual : needed (partition t) = q t-q 1 := by
    change outer-(d0+right (partition t)) = _
    rw [gap_at,endpoints.1]
  exact ⟨t,⟨ht,maxT.le⟩,actual ▸ sub_pos.mpr grows,actual ▸ close⟩

private theorem same_zero_word {e : ℝ} {h : ℕ} (he : e ∈ Set.Ico 0 1)
    (small : e < 1/(2:ℝ)^h) : phaseWord h e = phaseWord h 0 := by
  have zero : (0:ℝ) ∈ Set.Ico 0 1 := by constructor <;> norm_num
  have addr : Reader.address (phaseWord h 0) = 0 := by
    rw [phaseWord_normalized zero,(word_floor zero h).2]
    simp
  apply phaseWord_of_interval he h (phaseWord h 0) (word_length ..)
  rw [addr]
  have bound := (lt_div_iff₀ (by positivity : 0 < (2:ℝ)^h)).mp small
  simp only [Nat.cast_zero,zero_add]
  exact ⟨mul_nonneg (by positivity) he.1,by simpa [mul_comm] using bound⟩

/-- Every finite zero prefix also comes from a positive gap on a rational motion. -/
theorem zero_collision (h : ℕ) : ∃ t : ℚ, (t:ℝ) ∈ Set.Ioc 1 (5/4) ∧
    0 < needed (partition t) ∧ phaseWord h (needed (partition t)) = phaseWord h 0 := by
  obtain ⟨t,ht,pos,small⟩ := small_rational_gap (1/(2:ℝ)^h) (by positivity)
  have upper := (gap_bounds (retains_parent (t:ℝ))).2
  exact ⟨t,ht,pos,same_zero_word ⟨pos.le,by unfold needed; linarith [gap_short]⟩ small⟩

/-- No uniform time or length bound. Termination at zero alone forces an
indistinguishable positive-gap execution. Even arbitrary real net rotations fail. -/
theorem no_terminating_pulse_policy (controller : Policy) :
    ¬ ∀ t : ℚ, (t:ℝ) ∈ Set.Icc 1 (5/4) → ∃ h u,
      Stops controller (needed (partition t)) h u ∧ Meets d0 (right (partition t) + u) outer := by
  intro all
  have zero : needed (partition (1:ℝ)) = 0 := by
    change outer-(d0+right (partition 1)) = 0
    rw [gap_at,endpoints.1,sub_self]
  obtain ⟨h,u,stop,hit⟩ := all 1 (by norm_num)
  rw [Rat.cast_one,zero] at stop
  rw [Rat.cast_one,terminal_iff,zero] at hit
  obtain ⟨t,ht,pos,matchWord⟩ := zero_collision h
  obtain ⟨j,v,other,result⟩ := all t ⟨ht.1.le,ht.2⟩
  have identical := same_execution stop matchWord.symm
  have eq := unique_reply identical other
  rw [terminal_iff,← eq] at result
  have upper := (gap_bounds (retains_parent (t:ℝ))).2
  have range : needed (partition t) ∈ Set.Ico 0 (0+1) := ⟨pos.le,by unfold needed; linarith [gap_short]⟩
  have zeroRange : (0:ℝ) ∈ Set.Ico 0 (0+1) := by constructor <;> norm_num
  exact pos.ne' ((AddCircle.coe_eq_coe_iff_of_mem_Ico range zeroRange).mp (result.symm.trans hit))

private theorem eventually_separates {x y : ℝ} (hx : x ∈ Set.Ico 0 1) (hy : y ∈ Set.Ico 0 1) :
    ∃ n : ℕ, ∀ h ≥ n, phaseWord h x = phaseWord h y → x = y := by
  by_cases eq : x = y
  · exact ⟨0,fun _ _ _ => eq⟩
  obtain ⟨n,small⟩ := exists_pow_lt_of_lt_one (abs_pos.mpr (sub_ne_zero.mpr eq))
    (by norm_num : (1/2:ℝ)<1)
  rw [one_div_pow] at small
  refine ⟨n,fun h hn same => ?_⟩
  obtain ⟨_,_,xl,xh⟩ := PulseFeedback.report_bounds hx h
  obtain ⟨_,_,yl,yh⟩ := PulseFeedback.report_bounds hy h
  rw [same] at xl xh
  have close : |x-y| < 1/(2:ℝ)^h := abs_lt.mpr ⟨by linarith,by linarith⟩
  exact (small.not_ge (close.trans_le
    (one_div_pow_le_one_div_pow_of_le (by norm_num : (1:ℝ)≤2) hn)).le).elim

/-- A known finite family has a common separating depth. Equal gap values
may have different indices. The executable bounded-family control searches
on the candidate rational registers before observing the actual execution. -/
theorem finite_family_depth {I : Type*} [Fintype I] (e : I → ℝ) (normal : ∀ i, e i ∈ Set.Ico 0 1) :
    ∃ h, ∀ i j, phaseWord h (e i) = phaseWord h (e j) → e i = e j := by
  classical
  choose n sep using fun i j => eventually_separates (normal i) (normal j)
  let depthOf := fun ij : I × I => n ij.1 ij.2
  refine ⟨Finset.univ.sup depthOf,fun i j => sep i j _ ?_⟩
  exact Finset.le_sup (f := depthOf) (Finset.mem_univ (i,j))

end Landfall.PrefixContact
