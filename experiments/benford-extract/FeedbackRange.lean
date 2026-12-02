import RefinedTravel
import Mathlib.Topology.Order.IntermediateValue

/-! The corrections required by a moving knot, with the original right endpoint fixed. -/
namespace Landfall.FeedbackRange

open AfterRelease Rendezvous RefinedTravel
local notation "L" => Real.logb 2

noncomputable def partition (t : ℝ) : Finset ℝ := {t, 3/2}
noncomputable def q (t : ℝ) := B (partition t) (5/4)

theorem retains_parent (t : ℝ) : (3/2:ℝ) ∈ partition t := by simp [partition]

/-- At t = 5/4 the two bracketing knots of B coincide. The affine expression
has the same value there as the evaluator's vertex convention. -/
theorem q_formula {t : ℝ} (ht : t ∈ Set.Icc 1 (5/4)) :
    q t = (1/4)/(3/2-t)*L t + (5/4-t)/(3/2-t)*L (3/2) := by
  rcases ht.2.eq_or_lt with eq | lt
  · subst t
    rw [q,at_vertex (P := partition (5/4)) (x := 5/4)
      (by constructor <;> norm_num) (Finset.mem_insert_self ..)]
    norm_num
  have l : (partition t).filter (· ≤ (5/4:ℝ)) = {t} := by
    ext y
    simp only [Finset.mem_filter,partition,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨eq | rfl,hy⟩
      · exact eq
      · norm_num at hy
    · rintro rfl
      exact ⟨Or.inl rfl,lt.le⟩
  have r : (partition t).filter ((5/4:ℝ) ≤ ·) = {3/2} := by
    ext y
    simp only [Finset.mem_filter,partition,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | eq,hy⟩
      · exact (lt.not_ge hy).elim
      · exact eq
    · rintro rfl
      exact ⟨Or.inr rfl,by norm_num⟩
  change chord ((insert 1 ((partition t).filter (·≤5/4))).max' (Finset.insert_nonempty ..))
    ((insert 2 ((partition t).filter (5/4≤·))).min' (Finset.insert_nonempty ..)) _ = _
  rw [l,r,Finset.max'_pair,Finset.min'_pair,max_eq_right ht.1,min_eq_right (by norm_num)]
  change (1-(5/4-t)/(3/2-t))*L t + _ = _
  have den : (3:ℝ)/2-t ≠ 0 := by linarith
  have weight : 1-(5/4-t)/(3/2-t) = (1/4)/(3/2-t) := by
    apply (eq_div_iff den).2
    rw [sub_mul,div_mul_cancel₀ _ den]
    ring
  rw [weight]

theorem endpoints : q 1 = d0 ∧ q (5/4) = d1 := by
  constructor
  · rw [q_formula (by constructor <;> norm_num),d0]
    norm_num
    ring
  · exact at_vertex (by constructor <;> norm_num) (Finset.mem_insert_self ..)

theorem continuous_q : ContinuousOn q (Set.Icc 1 (5/4)) := by
  apply ContinuousOn.congr _ (fun _ ht => q_formula ht)
  intro t ht
  apply ContinuousAt.continuousWithinAt
  have den : (3:ℝ)/2 - t ≠ 0 := by linarith [ht.2]
  have logt : ContinuousAt (Real.logb 2) t := Real.continuousAt_logb (by linarith [ht.1])
  fun_prop (disch := assumption)

private theorem secant_form {t : ℝ} (ht : t ∈ Set.Icc 1 (5/4)) :
    q t = L (3/2) - ((1/4)/Real.log 2) * ((Real.log t-Real.log (3/2))/(t-3/2)) := by
  rw [q_formula ht]
  unfold Real.logb
  have hn : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have h' : 3/2-t ≠ 0 := by linarith [ht.2]
  rw [show t-3/2 = -(3/2-t) by ring, div_neg, show 5/4-t = (3/2-t)-1/4 by ring]
  generalize 3/2-t = den at h' ⊢
  field_simp [h',hn]
  ring

/-- Strict concavity in secant form. The tangent at v strictly separates the
slopes to its two neighbors. Both comparisons use log z < z-1. -/
private theorem strict_secant {t v b : ℝ} (ht : 0<t) (tv : t<v) (vb : v<b) :
    (Real.log v-Real.log b)/(v-b) < (Real.log t-Real.log b)/(t-b) := by
  have hv := ht.trans tv
  have hb := hv.trans vb
  have left := Real.log_lt_sub_one_of_pos (div_pos ht hv) (div_ne_one_of_ne tv.ne)
  have right := Real.log_lt_sub_one_of_pos (div_pos hb hv) (div_ne_one_of_ne vb.ne')
  rw [Real.log_div ht.ne' hv.ne'] at left
  rw [Real.log_div hb.ne' hv.ne'] at right
  have hl : (Real.log t-Real.log v)*v < t-v := by
    calc
      _ < (t/v-1)*v := mul_lt_mul_of_pos_right left hv
      _ = _ := by field_simp
  have hr : (Real.log b-Real.log v)*v < b-v := by
    calc
      _ < (b/v-1)*v := mul_lt_mul_of_pos_right right hv
      _ = _ := by field_simp
  have adj : (Real.log b-Real.log v)/(b-v) < (Real.log v-Real.log t)/(v-t) := by
    trans 1/v
    · apply (div_lt_div_iff₀ (sub_pos.mpr vb) hv).2
      linarith
    · apply (div_lt_div_iff₀ hv (sub_pos.mpr tv)).2
      linarith
  have cross := (div_lt_div_iff₀ (sub_pos.mpr vb) (sub_pos.mpr tv)).1 adj
  rw [← neg_div_neg_eq (Real.log v-Real.log b) (v-b),
    ← neg_div_neg_eq (Real.log t-Real.log b) (t-b)]
  simp only [neg_sub]
  apply (div_lt_div_iff₀ (sub_pos.mpr vb) (sub_pos.mpr (tv.trans vb))).2
  linarith

theorem strict_q : StrictMonoOn q (Set.Icc 1 (5/4)) := by
  intro t ht v hv htv
  have sec := strict_secant (b := (3/2:ℝ)) (by linarith [ht.1]) htv (by linarith [hv.2])
  rw [secant_form ht,secant_form hv]
  exact sub_lt_sub_left (mul_lt_mul_of_pos_left sec (div_pos (by norm_num) (Real.log_pos (by norm_num)))) _

/-- This is the gap after Eve's actual interpolation motion. -/
theorem gap_at {t : ℝ} : outer-(d0+right (partition t)) = q t-d0 := by
  unfold q
  linarith [required_by_partition (retains_parent t)]

theorem attained_gaps :
    (fun t => outer-(d0+right (partition t))) '' Set.Icc 1 (5/4) = Set.Icc 0 (d1-d0) := by
  have cont := continuous_q.sub (continuousOn_const (c := d0))
  have mono : MonotoneOn (fun t => q t-d0) (Set.Icc 1 (5/4)) :=
    fun _ hx _ hy h => sub_le_sub_right (strict_q.monotoneOn hx hy h) _
  simpa only [gap_at,Pi.sub_apply,Function.const_apply,endpoints.1,endpoints.2,sub_self] using
    cont.image_Icc_of_monotoneOn (by norm_num) mono

theorem all_gaps (e : ℝ) :
    (∃ P : Finset ℝ, (3/2:ℝ) ∈ P ∧ outer-(d0+right P) = e) ↔ e ∈ Set.Icc 0 (d1-d0) := by
  constructor
  · rintro ⟨P,hp,rfl⟩
    obtain ⟨lo,hi,_⟩ := midpoint_stability hp
    constructor <;> linarith [required_by_partition hp]
  · intro he
    rw [← attained_gaps] at he
    obtain ⟨t,_,eq⟩ := he
    exact ⟨partition t,retains_parent t,eq⟩

/-- An infinite, computable sequence of rational knots within the family. -/
def rationalKnot (n : ℕ) : ℚ := 5/4 - 1/(4*((n:ℚ)+1))

theorem rational_knots (n : ℕ) : (rationalKnot n : ℝ) ∈ Set.Icc 1 (5/4) := by
  unfold rationalKnot
  push_cast
  have h : 0 < 4*((n:ℝ)+1) := by positivity
  constructor
  · have := (div_le_iff₀ h).2 (show (1:ℝ) ≤ 1/4*(4*(n+1)) by nlinarith [Nat.cast_nonneg (α := ℝ) n])
    linarith
  · exact sub_le_self _ (by positivity)

theorem rational_required_strict : StrictMono (fun n => q (rationalKnot n)) := by
  intro n m h
  apply strict_q (rational_knots n) (rational_knots m)
  unfold rationalKnot
  push_cast
  apply sub_lt_sub_left
  apply one_div_lt_one_div_of_lt (by positivity)
  have : (n:ℝ) < m := by exact_mod_cast h
  linarith

/-- Even a sender who knows the rational knot exactly cannot select a net
scalar correction from any fixed finite report alphabet for every motion. -/
theorem no_finite_report (S : Type*) [Finite S] (departure : ℝ)
    (correction : S → ℝ) (report : ℕ → S) :
    ¬ ∀ n, Meets departure (right (partition (rationalKnot n))+correction (report n)) outer := by
  intro allHit
  apply not_injective_infinite_finite report
  intro i j same
  have a := (trim_at_peg _ _ (retains_parent _)).1 (allHit i)
  have b := (trim_at_peg _ _ (retains_parent _)).1 (allHit j)
  rw [same] at a
  have range (n : ℕ) : q (rationalKnot n) ∈ Set.Ico 0 (0+1) := by
    obtain ⟨lo,hi,_⟩ := midpoint_stability (retains_parent (rationalKnot n))
    change d0 ≤ q _ at lo
    change q _ ≤ d1 at hi
    constructor <;> linarith [displacement_cells.1.1,displacement_cells.2.1.2]
  exact rational_required_strict.injective
    ((AddCircle.coe_eq_coe_iff_of_mem_Ico (range i) (range j)).1 (a.symm.trans b))

theorem no_finite_exact_family (S : Type*) [Finite S] (x : ℝ)
    (action : S → ℝ) (report : Finset ℝ → S) :
    ¬ ∀ P : Finset ℝ, (3/2:ℝ) ∈ P → Meets x (right P+action (report P)) outer := by
  intro hit
  exact no_finite_report S x action (fun n => report (partition (rationalKnot n)))
    (fun n => hit _ (retains_parent (rationalKnot n)))

/-- Pad a deterministic binary decision tree to its depth H. Once the full
transcript fixes the net scalar action, adapting intermediate tests cannot help. -/
theorem bounded_binary (H : ℕ) (x : ℝ) (action : (Fin H → Bool) → ℝ)
    (transcript : ℕ → Fin H → Bool) :
    Fintype.card (Fin H → Bool) = 2^H ∧
    ¬ ∀ n, Meets x (right (partition (rationalKnot n))+action (transcript n)) outer :=
  ⟨by simp, no_finite_report _ x action transcript⟩

end Landfall.FeedbackRange
