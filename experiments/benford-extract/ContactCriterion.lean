import ReportDeadline

/-! Terminal translations and continuous traversal after the same frozen departure. -/
namespace Landfall.ContactCriterion

open AfterRelease Rendezvous RefinedTravel ReportDeadline

noncomputable def needed (P : Finset ℝ) := outer - gross P

theorem terminal_iff (P : Finset ℝ) (u : ℝ) :
    Meets d0 (right P + u) outer ↔ (u : Wheel) = (needed P : Wheel) := by
  change (((d0 + (right P + u) : ℝ) : Wheel) = _) ↔ _
  rw [show d0 + (right P + u) = u + gross P by unfold gross; ring]
  exact backwards u (gross P) outer

theorem forward_iff {P : Finset ℝ} (hp : (3/2:ℝ) ∈ P) {u : ℝ}
    (hu : u ∈ Set.Icc 0 gap) : Meets d0 (right P + u) outer ↔ u = needed P := by
  have he := gap_bounds hp
  rw [terminal_iff]
  apply AddCircle.coe_eq_coe_iff_of_mem_Ico (a := 0)
  · exact ⟨hu.1,by linarith [hu.2,gap_short]⟩
  · exact ⟨he.1,by unfold needed; linarith [he.2,gap_short]⟩

/-- X indexes the legal executions. Equal observations must require the same
circle correction. The converse is mathematical existence, using a choice of
representatives. No executable controller uses this choice. -/
theorem terminal_factorization {X S : Type*} (installed : X → Finset ℝ) (obs : X → S) :
    (∃ u : S → ℝ, ∀ x, Meets d0 (right (installed x) + u (obs x)) outer) ↔
      Function.FactorsThrough (fun x => (needed (installed x) : Wheel)) obs := by
  constructor
  · rintro ⟨u, hit⟩ x y same
    have a := (terminal_iff ..).mp (hit x)
    have b := (terminal_iff ..).mp (hit y)
    rw [same] at a
    exact a.symm.trans b
  · intro h
    obtain ⟨f, eq⟩ := (Function.factorsThrough_iff _).mp h
    refine ⟨fun s => (AddCircle.equivIco (1:ℝ) 0 (f s) : ℝ), fun x => (terminal_iff ..).mpr ?_⟩
    rw [AddCircle.coe_equivIco]
    exact (congrFun eq x).symm

theorem forward_factorization {X S : Type*} (installed : X → Finset ℝ)
    (hp : ∀ x, (3/2:ℝ) ∈ installed x) (obs : X → S) :
    (∃ u : S → ℝ, ∀ x, u (obs x) ∈ Set.Icc 0 gap ∧
      Meets d0 (right (installed x) + u (obs x)) outer) ↔
    Function.FactorsThrough (fun x => needed (installed x)) obs := by
  constructor
  · rintro ⟨u, ok⟩ x y same
    have val (i : X) := (forward_iff (hp i) (ok i).1).mp (ok i).2
    exact (val x).symm.trans ((congrArg u same).trans (val y))
  · intro h
    obtain ⟨u, eq⟩ := (Function.factorsThrough_iff _).mp h
    refine ⟨u, fun x => ?_⟩
    have val : u (obs x) = needed (installed x) := (congrFun eq x).symm
    have budget : u (obs x) ∈ Set.Icc 0 gap := val ▸ gap_bounds (hp x)
    exact ⟨budget,(forward_iff (hp x) budget).mpr val⟩

/-- For an arbitrary allowed action, the intersection of the sets of winning
actions over each observation fibre must contain an action. -/
theorem common_action_iff {X S A : Type*} (obs : X → S) (wins : X → A → Prop) :
    (∃ policy : S → A, ∀ x, wins x (policy (obs x))) ↔
    ∀ s, ∃ a, ∀ x, obs x = s → wins x a := by
  constructor
  · rintro ⟨policy, ok⟩ s
    exact ⟨policy s, fun x same => same ▸ ok x⟩
  · intro common
    exact ⟨fun s => (common s).choose, fun x => (common (obs x)).choose_spec x rfl⟩

/-- For an actuator with a specified scalar repertoire, determination by the
observation and reachability by that actuator are independently necessary. -/
theorem allowed_translations {X S A : Type*} [Nonempty A] (installed : X → Finset ℝ)
    (obs : X → S) (amount : A → ℝ) :
    (∃ run : S → A, ∀ x, Meets d0 (right (installed x) + amount (run (obs x))) outer) ↔
    Function.FactorsThrough (fun x => (needed (installed x) : Wheel)) obs ∧
      ∀ x, ∃ a, (amount a : Wheel) = (needed (installed x) : Wheel) := by
  constructor
  · rintro ⟨run,hit⟩
    exact ⟨(terminal_factorization installed obs).mp ⟨amount ∘ run,hit⟩,
      fun x => ⟨run (obs x),(terminal_iff ..).mp (hit x)⟩⟩
  · rintro ⟨fibres,reachable⟩
    apply (common_action_iff obs (fun x a => Meets d0 (right (installed x) + amount a) outer)).mpr
    intro s
    by_cases live : ∃ x, obs x = s
    · obtain ⟨x,hx⟩ := live
      obtain ⟨a,ha⟩ := reachable x
      exact ⟨a,fun y hy => (terminal_iff ..).mpr (ha.trans (fibres (hx.trans hy.symm)))⟩
    · exact ⟨Classical.arbitrary A,fun x hx => (live ⟨x,hx⟩).elim⟩

/-- One fixed forward sweep during an explicitly continuous time slot. -/
noncomputable def position (P : Finset ℝ) (s : ℝ) := gross P + s * gap

theorem continuous_sweep (P : Finset ℝ) : Continuous (position P) := by
  unfold position
  fun_prop

theorem crossing_time {P : Finset ℝ} (hp : (3/2:ℝ) ∈ P) :
    needed P / gap ∈ Set.Icc 0 1 ∧ position P (needed P / gap) = outer ∧
    outer ∈ sweep (gross P) (gross P + gap) := by
  have pos : 0 < gap := sub_pos.mpr decoded_correction.2
  obtain ⟨lo,hi⟩ := gap_bounds hp
  have time : needed P / gap ∈ Set.Icc 0 1 := ⟨div_nonneg lo pos.le,(div_le_one pos).mpr hi⟩
  have hit : position P (needed P / gap) = outer := by
    rw [position,div_mul_cancel₀ _ pos.ne',needed]
    ring
  refine ⟨time,hit,needed P / gap,time,?_⟩
  simpa [position] using hit

/-- The circle is crossed only once in this slot, including a contact at time zero. -/
theorem sweep_at_peg {P : Finset ℝ} (hp : (3/2:ℝ) ∈ P) {s : ℝ} (hs : s ∈ Set.Icc 0 1) :
    (position P s : Wheel) = (outer : Wheel) ↔ s = needed P / gap := by
  have pos : 0 < gap := sub_pos.mpr decoded_correction.2
  have within : s * gap ∈ Set.Icc 0 gap :=
    ⟨mul_nonneg hs.1 pos.le,by simpa using mul_le_mul_of_nonneg_right hs.2 pos.le⟩
  have traveled : position P s = d0 + (right P + s * gap) := by unfold position gross; ring
  rw [traveled]
  change Meets d0 (right P + s * gap) outer ↔ _
  rw [forward_iff hp within,eq_div_iff pos.ne']

theorem sweep_endpoints :
    (position coarse 0 : Wheel) = (outer : Wheel) ∧
    (position coarse 1 : Wheel) ≠ (outer : Wheel) ∧
    (position inserted 1 : Wheel) = (outer : Wheel) := by
  have hc : (3/2:ℝ) ∈ coarse := Finset.mem_singleton_self _
  refine ⟨by simp [position,coarse_arrival],?_,by simp [position,inserted_arrival]⟩
  intro hit
  have eq := (sweep_at_peg hc (s := 1) (by constructor <;> norm_num)).mp hit
  simp [needed,coarse_arrival] at eq

theorem no_common_sweep_tick {s : ℝ} (hs : s ∈ Set.Icc 0 1) :
    ¬ ((position coarse s : Wheel) = (outer : Wheel) ∧
       (position inserted s : Wheel) = (outer : Wheel)) := by
  rintro ⟨co,ins⟩
  have first := (sweep_at_peg (P := coarse) (Finset.mem_singleton_self _) hs).mp co
  have last := (sweep_at_peg (P := inserted) (by simp [inserted,partialGrid,coarse]) hs).mp ins
  have pos : 0 < gap := sub_pos.mpr decoded_correction.2
  simp [needed,coarse_arrival] at first
  simp [needed,inserted_arrival,pos.ne'] at last
  linarith

/-- Specification of an additional contact-triggered brake. It follows the
same path up to contact and holds the stationary peg afterwards. -/
noncomputable def braked (P : Finset ℝ) (s : ℝ) := gross P + min (s * gap) (needed P)

theorem brake_behavior (P : Finset ℝ) (s : ℝ) :
    (s ≤ needed P / gap → braked P s = position P s) ∧
    (needed P / gap ≤ s → braked P s = outer) := by
  have pos : 0 < gap := sub_pos.mpr decoded_correction.2
  exact ⟨fun h => by rw [braked,min_eq_left ((le_div_iff₀ pos).mp h)]; rfl,
    fun h => by rw [braked,min_eq_right ((div_le_iff₀ pos).mp h),needed]; ring⟩

theorem braked_endpoint {P : Finset ℝ} (hp : (3/2:ℝ) ∈ P) : braked P 1 = outer :=
  (brake_behavior P 1).2 (crossing_time hp).1.2

end Landfall.ContactCriterion
