import IssuedRotation

/-! Audit scratch for the first sitting (frozen-departure continuation).

Not part of Landfall. It imports the repository's scratch modules unchanged and
states, for *every* admissible refinement `P` (any finite set of real knots
containing `3/2`), what one policy fixed before Eve's choice can and cannot do
after the frozen `01` departure `d0`, Eve's right motion `right P` and the
stationary peg `outer = 2*d0`.

Notation carried from the repository:
* `Meets x r t` : `x + r = t` on the circle `ℝ/ℤ` (exact point contact);
* `gross P = d0 + right P` : the actual arrival;
* `needed P = outer - gross P ∈ [0, gap]` : the remaining forward distance;
* `gap = d1 - d0 = (1/2) log₂ (25/24)` : the largest remaining distance.
-/
namespace Landfall.AuditScratch.FrozenDeparture

open AfterRelease Rendezvous RefinedTravel ReportDeadline ContactCriterion FeedbackRegisters
local notation "L" => Real.logb 2

/-! ### Constants -/

theorem gap_pos : 0 < gap := sub_pos.mpr decoded_correction.2

theorem coarse_mem : (3/2:ℝ) ∈ coarse := Finset.mem_singleton_self _

theorem inserted_mem : (3/2:ℝ) ∈ inserted := by simp [inserted, partialGrid, coarse]

theorem needed_coarse : needed coarse = 0 := by simp [needed, coarse_arrival]

theorem needed_inserted : needed inserted = gap := by rw [needed, inserted_arrival]; ring

theorem needed_range {P : Finset ℝ} (hp : (3/2:ℝ) ∈ P) : 0 ≤ needed P ∧ needed P ≤ gap :=
  gap_bounds hp

/-- The largest remaining distance is strictly shorter than one copy of the issued piece. -/
theorem gap_lt_issue : gap < d0 := by
  have h : L (5/4) < L (3/2) :=
    Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
  show d1 - d0 < d0
  unfold d1 d0
  linarith

theorem issue_lt_one : d0 < 1 := by
  have h := displacement_cells.1
  linarith [h.1, h.2]

/-- The exact length `gap` is the reading of a rational register computed from the
retained parent ratio `3/2` alone, before any refinement is chosen. -/
theorem gap_register : deltaFactor = 625/576 ∧ read4 deltaFactor = gap :=
  ⟨by unfold deltaFactor factor; norm_num, decoded_correction.1⟩

/-! ### Score at the arrival: no slot, no policy -/

/-- With no interval between Eve's arrival and the score, exact contact holds only on
the refinements whose interpolant at `5/4` still equals the coarse value. -/
theorem arrival_contact_iff {P : Finset ℝ} (hp : (3/2:ℝ) ∈ P) :
    Meets d0 (right P) outer ↔ needed P = 0 := by
  have h := forward_iff hp (u := 0) ⟨le_rfl, gap_pos.le⟩
  rw [add_zero] at h
  rw [h]
  exact eq_comm

theorem inserted_arrival_misses : ¬ Meets d0 (right inserted) outer := by
  rw [arrival_contact_iff inserted_mem, needed_inserted]
  exact gap_pos.ne'

/-! ### One fixed forward command, continuous traversal, stationary peg -/

/-- Contact instants of one fixed forward command `q` traversed over the slot `[0,1]`. -/
theorem sweep_contact_time {q : ℝ} (pos : 0 < q) (lt : q < 1) {P : Finset ℝ}
    (hp : (3/2:ℝ) ∈ P) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    Meets d0 (right P + s*q) outer ↔ s = needed P / q := by
  obtain ⟨lo, hi⟩ := needed_range hp
  have top := mul_le_mul_of_nonneg_right hs.2 pos.le
  have a : s*q ∈ Set.Ico (0:ℝ) (0+1) := ⟨mul_nonneg hs.1 pos.le, by linarith⟩
  have b : needed P ∈ Set.Ico (0:ℝ) (0+1) := ⟨lo, by linarith [gap_short]⟩
  rw [terminal_iff, AddCircle.coe_eq_coe_iff_of_mem_Ico a b, eq_div_iff pos.ne']

/-- Any single forward command at least `gap` long, fixed before `P`, passes through
the stationary peg on every admissible refinement. At the contact the marker has
travelled `needed P ≤ gap` from its actual arrival. -/
theorem fixed_sweep_crosses {q : ℝ} (hq : gap ≤ q) {P : Finset ℝ} (hp : (3/2:ℝ) ∈ P) :
    ∃ s ∈ Set.Icc (0:ℝ) 1, Meets d0 (right P + s*q) outer ∧ s*q = needed P ∧ s*q ≤ gap := by
  obtain ⟨lo, hi⟩ := needed_range hp
  have qpos : 0 < q := gap_pos.trans_le hq
  have eq : needed P / q * q = needed P := div_mul_cancel₀ _ qpos.ne'
  refine ⟨needed P / q, ⟨div_nonneg lo qpos.le, (div_le_one qpos).mpr (hi.trans hq)⟩, ?_, eq, ?_⟩
  · rw [eq]
    exact (terminal_iff P _).mpr rfl
  · rw [eq]
    exact hi

/-- A command strictly longer than `gap` (and shorter than a turn) ends strictly past
the peg on every refinement, the coarse one included. -/
theorem overshoot_endpoint_misses {q : ℝ} (lo : gap < q) (hi : q < 1) {P : Finset ℝ}
    (hp : (3/2:ℝ) ∈ P) : ¬ Meets d0 (right P + q) outer := by
  have pos : 0 < q := gap_pos.trans lo
  intro hit
  have h := (sweep_contact_time pos hi hp (s := 1) ⟨by norm_num, le_rfl⟩).mp (by simpa using hit)
  rw [eq_div_iff pos.ne'] at h
  linarith [(needed_range hp).2]

/-- On the coarse run the only contact is the initial one. A slot open at its start
never contains a contact there. -/
theorem coarse_contact_only_initial {q : ℝ} (pos : 0 < q) (lt : q < 1) {s : ℝ}
    (hs : s ∈ Set.Icc (0:ℝ) 1) : Meets d0 (right coarse + s*q) outer ↔ s = 0 := by
  rw [sweep_contact_time pos lt coarse_mem hs, needed_coarse, zero_div]

/-- On the inserted run the contact is at `gap/q`, later than the coarse contact. -/
theorem inserted_contact_time {q : ℝ} (pos : 0 < q) (lt : q < 1) {s : ℝ}
    (hs : s ∈ Set.Icc (0:ℝ) 1) : Meets d0 (right inserted + s*q) outer ↔ s = gap / q := by
  rw [sweep_contact_time pos lt inserted_mem hs, needed_inserted]

/-- No translation, hence no prescribed tick of any common motion, puts both extreme
runs on the peg. Whole turns are allowed. -/
theorem no_common_translation (u : ℝ) :
    ¬ (Meets d0 (right coarse + u) outer ∧ Meets d0 (right inserted + u) outer) := by
  rintro ⟨a, b⟩
  rw [terminal_iff, needed_coarse] at a
  rw [terminal_iff, needed_inserted] at b
  have eq : ((0:ℝ) : Wheel) = (gap : Wheel) := a.symm.trans b
  have zero : (0:ℝ) ∈ Set.Ico (0:ℝ) (0+1) := ⟨le_rfl, by norm_num⟩
  have g : gap ∈ Set.Ico (0:ℝ) (0+1) := ⟨gap_pos.le, by linarith [gap_short]⟩
  exact gap_pos.ne ((AddCircle.coe_eq_coe_iff_of_mem_Ico zero g).mp eq)

/-- A sampled (rational) tick of a rational command never shows the marker on the peg
of the inserted run: the contact instant is irrational. -/
theorem rational_tick_never_sees (s q : ℚ) :
    ¬ Meets d0 (right inserted + (s:ℝ)*(q:ℝ)) outer := by
  have h := ActuatorContact.rational_misses (s*q)
  push_cast at h
  exact h

theorem contact_instant_irrational {q : ℚ} (hq : q ≠ 0) : Irrational (gap / (q:ℝ)) :=
  ActuatorContact.gap_irrational.div_ratCast hq

/-! ### The cap: `gap` against `gap + ε` -/

/-- A rational command whose whole length fits the cap `gap` never reaches the peg of
the inserted run at any instant of its traversal, forwards or backwards. -/
theorem capped_rational_never_crosses {q : ℚ} (cap : |(q:ℝ)| ≤ gap) {s : ℝ}
    (hs : s ∈ Set.Icc (0:ℝ) 1) : ¬ Meets d0 (right inserted + s*(q:ℝ)) outer := by
  intro hit
  rw [terminal_iff, needed_inserted] at hit
  have short := gap_short
  have pos := gap_pos
  have absle : |s * (q:ℝ)| ≤ |(q:ℝ)| := by
    rw [abs_mul, abs_of_nonneg hs.1]
    exact mul_le_of_le_one_left (abs_nonneg _) hs.2
  have b := abs_le.mp (absle.trans cap)
  have a1 : s * (q:ℝ) ∈ Set.Ico (-(1/2):ℝ) (-(1/2)+1) := ⟨by linarith [b.1], by linarith [b.2]⟩
  have a2 : gap ∈ Set.Ico (-(1/2):ℝ) (-(1/2)+1) := ⟨by linarith, by linarith⟩
  have eq : s * (q:ℝ) = gap := (AddCircle.coe_eq_coe_iff_of_mem_Ico a1 a2).mp hit
  have ge : gap ≤ |(q:ℝ)| := by
    calc gap = s * (q:ℝ) := eq.symm
      _ ≤ |s * (q:ℝ)| := le_abs_self _
      _ ≤ |(q:ℝ)| := absle
  exact ActuatorContact.gap_irrational.ne_rat |q| (by rw [Rat.cast_abs]; exact le_antisymm ge cap)

/-- Any program of rational commands whose total travel `total` fits the cap `gap`:
at every instant the marker's displacement `v` from the arrival has `|v| ≤ total`, and
no such displacement is on the peg of the inserted run. The number of commands, their
directions and the information used to choose them do not matter. -/
theorem capped_rational_travel_never_meets {total : ℚ} (cap : (total:ℝ) ≤ gap) {v : ℝ}
    (reach : |v| ≤ (total:ℝ)) : ¬ Meets d0 (right inserted + v) outer := by
  intro hit
  rw [terminal_iff, needed_inserted] at hit
  have short := gap_short
  have pos := gap_pos
  have b := abs_le.mp (reach.trans cap)
  have a1 : v ∈ Set.Ico (-(1/2):ℝ) (-(1/2)+1) := ⟨by linarith [b.1], by linarith [b.2]⟩
  have a2 : gap ∈ Set.Ico (-(1/2):ℝ) (-(1/2)+1) := ⟨by linarith, by linarith⟩
  have eq : v = gap := (AddCircle.coe_eq_coe_iff_of_mem_Ico a1 a2).mp hit
  have ge : gap ≤ (total:ℝ) := by
    calc gap = v := eq.symm
      _ ≤ |v| := le_abs_self _
      _ ≤ (total:ℝ) := reach
  exact ActuatorContact.gap_irrational.ne_rat total (le_antisymm ge cap)

/-- Dyadic commands exist strictly between `gap` and `gap + ε` for every `ε > 0`. -/
theorem dyadic_between {ε : ℝ} (hε : 0 < ε) :
    ∃ m h : ℕ, gap < (m:ℝ)/2^h ∧ (m:ℝ)/2^h < gap + ε := by
  obtain ⟨h, hh⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1/2:ℝ) < 1)
  have two : (0:ℝ) < 2^h := by positivity
  have small : 1 < ε * 2^h := by
    rw [one_div_pow, div_lt_iff₀ two] at hh
    exact hh
  have fl : (⌊gap * 2^h⌋₊ : ℝ) ≤ gap * 2^h := Nat.floor_le (mul_nonneg gap_pos.le two.le)
  have up : gap * 2^h < (⌊gap * 2^h⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  refine ⟨⌊gap * 2^h⌋₊ + 1, h, ?_, ?_⟩
  · rw [lt_div_iff₀ two]
    push_cast
    exact up
  · rw [div_lt_iff₀ two]
    push_cast
    nlinarith

/-- Crossing verdict, closed slot, stationary peg, one dyadic forward command chosen
before `P` and charged by its whole commanded length: a winning command within the
cap exists exactly when the cap strictly exceeds `gap`. -/
theorem dyadic_sweep_threshold (cap : ℝ) :
    (∃ m h : ℕ, (m:ℝ)/2^h ≤ cap ∧ ∀ P : Finset ℝ, (3/2:ℝ) ∈ P →
        ∃ s ∈ Set.Icc (0:ℝ) 1, Meets d0 (right P + s*((m:ℝ)/2^h)) outer) ↔ gap < cap := by
  constructor
  · rintro ⟨m, h, within, wins⟩
    by_contra low
    obtain ⟨s, hs, hit⟩ := wins inserted inserted_mem
    have nonneg : (0:ℝ) ≤ (m:ℝ)/2^h := by positivity
    have cast : (((m:ℚ)/2^h : ℚ) : ℝ) = (m:ℝ)/2^h := by push_cast; rfl
    refine capped_rational_never_crosses (q := (m:ℚ)/2^h) ?_ hs (by rw [cast]; exact hit)
    rw [cast, abs_of_nonneg nonneg]
    exact within.trans (not_lt.mp low)
  · intro above
    obtain ⟨m, h, lo, hi⟩ := dyadic_between (sub_pos.mpr above)
    refine ⟨m, h, by linarith, fun P hp => ?_⟩
    obtain ⟨s, hs, hit, _⟩ := fixed_sweep_crosses lo.le hp
    exact ⟨s, hs, hit⟩

/-- With real command lengths the threshold is attained: the cap `gap` itself suffices.
The witness length is `gap`, the reading of the register in `gap_register`. -/
theorem real_sweep_threshold (cap : ℝ) :
    (∃ q : ℝ, 0 ≤ q ∧ q ≤ cap ∧ ∀ P : Finset ℝ, (3/2:ℝ) ∈ P →
        ∃ s ∈ Set.Icc (0:ℝ) 1, Meets d0 (right P + s*q) outer) ↔ gap ≤ cap := by
  constructor
  · rintro ⟨q, nonneg, within, wins⟩
    by_contra low
    have qlt : q < gap := within.trans_lt (not_le.mp low)
    obtain ⟨s, hs, hit⟩ := wins inserted inserted_mem
    have top := mul_le_mul_of_nonneg_right hs.2 nonneg
    have range : s*q ∈ Set.Icc 0 gap := ⟨mul_nonneg hs.1 nonneg, by linarith⟩
    have eq := (forward_iff inserted_mem range).mp hit
    rw [needed_inserted] at eq
    linarith
  · intro enough
    refine ⟨gap, gap_pos.le, enough, fun P hp => ?_⟩
    obtain ⟨s, hs, hit, _⟩ := fixed_sweep_crosses le_rfl hp
    exact ⟨s, hs, hit⟩

/-- The repository's `1/32` example, for every refinement instead of the inserted one:
the command exceeds `gap`, crosses the peg at travel `needed P ≤ gap`, and ends past it. -/
theorem one_32nd_every_refinement {P : Finset ℝ} (hp : (3/2:ℝ) ∈ P) :
    gap < 1/32 ∧
    (∃ s ∈ Set.Icc (0:ℝ) 1, Meets d0 (right P + s*(1/32)) outer ∧ s*(1/32) = needed P) ∧
    ¬ Meets d0 (right P + 1/32) outer := by
  have upper := IssuedRotation.crossing_with_one_32nd.1
  obtain ⟨s, hs, hit, eq, _⟩ := fixed_sweep_crosses upper.le hp
  exact ⟨upper, ⟨s, hs, hit, eq⟩, overshoot_endpoint_misses upper (by norm_num) hp⟩

/-! ### Replay of the issued piece, charged from the actual arrival -/

/-- One continuous forward replay of the issued piece from the actual arrival crosses
the stationary peg on every refinement, costs `d0 > gap` if charged whole, and ends
past the peg. -/
theorem replay_crosses {P : Finset ℝ} (hp : (3/2:ℝ) ∈ P) :
    (∃ s ∈ Set.Icc (0:ℝ) 1, Meets d0 (right P + s * value issued) outer ∧
        s * value issued = needed P) ∧
    gap < value issued ∧ ¬ Meets d0 (right P + value issued) outer := by
  rw [issue_and_peg.2.2.1]
  obtain ⟨s, hs, hit, eq, _⟩ := fixed_sweep_crosses gap_lt_issue.le hp
  exact ⟨⟨s, hs, hit, eq⟩, gap_lt_issue, overshoot_endpoint_misses gap_lt_issue issue_lt_one hp⟩

/-- Undo the motion that actually ran, then replay the issued piece. The same two-step
instruction lands on the peg whatever the right motion was. -/
theorem undo_and_replay (r : ℝ) : Meets d0 (r + (-r + value issued)) outer := by
  rw [issue_and_peg.2.2.1]
  change (((d0 + (r + (-r + d0)) : ℝ) : Wheel)) = (outer : Wheel)
  rw [show d0 + (r + (-r + d0)) = d0 + d0 by ring, double_issue]

/-- Its net displacement is the needed correction, within `gap`; its total travel is
the whole arrival, beyond `gap`. -/
theorem undo_and_replay_ledger {P : Finset ℝ} (hp : (3/2:ℝ) ∈ P) :
    -(right P) + value issued = needed P ∧ needed P ≤ gap ∧
    |-(right P)| + |value issued| = gross P ∧ gap < gross P := by
  rw [issue_and_peg.2.2.1]
  obtain ⟨lo, hi⟩ := needed_range hp
  have twice := double_issue
  have bounds := deadline_bounds
  have dpos : 0 < d0 := gap_pos.trans gap_lt_issue
  have rpos : 0 ≤ right P := by
    have : needed P = outer - (d0 + right P) := rfl
    linarith [gap_lt_issue]
  refine ⟨?_, hi, ?_, ?_⟩
  · show -(right P) + d0 = outer - (d0 + right P)
    linarith
  · rw [abs_neg, abs_of_nonneg rpos, abs_of_pos dpos]
    show right P + d0 = d0 + right P
    ring
  · have : needed P = outer - gross P := rfl
    linarith [bounds.1, bounds.2.2]

/-! ### The decision as a common action (`ContactCriterion.common_action_iff`) -/

/-- The two extreme legal executions. -/
noncomputable def twoRuns : Bool → Finset ℝ
  | false => coarse
  | true => inserted

/-- Open loop, terminal verdict. The observation is constant (nothing that depends on
`P` is read), the action is one real displacement, and the verdict is exact contact
after it. The two extreme runs have no common winning action. -/
theorem no_open_loop_terminal :
    ¬ ∃ policy : Unit → ℝ, ∀ x : Bool, Meets d0 (right (twoRuns x) + policy ()) outer := by
  intro h
  obtain ⟨u, hu⟩ := (common_action_iff (fun _ : Bool => ())
    (fun x (u : ℝ) => Meets d0 (right (twoRuns x) + u) outer)).mp h ()
  exact no_common_translation u ⟨hu false rfl, hu true rfl⟩

/-- Same constant observation, same two runs, but the verdict is contact somewhere in
the closed slot. Every forward command `q ≥ gap` is a common winning action. -/
theorem open_loop_crossing {q : ℝ} (hq : gap ≤ q) :
    ∃ policy : Unit → ℝ, ∀ x : Bool,
      ∃ s ∈ Set.Icc (0:ℝ) 1, Meets d0 (right (twoRuns x) + s * policy ()) outer := by
  refine (common_action_iff (fun _ : Bool => ())
    (fun x (u : ℝ) => ∃ s ∈ Set.Icc (0:ℝ) 1, Meets d0 (right (twoRuns x) + s*u) outer)).mpr
    fun _ => ⟨q, fun x _ => ?_⟩
  have mem : (3/2:ℝ) ∈ twoRuns x := by cases x <;> [exact coarse_mem; exact inserted_mem]
  obtain ⟨s, hs, hit, _⟩ := fixed_sweep_crosses hq mem
  exact ⟨s, hs, hit⟩

/-- Same constant observation, terminal verdict, over *all* admissible refinements.
The action is now an instruction applied to the two retained records (actual arrival,
peg). One instruction is a common winning action although the required scalars differ. -/
theorem retained_records_common_action :
    ∃ policy : Unit → (ℝ → ℝ → ℝ), ∀ x : {P : Finset ℝ // (3/2:ℝ) ∈ P},
      policy () (gross x.1) outer ∈ Set.Icc 0 gap ∧
      Meets d0 (right x.1 + policy () (gross x.1) outer) outer := by
  refine (common_action_iff (fun _ : {P : Finset ℝ // (3/2:ℝ) ∈ P} => ())
    (fun x (a : ℝ → ℝ → ℝ) => a (gross x.1) outer ∈ Set.Icc 0 gap ∧
      Meets d0 (right x.1 + a (gross x.1) outer) outer)).mpr
    fun _ => ⟨forwardAdjustment, fun x _ => ?_⟩
  obtain ⟨_, lo, hi, hit⟩ := frozen_refinement x.2
  exact ⟨⟨lo, hi⟩, hit⟩

/-- A contact-triggered brake on a fixed command `q ≥ gap` holds the peg at the end of
the slot. Its specification mentions `needed P`: the stop is supplied by the contact,
not computed by the controller. -/
noncomputable def brakedAt (q : ℝ) (P : Finset ℝ) (s : ℝ) := gross P + min (s*q) (needed P)

theorem braked_final {q : ℝ} (hq : gap ≤ q) {P : Finset ℝ} (hp : (3/2:ℝ) ∈ P) :
    brakedAt q P 1 = outer ∧ min (1*q) (needed P) ≤ gap := by
  obtain ⟨lo, hi⟩ := needed_range hp
  have m : min (1*q) (needed P) = needed P := min_eq_right (by linarith)
  refine ⟨?_, by rw [m]; exact hi⟩
  rw [brakedAt, m]
  show gross P + (outer - gross P) = outer
  ring

#print axioms arrival_contact_iff
#print axioms inserted_arrival_misses
#print axioms sweep_contact_time
#print axioms fixed_sweep_crosses
#print axioms overshoot_endpoint_misses
#print axioms coarse_contact_only_initial
#print axioms inserted_contact_time
#print axioms no_common_translation
#print axioms rational_tick_never_sees
#print axioms contact_instant_irrational
#print axioms capped_rational_never_crosses
#print axioms capped_rational_travel_never_meets
#print axioms dyadic_between
#print axioms dyadic_sweep_threshold
#print axioms real_sweep_threshold
#print axioms one_32nd_every_refinement
#print axioms gap_register
#print axioms replay_crosses
#print axioms undo_and_replay
#print axioms undo_and_replay_ledger
#print axioms no_open_loop_terminal
#print axioms open_loop_crossing
#print axioms retained_records_common_action
#print axioms braked_final

end Landfall.AuditScratch.FrozenDeparture
