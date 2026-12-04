import Arithmetic.CellMidpoint
import Arithmetic.ChangeEvaluation

/-! A point is known only to lie between two ends `l` and `r`. One figure `x`
is reported for it, and the error is the distance between readings. The
equation `f x = (f l + f r) / 2` then has two unknowns. With the reading `f`
given, `MinimaxReport.forced_report` makes it the condition on the figure: the
reading of the forced report is midway between the readings of the two ends.
With the figures given, it is a condition on the reading. Three machines of
the library supply figures, and each has a theorem that solves for the
reading: the cut of every cell (`SternBrocot.questionMark_unique`), the mark
that halves every dyadic cell (`CarryClock.dyadic_marks_force_affine`), and
each arrival of Eve's walk between its neighbours (`CarryClock.equal_strides`).
Each is restated here beside the statement that starts from the reading. On
the arcs that the figures leave, the timed inequality `CarryClock.energy` is
an equality exactly when the equation holds. -/
namespace Landfall.MinimaxReading

open Finset MinimaxReport SternBrocot

local notation "L" => Real.logb 2

/-! A reading that is monotone between the two ends. -/
section Interval

variable {f : ℝ → ℝ} {l r : ℝ}

private theorem glb (le : l ≤ r) (mono : MonotoneOn f (Set.Icc l r)) :
    IsGLB (f '' Set.Icc l r) (f l) := (mono.map_isLeast (isLeast_Icc le)).isGLB

private theorem lub (le : l ≤ r) (mono : MonotoneOn f (Set.Icc l r)) :
    IsLUB (f '' Set.Icc l r) (f r) := (mono.map_isGreatest (isGreatest_Icc le)).isLUB

/-- The worst error of a report `z`, measured in the reading, is its distance
from the reading midway between the two ends plus half the arc between them. -/
theorem reading_within_iff (le : l ≤ r) (mono : MonotoneOn f (Set.Icc l r)) (z τ : ℝ) :
    Within (f '' Set.Icc l r) z τ ↔ |z - (f l + f r) / 2| + (f r - f l) / 2 ≤ τ :=
  within_iff (glb le mono) (lub le mono) z τ

/-- Half the arc between the two ends is the least worst error. -/
theorem reading_attainable_iff (le : l ≤ r) (mono : MonotoneOn f (Set.Icc l r)) (τ : ℝ) :
    (∃ z, Within (f '' Set.Icc l r) z τ) ↔ (f r - f l) / 2 ≤ τ :=
  attainable_iff (glb le mono) (lub le mono) τ

/-- At the least worst error the report is forced. Its reading is midway
between the readings of the two ends. -/
theorem reading_forced (le : l ≤ r) (mono : MonotoneOn f (Set.Icc l r)) (z : ℝ) :
    Within (f '' Set.Icc l r) z ((f r - f l) / 2) ↔ z = (f l + f r) / 2 :=
  forced_report (glb le mono) (lub le mono) z

/-- The worst error of the reading of a figure `x` is the larger of the two
arcs that the figure leaves. -/
theorem figure_within_iff (le : l ≤ r) (mono : MonotoneOn f (Set.Icc l r)) (x τ : ℝ) :
    Within (f '' Set.Icc l r) (f x) τ ↔ max (f x - f l) (f r - f x) ≤ τ := by
  rw [reading_within_iff le mono]
  rcases le_total (f x - f l) (f r - f x) with h | h
  · rw [max_eq_right h, abs_of_nonpos (by linarith)]
    constructor <;> intro h' <;> linarith
  · rw [max_eq_left h, abs_of_nonneg (by linarith)]
    constructor <;> intro h' <;> linarith

/-- On the two arcs that a figure leaves, the timed inequality misses equality
by the square of twice what the figure loses to the forced report. -/
theorem timed_defect (f : ℝ → ℝ) (l r x : ℝ) :
    2 * ((f x - f l) ^ 2 + (f r - f x) ^ 2) - (f r - f l) ^ 2 =
      (2 * (max (f x - f l) (f r - f x) - (f r - f l) / 2)) ^ 2 := by
  rcases le_total (f x - f l) (f r - f x) with h | h
  · rw [max_eq_right h]
    ring
  · rw [max_eq_left h]
    ring

end Interval

/-! Any number of arcs at successive ticks, as in `CarryClock.energy`. -/
section Arcs

/-- Among `n` arcs, none exceeds the mean exactly when the timed inequality is
an equality. -/
theorem arcs_le_mean_iff (g : ℕ → ℝ) {n : ℕ} (hn : 0 < n) :
    (∀ k < n, g k ≤ (∑ j ∈ range n, g j) / n) ↔
      (∑ k ∈ range n, g k) ^ 2 = n * ∑ k ∈ range n, g k ^ 2 := by
  rw [CarryClock.energy_eq_iff g hn]
  refine ⟨fun le k hk => ?_, fun eq k hk => (eq k hk).le⟩
  have n0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have total : ∑ j ∈ range n, ((∑ i ∈ range n, g i) / n - g j) = 0 := by
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_div_cancel₀ _ n0, sub_self]
  have zero := (sum_eq_zero_iff_of_nonneg
    (fun j hj => sub_nonneg.mpr (le j (mem_range.mp hj)))).mp total k (mem_range.mpr hk)
  linarith

/-- Marks `p 0 ≤ ⋯ ≤ p n` in a reading, and a point known only by the pair of
neighbouring marks that holds it. If each of the `n` pairs admits a report
within `τ`, then `τ` is at least the whole arc divided by `2n`. -/
theorem marks_bound (p : ℕ → ℝ) {n : ℕ} (hn : 0 < n) (step : ∀ k < n, p k ≤ p (k + 1))
    {τ : ℝ} (all : ∀ k < n, ∃ z, Within (Set.Icc (p k) (p (k + 1))) z τ) :
    (p n - p 0) / (2 * n) ≤ τ := by
  have each : ∀ k ∈ range n, p (k + 1) - p k ≤ 2 * τ := fun k hk => by
    have hk' := mem_range.mp hk
    have h := (attainable_iff (isGLB_Icc (step k hk')) (isLUB_Icc (step k hk')) τ).mp (all k hk')
    linarith
  have sum := sum_le_sum each
  rw [sum_range_sub, sum_const, card_range, nsmul_eq_mul] at sum
  have pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- The marks meet that least tolerance exactly when the timed inequality on
their arcs is an equality. -/
theorem marks_optimal_iff (p : ℕ → ℝ) {n : ℕ} (hn : 0 < n)
    (step : ∀ k < n, p k ≤ p (k + 1)) :
    (∀ k < n, ∃ z, Within (Set.Icc (p k) (p (k + 1))) z ((p n - p 0) / (2 * n))) ↔
      (p n - p 0) ^ 2 = n * ∑ k ∈ range n, (p (k + 1) - p k) ^ 2 := by
  have pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have key := arcs_le_mean_iff (fun k => p (k + 1) - p k) hn
  simp only [sum_range_sub] at key
  rw [← key]
  refine forall₂_congr fun k hk => ?_
  rw [attainable_iff (isGLB_Icc (step k hk)) (isLUB_Icc (step k hk))]
  have e : (p n - p 0) / (2 * n) = (p n - p 0) / n / 2 := by
    field_simp
  rw [e]
  constructor <;> intro h <;> linarith

end Arcs

/-! The dyadic address marks of the binade. -/
section Dyadic

private theorem dyadic_le (n j : ℕ) :
    (1 : ℝ) + (j : ℝ) / 2 ^ n ≤ 1 + ((j : ℝ) + 1) / 2 ^ n := by
  have two : (0 : ℝ) < 2 ^ n := by positivity
  have : (j : ℝ) / 2 ^ n ≤ ((j : ℝ) + 1) / 2 ^ n := by
    apply div_le_div_of_nonneg_right _ two.le
    linarith
  linarith

/-- Forward. In the affine reading the forced report on a dyadic cell of depth
`n` is the reading of the mark that halves it, and the error is half the
cell's length. -/
theorem dyadic_forced (n j : ℕ) (z : ℝ) :
    Within ((fun x : ℝ => x - 1) '' Set.Icc (1 + (j : ℝ) / 2 ^ n) (1 + ((j : ℝ) + 1) / 2 ^ n))
        z (1 / 2 ^ (n + 1)) ↔
      z = (2 * (j : ℝ) + 1) / 2 ^ (n + 1) := by
  have two : (0 : ℝ) < 2 ^ n := by positivity
  have mono : MonotoneOn (fun x : ℝ => x - 1)
      (Set.Icc (1 + (j : ℝ) / 2 ^ n) (1 + ((j : ℝ) + 1) / 2 ^ n)) :=
    fun _ _ _ _ le => by simpa using le
  have radius : ((1 + ((j : ℝ) + 1) / 2 ^ n - 1) - (1 + (j : ℝ) / 2 ^ n - 1)) / 2 =
      1 / 2 ^ (n + 1) := by
    rw [pow_succ]
    field_simp
    ring
  have centre : ((1 + (j : ℝ) / 2 ^ n - 1) + (1 + ((j : ℝ) + 1) / 2 ^ n - 1)) / 2 =
      (2 * (j : ℝ) + 1) / 2 ^ (n + 1) := by
    rw [pow_succ]
    field_simp
    ring
  have key := reading_forced (f := fun x : ℝ => x - 1) (dyadic_le n j) mono z
  rw [radius, centre] at key
  exact key

/-- Reverse. A monotone reading, rooted at both ends of the binade, in which
the mark that halves every dyadic cell is the forced report is the affine
reading. -/
theorem forced_halvings_unique {f : ℝ → ℝ} (mono : MonotoneOn f (Set.Icc 1 2))
    (zero : f 1 = 0) (one : f 2 = 1)
    (forced : ∀ n j : ℕ, j < 2 ^ n →
      Within (f '' Set.Icc (1 + (j : ℝ) / 2 ^ n) (1 + ((j : ℝ) + 1) / 2 ^ n))
        (f (1 + (2 * (j : ℝ) + 1) / 2 ^ (n + 1)))
        ((f (1 + ((j : ℝ) + 1) / 2 ^ n) - f (1 + (j : ℝ) / 2 ^ n)) / 2)) :
    Set.EqOn f (fun x => x - 1) (Set.Icc 1 2) := by
  apply CarryClock.dyadic_marks_force_affine mono
  intro n
  induction n with
  | zero =>
    intro j hj
    have : j = 0 ∨ j = 1 := by
      simp only [pow_zero] at hj
      omega
    rcases this with rfl | rfl
    · simpa using zero
    · have e : (1 : ℝ) + ((1 : ℕ) : ℝ) / 2 ^ 0 = 2 := by norm_num
      rw [e, one]
      norm_num
  | succ n ih =>
    intro j hj
    have two : (0 : ℝ) < 2 ^ n := by positivity
    rcases Nat.even_or_odd' j with ⟨i, rfl | rfl⟩
    · have hi : i ≤ 2 ^ n := by
        rw [pow_succ] at hj
        omega
      have same : (1 : ℝ) + ((2 * i : ℕ) : ℝ) / 2 ^ (n + 1) = 1 + (i : ℝ) / 2 ^ n := by
        push_cast
        rw [pow_succ]
        field_simp
      rw [same, ih i hi]
      push_cast
      rw [pow_succ]
      field_simp
    · have hi : i < 2 ^ n := by
        rw [pow_succ] at hj
        omega
      have sub : Set.Icc (1 + (i : ℝ) / 2 ^ n) (1 + ((i : ℝ) + 1) / 2 ^ n) ⊆
          Set.Icc (1 : ℝ) 2 := by
        apply Set.Icc_subset_Icc
        · have : (0 : ℝ) ≤ (i : ℝ) / 2 ^ n := by positivity
          linarith
        · have : ((i : ℝ) + 1) / 2 ^ n ≤ 1 := by
            rw [div_le_one two]
            exact_mod_cast hi
          linarith
      have mid := (reading_forced (dyadic_le n i) (mono.mono sub) _).mp (forced n i hi)
      have right := ih (i + 1) hi
      push_cast at right
      rw [ih i hi.le, right] at mid
      push_cast
      rw [mid, pow_succ]
      field_simp
      ring

end Dyadic

/-! Eve's walk. Her arrivals are marks in the lifted reading, and the arc
between two successive arrivals is a stride of `CarryClock`. -/
section Walk

open CarryClock

/-- The lifted reading at tick `k`: the reading of Eve's position plus the
halvings counted so far. -/
noncomputable def lifted (f : ℝ → ℝ) (m : ℝ) (k : ℕ) : ℝ := f (orbit m k) + turns m k

/-- The arc between two successive arrivals is the stride. -/
theorem lifted_succ (f : ℝ → ℝ) (m : ℝ) (k : ℕ) :
    lifted f m (k + 1) - lifted f m k = stride f m (orbit m k) := by
  simp only [lifted, stride, orbit_succ, turns_succ]
  push_cast
  ring

/-- In the logarithmic reading the arrivals are equally spaced. -/
theorem lifted_log {m : ℝ} (hm : m ∈ Set.Ico 1 2) (k : ℕ) : lifted L m k = k * L m := by
  rw [lifted, log_orbit hm k]
  ring

/-- A monotone rooted reading never steps backward, so two successive arrivals
enclose an arc. -/
theorem stride_nonneg {f : ℝ → ℝ} {m x : ℝ} (hm : m ∈ Set.Ico 1 2) (hf : Rooted f)
    (mono : MonotoneOn f (Set.Ico 1 2)) (hx : x ∈ Set.Ico 1 2) : 0 ≤ stride f m x := by
  have mem := step_mem hm hx
  unfold stride
  by_cases h : m * x < 2
  · have e1 : step m x = m * x := if_pos h
    have e2 : carry m x = 0 := if_pos h
    have le : x ≤ step m x := by
      rw [e1]
      nlinarith [hm.1, hx.1]
    have up := mono hx mem le
    rw [e2]
    push_cast
    linarith
  · have e2 : carry m x = 1 := if_neg h
    have a := (hf.2 x hx).2
    have b := (hf.2 _ mem).1
    rw [e2]
    push_cast
    linarith

/-- A point is known only by the two successive arrivals that hold its lifted
reading. Over ticks `s` to `s + n`, with no stride negative, every such pair
admits a report within the least tolerance exactly when the strides are
equal. -/
theorem strides_optimal_iff (f : ℝ → ℝ) (m : ℝ) (s : ℕ) {n : ℕ} (hn : 0 < n)
    (forward : ∀ k < n, 0 ≤ stride f m (orbit m (s + k))) :
    (∀ k < n, ∃ z, Within (Set.Icc (lifted f m (s + k)) (lifted f m (s + k + 1))) z
        ((lifted f m (s + n) - lifted f m s) / (2 * n))) ↔
      ∀ k < n, stride f m (orbit m (s + k)) = (lifted f m (s + n) - lifted f m s) / n := by
  have arcs : ∀ k, lifted f m (s + (k + 1)) - lifted f m (s + k) = stride f m (orbit m (s + k)) :=
    fun k => lifted_succ f m (s + k)
  have step : ∀ k < n, lifted f m (s + k) ≤ lifted f m (s + (k + 1)) := fun k hk => by
    linarith [arcs k, forward k hk]
  have total : ∑ k ∈ range n, stride f m (orbit m (s + k)) =
      lifted f m (s + n) - lifted f m s := by
    simp only [← arcs]
    rw [sum_range_sub (fun k => lifted f m (s + k))]
    simp
  have equal := energy_eq_iff (fun k => stride f m (orbit m (s + k))) hn
  rw [total] at equal
  have key := marks_optimal_iff (fun k => lifted f m (s + k)) hn step
  simp only [arcs, Nat.add_zero] at key
  rw [← equal, ← key]
  rfl

/-- Forward. In the logarithmic reading the arrivals of every walk meet the
least tolerance over every run of ticks. -/
theorem log_arrivals_optimal {m : ℝ} (hm : m ∈ Set.Ico 1 2) (s : ℕ) {n : ℕ} (hn : 0 < n) :
    ∀ k < n, ∃ z, Within (Set.Icc (lifted L m (s + k)) (lifted L m (s + k + 1))) z
      ((lifted L m (s + n) - lifted L m s) / (2 * n)) := by
  have each : ∀ k, stride L m (orbit m k) = L m := (log_passes hm).2
  have pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [strides_optimal_iff L m s hn (fun k _ => by rw [each]; exact (log_mem hm).1)]
  intro k _
  rw [each, lifted_log hm, lifted_log hm]
  push_cast
  field_simp
  ring

/-- Reverse. A rooted reading with no stride negative, whose arrivals meet the
least tolerance over every run of ticks from the root, is the logarithm at
every position Eve visits. -/
theorem optimal_arrivals_force_log {f : ℝ → ℝ} {m : ℝ} (hm : m ∈ Set.Ico 1 2)
    (hf : Rooted f) (forward : ∀ k, 0 ≤ stride f m (orbit m k))
    (optimal : ∀ n, 0 < n → ∀ k < n,
      ∃ z, Within (Set.Icc (lifted f m k) (lifted f m (k + 1))) z
        ((lifted f m n - lifted f m 0) / (2 * n))) :
    ∀ n, f (orbit m n) = L (orbit m n) := by
  have equal : ∀ k, stride f m (orbit m k) = stride f m (orbit m 0) := by
    intro k
    have h := (strides_optimal_iff f m 0 (Nat.succ_pos k)
      (fun j _ => by simpa using forward j)).mp (by simpa using optimal (k + 1) (Nat.succ_pos k))
    have a := h k (Nat.lt_succ_self k)
    have b := h 0 (Nat.succ_pos k)
    simp only [Nat.zero_add] at a b
    rw [a, b]
  exact (equal_strides hm hf equal).2

/-- Forward, one arrival at a time. In the logarithmic reading each arrival is
the forced report between the arrivals before and after it. -/
theorem log_arrival_forced {m : ℝ} (hm : m ∈ Set.Ico 1 2) (k : ℕ) (z : ℝ) :
    Within (Set.Icc (lifted L m k) (lifted L m (k + 2))) z
        ((lifted L m (k + 2) - lifted L m k) / 2) ↔
      z = lifted L m (k + 1) := by
  have s0 : 0 ≤ L m := (log_mem hm).1
  have le : lifted L m k ≤ lifted L m (k + 2) := by
    simp only [lifted_log hm]
    push_cast
    nlinarith
  have centre : (lifted L m k + lifted L m (k + 2)) / 2 = lifted L m (k + 1) := by
    simp only [lifted_log hm]
    push_cast
    ring
  rw [forced_report (isGLB_Icc le) (isLUB_Icc le), centre]

/-- Reverse, one arrival at a time. A rooted reading with no stride negative,
in which each arrival is the forced report between the arrivals before and
after it, is the logarithm at every position Eve visits. -/
theorem forced_arrivals_force_log {f : ℝ → ℝ} {m : ℝ} (hm : m ∈ Set.Ico 1 2)
    (hf : Rooted f) (forward : ∀ k, 0 ≤ stride f m (orbit m k))
    (forced : ∀ k, Within (Set.Icc (lifted f m k) (lifted f m (k + 2))) (lifted f m (k + 1))
      ((lifted f m (k + 2) - lifted f m k) / 2)) :
    ∀ n, f (orbit m n) = L (orbit m n) := by
  have next : ∀ k, stride f m (orbit m (k + 1)) = stride f m (orbit m k) := by
    intro k
    have a := lifted_succ f m k
    have b : lifted f m (k + 2) - lifted f m (k + 1) = stride f m (orbit m (k + 1)) :=
      lifted_succ f m (k + 1)
    have le : lifted f m k ≤ lifted f m (k + 2) := by
      linarith [forward k, forward (k + 1)]
    have mid := (forced_report (isGLB_Icc le) (isLUB_Icc le) _).mp (forced k)
    linarith
  have equal : ∀ k, stride f m (orbit m k) = stride f m (orbit m 0) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [next k, ih]
  exact (equal_strides hm hf equal).2

end Walk

/-! One cut of one cell. -/
section Cut

variable {f : ℝ → ℝ} {I : Cell}

private theorem ends_le (h : I.Unimodular) : I.left ≤ I.right :=
  (h.mediant_mem.1.trans h.mediant_mem.2).le

/-- In a reading that is monotone on a cell, the reading of the cut is the
forced report on the cell exactly when the two children have equal arcs. -/
theorem mediant_forced_iff (h : I.Unimodular) (mono : MonotoneOn f (Set.Icc I.left I.right)) :
    Within (f '' Set.Icc I.left I.right) (f I.mediant) ((f I.right - f I.left) / 2) ↔
      f I.mediant = (f I.left + f I.right) / 2 :=
  reading_forced (ends_le h) mono _

/-- The same condition as equality in the timed inequality on the two arcs of
the cut. -/
theorem mediant_forced_iff_timed (h : I.Unimodular)
    (mono : MonotoneOn f (Set.Icc I.left I.right)) :
    Within (f '' Set.Icc I.left I.right) (f I.mediant) ((f I.right - f I.left) / 2) ↔
      (f I.right - f I.left) ^ 2 =
        2 * ((f I.mediant - f I.left) ^ 2 + (f I.right - f I.mediant) ^ 2) := by
  rw [mediant_forced_iff h mono, timed_equality_iff]

/-- A quarter of the cell's arc is the least error that any cut leaves on both
sides, by `marks_bound` with two arcs. The mediant leaves it to both children
exactly when the two children have equal arcs. -/
theorem children_attainable_iff (h : I.Unimodular)
    (mono : MonotoneOn f (Set.Icc I.left I.right)) :
    ((∃ z, Within (f '' Set.Icc I.left I.mediant) z ((f I.right - f I.left) / 4)) ∧
        ∃ z, Within (f '' Set.Icc I.mediant I.right) z ((f I.right - f I.left) / 4)) ↔
      f I.mediant = (f I.left + f I.right) / 2 := by
  have mid := h.mediant_mem
  rw [reading_attainable_iff mid.1.le (mono.mono (Set.Icc_subset_Icc le_rfl mid.2.le)),
    reading_attainable_iff mid.2.le (mono.mono (Set.Icc_subset_Icc mid.1.le le_rfl))]
  constructor
  · rintro ⟨a, b⟩
    linarith
  · intro eq
    constructor <;> linarith

/-- Equal children as a statement about reports. The reading is rooted at both
ends, and on every cell the reading of the cut is the forced report. -/
theorem equalChildren_iff (mono : MonotoneOn f (Set.Icc 0 1)) :
    EqualChildren f ↔ f 0 = 0 ∧ f 1 = 1 ∧ ∀ w : List Bool,
      Within (f '' Set.Icc (cell w).left (cell w).right) (f (cell w).mediant)
        ((f (cell w).right - f (cell w).left) / 2) := by
  unfold EqualChildren
  refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun w => ?_
  exact (mediant_forced_iff (unimodular w)
    (mono.mono (Set.Icc_subset_Icc (left_mem w).1 (right_mem w).2))).symm

/-- The reading is determined by the reports. A monotone reading, rooted at
both ends, in which the cut of every cell is the forced report is the
question-mark reading. -/
theorem forced_cuts_unique (mono : MonotoneOn f (Set.Icc 0 1)) (zero : f 0 = 0) (one : f 1 = 1)
    (forced : ∀ w : List Bool,
      Within (f '' Set.Icc (cell w).left (cell w).right) (f (cell w).mediant)
        ((f (cell w).right - f (cell w).left) / 2)) :
    Set.EqOn f questionMark (Set.Icc 0 1) :=
  questionMark_unique ((equalChildren_iff mono).mpr ⟨zero, one, forced⟩) mono

end Cut

/-! Three readings on one cell. Each error is half the weight that
`SternBrocot.width`, `SternBrocot.cell_arc` and `SternBrocot.log_weight` give
the cell. -/
section Figures

/-- Length. The forced report on a cell is its midpoint, and the error is half
the length `1 / (b * d)`. -/
theorem length_forced {I : Cell} (h : I.Unimodular) (z : ℝ) :
    Within (Set.Icc I.left I.right) z (1 / (2 * ((I.b : ℝ) * I.d))) ↔
      z = (I.left + I.right) / 2 := by
  have le := ends_le h
  have radius : (I.right - I.left) / 2 = 1 / (2 * ((I.b : ℝ) * I.d)) := by
    rw [h.width]
    ring
  rw [← radius]
  exact forced_report (isGLB_Icc le) (isLUB_Icc le) z

private theorem mediant_arcs {I : Cell} (h : I.Unimodular) :
    I.mediant - I.left = 1 / ((I.b : ℝ) * (I.b + I.d)) ∧
      I.right - I.mediant = 1 / ((I.d : ℝ) * (I.b + I.d)) := by
  have hb : (0 : ℝ) < I.b := Nat.cast_pos.mpr h.2.1
  have hd : (0 : ℝ) < I.d := Nat.cast_pos.mpr h.2.2
  have det : (I.b : ℝ) * I.c = I.a * I.d + 1 := by exact_mod_cast h.1
  unfold Cell.mediant Cell.left Cell.right
  constructor
  · rw [div_sub_div _ _ (by positivity) hb.ne', div_eq_div_iff (by positivity) (by positivity)]
    linear_combination ((I.b : ℝ) * (I.b + I.d)) * det
  · rw [div_sub_div _ _ hd.ne' (by positivity), div_eq_div_iff (by positivity) (by positivity)]
    linear_combination ((I.d : ℝ) * (I.b + I.d)) * det

/-- Scored by length, the worst error of the mediant is
`1 / (min b d * (b + d))`, against `1 / (2 * b * d)` for the midpoint. The
ratio is `2 * max b d / (b + d)`. -/
theorem mediant_length_within_iff {I : Cell} (h : I.Unimodular) (τ : ℝ) :
    Within (Set.Icc I.left I.right) I.mediant τ ↔
      1 / (((min I.b I.d : ℕ) : ℝ) * ((I.b : ℝ) + I.d)) ≤ τ := by
  have hb : (0 : ℝ) < I.b := Nat.cast_pos.mpr h.2.1
  have hd : (0 : ℝ) < I.d := Nat.cast_pos.mpr h.2.2
  have key := figure_within_iff (f := fun x => x) (ends_le h) (fun _ _ _ _ le => le) I.mediant τ
  rw [Set.image_id'] at key
  rw [key, (mediant_arcs h).1, (mediant_arcs h).2]
  rcases le_total I.b I.d with le | le
  · have leR : (I.b : ℝ) ≤ I.d := by exact_mod_cast le
    rw [min_eq_left le, max_eq_left (one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_right leR (by positivity)))]
  · have leR : (I.d : ℝ) ≤ I.b := by exact_mod_cast le
    rw [min_eq_right le, max_eq_right (one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_right leR (by positivity)))]

/-- Scored by length, the cut is the forced report exactly when the two
denominators are equal. -/
theorem length_cut_forced_iff {I : Cell} (h : I.Unimodular) :
    Within (Set.Icc I.left I.right) I.mediant (1 / (2 * ((I.b : ℝ) * I.d))) ↔ I.b = I.d := by
  have hb : (0 : ℝ) < I.b := Nat.cast_pos.mpr h.2.1
  have hd : (0 : ℝ) < I.d := Nat.cast_pos.mpr h.2.2
  have arcs := mediant_arcs h
  have split : I.mediant = (I.left + I.right) / 2 ↔ I.mediant - I.left = I.right - I.mediant := by
    constructor <;> intro e <;> linarith
  rw [length_forced h, split, arcs.1, arcs.2, div_eq_div_iff (by positivity) (by positivity)]
  constructor
  · intro e
    have : (I.b : ℝ) = I.d := by nlinarith
    exact_mod_cast this
  · intro e
    rw [e]

/-- Equal children. The forced report on a cell of depth `n` is the reading of
its mediant, and the error is half the arc `1 / 2 ^ n`. -/
theorem questionMark_forced (w : List Bool) (z : ℝ) :
    Within (questionMark '' Set.Icc (cell w).left (cell w).right) z (1 / 2 ^ (w.length + 1)) ↔
      z = questionMark (cell w).mediant := by
  have sub : Set.Icc (cell w).left (cell w).right ⊆ Set.Icc (0 : ℝ) 1 :=
    Set.Icc_subset_Icc (left_mem w).1 (right_mem w).2
  have radius : (questionMark (cell w).right - questionMark (cell w).left) / 2 =
      1 / 2 ^ (w.length + 1) := by
    rw [cell_arc questionMark_equal_children w, pow_succ]
    ring
  rw [← radius, reading_forced (ends_le (unimodular w)) (questionMark_monotone.mono sub),
    questionMark_equal_children.2.2 w]

/-- Among the points of the unit interval, the mediant alone has the forced
reading. -/
theorem questionMark_figure (w : List Bool) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Within (questionMark '' Set.Icc (cell w).left (cell w).right) (questionMark x)
        (1 / 2 ^ (w.length + 1)) ↔ x = (cell w).mediant := by
  have mid : (cell w).mediant ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(left_mem w).1.trans (mediant_mem w).1.le, (mediant_mem w).2.le.trans (right_mem w).2⟩
  rw [questionMark_forced]
  exact CarryCells.questionMark_strict.injOn.eq_iff hx mid

/-- The figure of a cell whose reading `log₂ (1 + x)` is midway between the
readings of the two ends. It is one less than the geometric mean of one plus
each end. -/
noncomputable def logFigure (I : Cell) : ℝ := Real.sqrt ((1 + I.left) * (1 + I.right)) - 1

private theorem left_nonneg (I : Cell) : 0 ≤ I.left :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

private theorem right_nonneg (I : Cell) : 0 ≤ I.right :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Its reading is midway between the readings of the two ends. -/
theorem logFigure_reading (I : Cell) :
    L (1 + logFigure I) = (L (1 + I.left) + L (1 + I.right)) / 2 := by
  have lpos : 0 < 1 + I.left := by linarith [left_nonneg I]
  have rpos : 0 < 1 + I.right := by linarith [right_nonneg I]
  have half : L (Real.sqrt ((1 + I.left) * (1 + I.right))) =
      L ((1 + I.left) * (1 + I.right)) / 2 := by
    simp only [Real.logb, Real.log_sqrt (mul_pos lpos rpos).le]
    ring
  rw [logFigure, add_sub_cancel, half, Real.logb_mul lpos.ne' rpos.ne']

/-- The figure lies strictly inside the cell. -/
theorem logFigure_mem {I : Cell} (h : I.Unimodular) :
    I.left < logFigure I ∧ logFigure I < I.right := by
  have lt := h.mediant_mem.1.trans h.mediant_mem.2
  have lpos : 0 < 1 + I.left := by linarith [left_nonneg I]
  have rpos : 0 < 1 + I.right := by linarith [right_nonneg I]
  unfold logFigure
  constructor
  · have : 1 + I.left < Real.sqrt ((1 + I.left) * (1 + I.right)) := by
      rw [Real.lt_sqrt lpos.le]
      nlinarith
    linarith
  · have : Real.sqrt ((1 + I.left) * (1 + I.right)) < 1 + I.right := by
      rw [Real.sqrt_lt' rpos]
      nlinarith
    linarith

/-- The logarithm. The forced report on a cell is the reading of that figure,
and the error is half the weight `log₂ (1 + 1 / N)` with `N = d * (a + b)`. -/
theorem log_forced (w : List Bool) (z : ℝ) :
    Within ((fun x => L (1 + x)) '' Set.Icc (cell w).left (cell w).right) z
        (L (1 + 1 / (((cell w).d : ℝ) * ((cell w).a + (cell w).b))) / 2) ↔
      z = L (1 + logFigure (cell w)) := by
  have mono : MonotoneOn (fun x => L (1 + x)) (Set.Icc (cell w).left (cell w).right) := by
    intro x hx y _ le
    have xpos : 0 < 1 + x := by linarith [left_nonneg (cell w), hx.1]
    exact Real.logb_le_logb_of_le one_lt_two xpos (by linarith)
  rw [← log_weight w, logFigure_reading]
  exact reading_forced (ends_le (unimodular w)) mono z

/-- The figure is never a fraction. The square of one plus the figure is
`N * (N + 1) / (b * d) ^ 2` with `N = d * (a + b)`, and two consecutive
positive integers have no square product. -/
theorem logFigure_irrational {I : Cell} (h : I.Unimodular) : Irrational (logFigure I) := by
  obtain ⟨det, hb, hd⟩ := h
  have bR : (0 : ℝ) < I.b := Nat.cast_pos.mpr hb
  have dR : (0 : ℝ) < I.d := Nat.cast_pos.mpr hd
  have detR : (I.b : ℝ) * I.c = I.a * I.d + 1 := by exact_mod_cast det
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = I.d * (I.a + I.b) := ⟨_, rfl⟩
  have Npos : 0 < N := hN ▸ Nat.mul_pos hd (by omega)
  have product : (1 + I.left) * (1 + I.right) =
      ((N * (N + 1) : ℕ) : ℝ) / ((I.b * I.d : ℕ) : ℝ) ^ 2 := by
    have clear : ((I.a : ℝ) + I.b) * (I.c + I.d) * (I.b * I.d) =
        (I.d * (I.a + I.b)) * (I.d * (I.a + I.b) + 1) := by
      linear_combination ((I.a : ℝ) + I.b) * I.d * detR
    have shape : (1 + I.left) * (1 + I.right) =
        ((I.a : ℝ) + I.b) * (I.c + I.d) * (I.b * I.d) / (I.b * I.d) ^ 2 := by
      unfold Cell.left Cell.right
      field_simp
      ring
    rw [shape, clear]
    push_cast [hN]
    rfl
  have notSquare : ¬ IsSquare (N * (N + 1)) := by
    rintro ⟨r, hr⟩
    exact Nat.not_exists_sq (m := N) (n := N * (N + 1)) (by nlinarith) (by nlinarith)
      ⟨r, hr.symm⟩
  have root := irrational_sqrt_natCast_iff.mpr notSquare
  have nonzero : I.b * I.d ≠ 0 := (Nat.mul_pos hb hd).ne'
  have figure : logFigure I =
      Real.sqrt ((N * (N + 1) : ℕ) : ℝ) / ((I.b * I.d : ℕ) : ℝ) - (1 : ℕ) := by
    rw [logFigure, product, Real.sqrt_div (Nat.cast_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]
    norm_num
  rw [figure]
  exact (root.div_natCast nonzero).sub_natCast 1

/-- In the logarithmic reading the cut is the forced report on no cell. -/
theorem log_cut_not_forced (w : List Bool) :
    ¬ Within ((fun x => L (1 + x)) '' Set.Icc (cell w).left (cell w).right)
        (L (1 + (cell w).mediant))
        (L (1 + 1 / (((cell w).d : ℝ) * ((cell w).a + (cell w).b))) / 2) := by
  rw [log_forced]
  intro eq
  have mpos : 0 < 1 + (cell w).mediant := by linarith [(left_mem w).1, (mediant_mem w).1]
  have fpos : 0 < 1 + logFigure (cell w) := by
    linarith [(left_mem w).1, (logFigure_mem (unimodular w)).1]
  have same := Real.logb_injOn_pos one_lt_two mpos fpos eq
  apply logFigure_irrational (unimodular w)
  refine ⟨(((cell w).a + (cell w).c : ℕ) : ℚ) / (((cell w).b + (cell w).d : ℕ) : ℚ), ?_⟩
  have fig : logFigure (cell w) = (cell w).mediant := by linarith
  rw [fig, Cell.mediant]
  push_cast
  rfl

/-- The unit cell and the cell of `01` have the same forced figure. -/
theorem logFigure_shared :
    logFigure (cell []) = Real.sqrt 2 - 1 ∧ logFigure (cell [false, true]) = Real.sqrt 2 - 1 := by
  constructor <;>
    norm_num [logFigure, cell, Cell.descend, root, Cell.child, Cell.left, Cell.right]

/-- The word `01` under the three readings. The forced figures are the mediant
`2/5`, the figure `√2 - 1` and the midpoint `5/12`. Each error is half the
weight in `SternBrocot.three_weights`. -/
theorem three_reports (z : ℝ) :
    (Within (questionMark '' Set.Icc (cell [false, true]).left (cell [false, true]).right) z
          (1 / 8) ↔ z = questionMark (2 / 5)) ∧
      (Within ((fun x => L (1 + x)) '' Set.Icc (cell [false, true]).left
          (cell [false, true]).right) z (L (9 / 8) / 2) ↔ z = L (1 + (Real.sqrt 2 - 1))) ∧
      (Within (Set.Icc (cell [false, true]).left (cell [false, true]).right) z (1 / 12) ↔
        z = 5 / 12) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := questionMark_forced [false, true] z
    have mid : (cell [false, true]).mediant = 2 / 5 := by
      norm_num [cell, Cell.descend, root, Cell.child, Cell.mediant]
    rw [mid] at h
    norm_num at h
    exact h
  · have h := log_forced [false, true] z
    rw [logFigure_shared.2] at h
    have weight : (1 : ℝ) + 1 / (((cell [false, true]).d : ℝ) *
        ((cell [false, true]).a + (cell [false, true]).b)) = 9 / 8 := by
      norm_num [cell, Cell.descend, root, Cell.child]
    rw [weight] at h
    exact h
  · have h := length_forced (unimodular [false, true]) z
    have radius : (1 : ℝ) / (2 * (((cell [false, true]).b : ℝ) * (cell [false, true]).d)) =
        1 / 12 := by
      norm_num [cell, Cell.descend, root, Cell.child]
    have centre : ((cell [false, true]).left + (cell [false, true]).right) / 2 = 5 / 12 := by
      norm_num [cell, Cell.descend, root, Cell.child, Cell.left, Cell.right]
    rw [radius, centre] at h
    exact h

end Figures

/-! The next cut of the carry receiver. -/
section Carries

open CarryCells

/-- One figure, chosen twice. A point of the unit interval passes the closed
carry test at the next cut, tick `b + d`, against every stride of a cell
exactly when its reading is the forced report on that cell in the
question-mark reading. Both hold for the mediant alone. -/
theorem passes_iff_forced (w : List Bool) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (∀ ρ : ℝ, (cell w).left ≤ ρ → ρ < (cell w).right →
        0 ≤ (((cell w).b + (cell w).d : ℕ) : ℝ) * x -
            ⌊(((cell w).b + (cell w).d : ℕ) : ℝ) * ρ⌋ ∧
          (((cell w).b + (cell w).d : ℕ) : ℝ) * x -
            ⌊(((cell w).b + (cell w).d : ℕ) : ℝ) * ρ⌋ ≤ 1) ↔
      Within (questionMark '' Set.Icc (cell w).left (cell w).right) (questionMark x)
        (1 / 2 ^ (w.length + 1)) := by
  obtain ⟨det, hb, hd⟩ := unimodular w
  have det' : ((cell w).b : ℤ) * (cell w).c - (cell w).a * (cell w).d = 1 := by
    have e : ((cell w).b : ℤ) * (cell w).c = (cell w).a * (cell w).d + 1 := by exact_mod_cast det
    linarith
  have key := CellMidpoint.mediant_passes_iff (a := (cell w).a) (b := (cell w).b)
    (c := (cell w).c) (d := (cell w).d) (by exact_mod_cast hb) (by exact_mod_cast hd) det' x
  push_cast at key
  rw [questionMark_figure w hx]
  simp only [Cell.left, Cell.right, Cell.mediant]
  push_cast
  exact key

/-- On a valid stream, at every tick from one, the forced report in the
question-mark reading on the strides that fit the counts is the reading of
the next cut. -/
theorem fits_forced {θ : ℝ} (unit : θ ∈ Set.Ico 0 1) {bit : ℕ → Bool}
    (bits : Produces θ bit) {N : ℕ} (hN : 0 < N) (z : ℝ) :
    Within (questionMark '' {ρ : ℝ | CarryCells.Fits (fun n => ⌊n * θ⌋) N ρ}) z
        (1 / 2 ^ ((read bit N).length + 1)) ↔
      z = questionMark (cell (read bit N)).mediant := by
  have set : {ρ : ℝ | CarryCells.Fits (fun n => ⌊n * θ⌋) N ρ} =
      Set.Icc (cell (read bit N)).left (cell (read bit N)).right := by
    ext ρ
    exact (candidates unit bits hN ρ).1
  rw [set, questionMark_forced]

end Carries

/-! Completed digits acting on an unknown tail. -/
section Digits

open ChangeEvaluation

private theorem action_extremes (P : Action) {T : Set ℝ} (lo : IsLeast T 0) (hi : IsGreatest T 1)
    (z : ℝ) : Within (P.apply '' T) z (weight P.duration / 2) ↔ z = P.apply (1 / 2) := by
  obtain ⟨origin, duration, reversed⟩ := P
  have plus : sign false = 1 := by simp [sign]
  have minus : sign true = -1 := by simp [sign]
  have wpos : 0 < weight duration := pow_pos (by norm_num) _
  cases reversed
  · have mono : Monotone (Action.apply ⟨origin, duration, false⟩) := by
      intro s t le
      show origin + sign false * weight duration * s ≤ origin + sign false * weight duration * t
      rw [plus]
      nlinarith
    have radius : (Action.apply ⟨origin, duration, false⟩ 1 -
        Action.apply ⟨origin, duration, false⟩ 0) / 2 = weight duration / 2 := by
      simp [Action.apply, sign]
    have centre : (Action.apply ⟨origin, duration, false⟩ 0 +
        Action.apply ⟨origin, duration, false⟩ 1) / 2 =
          Action.apply ⟨origin, duration, false⟩ (1 / 2) := by
      simp only [Action.apply, sign]
      ring
    rw [← radius, forced_report ((mono.monotoneOn T).map_isLeast lo).isGLB
      ((mono.monotoneOn T).map_isGreatest hi).isLUB, centre]
  · have anti : Antitone (Action.apply ⟨origin, duration, true⟩) := by
      intro s t le
      show origin + sign true * weight duration * t ≤ origin + sign true * weight duration * s
      rw [minus]
      nlinarith
    have radius : (Action.apply ⟨origin, duration, true⟩ 0 -
        Action.apply ⟨origin, duration, true⟩ 1) / 2 = weight duration / 2 := by
      simp [Action.apply, sign]
    have centre : (Action.apply ⟨origin, duration, true⟩ 1 +
        Action.apply ⟨origin, duration, true⟩ 0) / 2 =
          Action.apply ⟨origin, duration, true⟩ (1 / 2) := by
      simp only [Action.apply, sign]
      ring
    rw [← radius, forced_report ((anti.antitoneOn T).map_isGreatest hi).isGLB
      ((anti.antitoneOn T).map_isLeast lo).isLUB, centre]

/-- After an evaluated record acts on an unknown tail in the question-mark
coordinate, the forced report is the action at one half, and the error is
half the record's weight. -/
theorem action_forced (P : Action) (z : ℝ) :
    Within (P.apply '' Set.Icc 0 1) z (weight P.duration / 2) ↔ z = P.apply (1 / 2) :=
  action_extremes P (isLeast_Icc zero_le_one) (isGreatest_Icc zero_le_one) z

/-- The forced report of a composed record is the outer action applied to the
forced report of the inner record. -/
theorem composed_report (P R : Action) :
    (P.compose R).apply (1 / 2) = P.apply (R.apply (1 / 2)) :=
  apply_compose P R (1 / 2)

/-- Completed digits, scored in the question-mark reading. The forced report
on the values that the digits leave open is the reading of the value at the
tail one half. One half is the forced figure of the tail, so the digits carry
it to the forced figure of the value. -/
theorem fraction_forced (ds : List ℕ+) (z : ℝ) :
    Within (questionMark '' (fraction ds '' Set.Icc 0 1)) z
        (weight (ofDigits ds).duration / 2) ↔
      z = questionMark (fraction ds (1 / 2)) := by
  have unit : (0 : ℝ) ≤ 1 := zero_le_one
  have image : questionMark '' (fraction ds '' Set.Icc 0 1) =
      (ofDigits ds).apply '' (questionMark '' Set.Icc 0 1) := by
    rw [Set.image_image, Set.image_image]
    exact Set.image_congr fun x hx => conjugate ds hx
  have lo : IsLeast (questionMark '' Set.Icc 0 1) 0 := by
    have h := questionMark_monotone.map_isLeast (isLeast_Icc unit)
    rwa [questionMark_equal_children.1] at h
  have hi : IsGreatest (questionMark '' Set.Icc 0 1) 1 := by
    have h := questionMark_monotone.map_isGreatest (isGreatest_Icc unit)
    rwa [questionMark_equal_children.2.1] at h
  have half : questionMark (1 / 2) = 1 / 2 := by
    have h := questionMark_unit_fraction 1
    norm_num at h
    exact h
  rw [image, action_extremes (ofDigits ds) lo hi,
    conjugate ds (by constructor <;> norm_num), half]

private theorem fraction_mem (ds : List ℕ+) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    fraction ds x ∈ Set.Icc (0 : ℝ) 1 := by
  induction ds with
  | nil => exact hx
  | cons a ds ih =>
    have base : (1 : ℝ) ≤ a := by exact_mod_cast a.pos
    have den : 0 < (a : ℝ) + fraction ds x := by linarith [ih.1]
    exact ⟨(one_div_pos.mpr den).le, (div_le_one den).mpr (by linarith [ih.1])⟩

/-- Completed digits carry the cut of every tail cell to the cut of its value
cell. The two ends may change places. -/
theorem fraction_mediant (ds : List ℕ+) (w : List Bool) :
    (cell (encode ds w)).mediant = fraction ds (cell w).mediant := by
  have mem : ∀ v : List Bool, (cell v).mediant ∈ Set.Icc (0 : ℝ) 1 := fun v =>
    ⟨(left_mem v).1.trans (mediant_mem v).1.le, (mediant_mem v).2.le.trans (right_mem v).2⟩
  apply CarryCells.questionMark_strict.injOn (mem _) (fraction_mem ds (mem w))
  have ends := fraction_cell ds w
  dsimp only at ends
  rw [questionMark_equal_children.2.2, conjugate ds (mem w), questionMark_equal_children.2.2 w,
    ends.1, ends.2]
  cases h : (ofDigits ds).reversed
  · simp only [Bool.false_eq_true, if_false]
    rw [conjugate ds (left_mem w), conjugate ds (right_mem w)]
    simp only [Action.apply]
    ring
  · simp only [if_true]
    rw [conjugate ds (left_mem w), conjugate ds (right_mem w)]
    simp only [Action.apply]
    ring

/-- One completed digit `a`. Scored by distance, the value at the tail one
half is not the forced report. Scored in the question-mark reading, it is. -/
theorem one_digit (a : ℕ+) :
    ¬ Within (fraction [a] '' Set.Icc 0 1) (fraction [a] (1 / 2))
        (1 / (2 * (a : ℝ) * ((a : ℝ) + 1))) ∧
      Within (questionMark '' (fraction [a] '' Set.Icc 0 1))
        (questionMark (fraction [a] (1 / 2))) (weight (ofDigits [a]).duration / 2) := by
  have base : (0 : ℝ) < a := by exact_mod_cast a.pos
  have same : fraction [a] = prefixValue 1 0 a 1 := by
    funext t
    simp [fraction, prefixValue]
  refine ⟨?_, (fraction_forced [a] _).mpr rfl⟩
  rw [same, half_optimal_iff base (by linarith) (by norm_num)]
  norm_num

end Digits

end Landfall.MinimaxReading
