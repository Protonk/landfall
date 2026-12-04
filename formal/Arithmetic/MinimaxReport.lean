import Arithmetic.SuffixResidual

/-! One real number is reported for a target known only to lie in a set, and
the loss is the largest absolute error over that set. The two extremes of the
set fix the answer. The scalar statement is applied twice. On the two-mark
collision the set has two points. Under a continued-fraction prefix the same
unknown tail is scored before and after the prefix acts. -/
namespace Landfall.MinimaxReport

/-- Every target in `S` lies within `τ` of the report `z`. -/
def Within (S : Set ℝ) (z τ : ℝ) : Prop := ∀ x ∈ S, |z - x| ≤ τ

section Scalar

variable {S : Set ℝ} {A B : ℝ}

/-- The worst error of a report is its distance from the midpoint of the two
extremes plus half their separation. Neither extreme need belong to the set,
and no value between them need be attained. -/
theorem within_iff (lo : IsGLB S A) (hi : IsLUB S B) (z τ : ℝ) :
    Within S z τ ↔ |z - (A + B) / 2| + (B - A) / 2 ≤ τ := by
  constructor
  · intro h
    have a : z - τ ≤ A := lo.2 fun x hx => by linarith [(abs_le.mp (h x hx)).2]
    have b : B ≤ z + τ := hi.2 fun x hx => by linarith [(abs_le.mp (h x hx)).1]
    rcases abs_cases (z - (A + B) / 2) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> linarith
  · intro h x hx
    have a := lo.1 hx
    have b := hi.1 hx
    rw [abs_le]
    rcases abs_cases (z - (A + B) / 2) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] at h <;>
      constructor <;> linarith

/-- Some report has worst error `τ` exactly when `τ` is at least half the separation. -/
theorem attainable_iff (lo : IsGLB S A) (hi : IsLUB S B) (τ : ℝ) :
    (∃ z, Within S z τ) ↔ (B - A) / 2 ≤ τ := by
  constructor
  · rintro ⟨z, h⟩
    linarith [(within_iff lo hi z τ).mp h, abs_nonneg (z - (A + B) / 2)]
  · intro h
    exact ⟨(A + B) / 2, (within_iff lo hi _ τ).mpr (by simpa using h)⟩

/-- At the least attainable error the report is forced to be the midpoint. -/
theorem forced_report (lo : IsGLB S A) (hi : IsLUB S B) (z : ℝ) :
    Within S z ((B - A) / 2) ↔ z = (A + B) / 2 := by
  rw [within_iff lo hi]
  constructor
  · intro h
    have zero : |z - (A + B) / 2| = 0 :=
      le_antisymm (by linarith) (abs_nonneg _)
    linarith [abs_eq_zero.mp zero]
  · rintro rfl
    simp

/-- Two targets. -/
theorem pair_within_iff (x y z τ : ℝ) :
    Within {x, y} z τ ↔ |z - (x + y) / 2| + |y - x| / 2 ≤ τ := by
  have lo : IsGLB ({x, y} : Set ℝ) (min x y) := isGLB_pair
  have hi : IsLUB ({x, y} : Set ℝ) (max x y) := isLUB_pair
  rw [within_iff lo hi, min_add_max, max_sub_min_eq_abs]

/-- A half-open interval. The open end is not a target and still fixes the answer. -/
theorem Ico_within_iff {A B : ℝ} (h : A < B) (z τ : ℝ) :
    Within (Set.Ico A B) z τ ↔ |z - (A + B) / 2| + (B - A) / 2 ≤ τ :=
  within_iff (isGLB_Ico h) (isLUB_Ico h) z τ

/-- A closed interval. -/
theorem Icc_within_iff {A B : ℝ} (h : A ≤ B) (z τ : ℝ) :
    Within (Set.Icc A B) z τ ↔ |z - (A + B) / 2| + (B - A) / 2 ≤ τ :=
  within_iff (isGLB_Icc h) (isLUB_Icc h) z τ

end Scalar

/-! The two marks at depths one and `m + 1`. Each pair of marks is produced by
two runs, and the two runs ask for different corrections. -/
section TwoMarks

open Suffix SuffixResidual

/-- The corrections that one pair of marks leaves open, over every departure
offset and every address. -/
def residualTargets (m : ℕ) (z : Marks) : Set ℝ :=
  {t | ∃ (a : ℝ) (j : Address m), observe a j = z ∧ residual j = t}

/-- Exactly two runs give these marks, so exactly two corrections remain. -/
theorem residualTargets_eq {m : ℕ} (a : ℝ) (s : Tail m) :
    residualTargets m (observe a (pack false s)) =
      {residual (pack false s), residual (pack true s)} := by
  ext t
  simp only [residualTargets, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨c, j, eq, rfl⟩
    rcases (mark_fiber a c s j).mp eq with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨a, _, rfl, rfl⟩
    · exact ⟨a - 1/2, _, (mark_fiber a _ s _).mpr (Or.inr ⟨rfl, rfl⟩), rfl⟩

/-- A rule fits when its report at every pair of marks is within the tolerance
of every correction those marks leave open. -/
theorem fits_iff_within (m : ℕ) (rule : Marks → ℝ) (τ : ℝ) :
    SuffixResidual.Fits m rule τ ↔ ∀ z, Within (residualTargets m z) (rule z) τ := by
  constructor
  · rintro fit z t ⟨a, j, rfl, rfl⟩
    exact fit a j
  · intro h a j
    exact h (observe a j) (residual j) ⟨a, j, rfl, rfl⟩

/-- At one pair of marks the worst error of a correction `z` is its distance
from the midpoint of the two corrections left open plus half the gap that the
suffix fixes. -/
theorem marks_within_iff {m : ℕ} (a : ℝ) (s : Tail m) (z τ : ℝ) :
    Within (residualTargets m (observe a (pack false s))) z τ ↔
      |z - midpointRule m (observe a (pack false s))| +
        |signedGap (s.val / (2 : ℝ) ^ (m + 1))| / 2 ≤ τ := by
  rw [residualTargets_eq, pair_within_iff, paired_gap]
  simp only [midpointRule, reads_suffix]

/-- Every rule that fits, at every tolerance: at each pair of marks its report
lies within the tolerance less half the gap of the midpoint of the two
corrections. -/
theorem fits_iff_midpoint (m : ℕ) (rule : Marks → ℝ) (τ : ℝ) :
    SuffixResidual.Fits m rule τ ↔ ∀ (a : ℝ) (s : Tail m),
      |rule (observe a (pack false s)) - midpointRule m (observe a (pack false s))| +
        |signedGap (s.val / (2 : ℝ) ^ (m + 1))| / 2 ≤ τ := by
  rw [fits_iff_within]
  constructor
  · intro h a s
    exact (marks_within_iff a s _ τ).mp (h _)
  · rintro h z t ⟨a, j, rfl, rfl⟩
    obtain ⟨b, s, rfl⟩ := address_cases j
    cases b
    · exact (marks_within_iff a s _ τ).mpr (h a s) _ ⟨a, _, rfl, rfl⟩
    · rw [collision]
      exact (marks_within_iff (a + 1/2) s _ τ).mpr (h (a + 1/2) s) _ ⟨a, _, collision a s, rfl⟩

/-- At the origin marks the two corrections are zero and twice the tolerance.
The scalar statement returns the sharp bound and the forced correction. -/
theorem origin_within_iff (m : ℕ) (z τ : ℝ) :
    Within {residual (0 : Address m), residual (pack true (0 : Tail m))} z τ ↔
      |z - tolerance| + tolerance ≤ τ := by
  rw [pair_within_iff, (origin_targets m).1, (origin_targets m).2, sub_zero,
    abs_of_pos (mul_pos two_pos tolerance_pos)]
  ring_nf

/-- The two corrections differ at every suffix, because the square root of two
is irrational. No pair of marks can be answered exactly. -/
theorem targets_differ {m : ℕ} (s : Tail m) :
    residual (pack true s) ≠ residual (pack false s) := by
  intro eq
  have gap := paired_gap s
  rw [eq, sub_self] at gap
  let q : ℚ := (3/2 + s.val / 2 ^ (m + 1)) / (1 + s.val / 2 ^ (m + 1))
  have cast : ((q : ℚ) : ℝ) = (3/2 + s.val / (2 : ℝ) ^ (m + 1)) / (1 + s.val / (2 : ℝ) ^ (m + 1)) := by
    simp [q]
  have pos : (0 : ℝ) < q := by
    rw [cast]
    positivity
  have half : Real.logb 2 (q : ℝ) = 1/2 := by
    rw [cast]
    unfold signedGap at gap
    linarith
  have square : (q : ℝ) ^ 2 = 2 := by
    apply Real.logb_injOn_pos (by norm_num : (1 : ℝ) < 2) (Set.mem_Ioi.mpr (by positivity))
      (Set.mem_Ioi.mpr (by norm_num))
    rw [Real.logb_pow, half, Real.logb_self_eq_one (by norm_num)]
    norm_num
  apply irrational_sqrt_two.ne_rat q
  rw [← square, Real.sqrt_sq pos.le]

/-- With the saved parity, equal observations come from one address, so a
single correction remains and the least worst error is zero. -/
theorem parity_separates {m : ℕ} {a c : ℝ} {j k : Address m}
    (bit : keep (endpoint c) = keep (endpoint a)) (marks : observe c k = observe a j) : k = j := by
  rw [← recovers_address c k, bit, marks, recovers_address]

end TwoMarks

/-! A continued-fraction prefix acting on an unknown tail in `[0, 1]`. The
last convergent is `p/q` and the one before it is `p'/q'`. Only positive
denominators at both ends and determinant one in absolute value are used. -/
section Prefix

/-- The value of the prefix on the tail `t`. -/
noncomputable def prefixValue (p p' q q' t : ℝ) : ℝ := (p + p' * t) / (q + q' * t)

variable {p p' q q' : ℝ}

theorem denominator_pos (hq : 0 < q) (hq' : 0 < q + q') {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 < q + q' * t := by
  have split : q + q' * t = (1 - t) * q + t * (q + q') := by ring
  rw [split]
  rcases ht.1.eq_or_lt with rfl | pos
  · simpa using hq
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) hq.le) (mul_pos pos hq')

private theorem difference {t s : ℝ} (ht : q + q' * t ≠ 0) (hs : q + q' * s ≠ 0) :
    prefixValue p p' q q' t - prefixValue p p' q q' s =
      (p' * q - p * q') * (t - s) / ((q + q' * t) * (q + q' * s)) := by
  unfold prefixValue
  rw [div_sub_div _ _ ht hs]
  congr 1
  ring

/-- An error in the tail is divided by the product of the two denominators. -/
theorem transport (det : |p * q' - p' * q| = 1) {t s : ℝ} (ht : 0 < q + q' * t)
    (hs : 0 < q + q' * s) :
    |prefixValue p p' q q' t - prefixValue p p' q q' s| =
      |t - s| / ((q + q' * t) * (q + q' * s)) := by
  rw [difference ht.ne' hs.ne', abs_div, abs_mul, abs_of_pos (mul_pos ht hs),
    abs_sub_comm (p' * q), det, one_mul]

theorem representative_mem (hq : 0 < q) (hq' : 0 < q + q') :
    q / (2 * q + q') ∈ Set.Icc (0 : ℝ) 1 := by
  have h2 : 0 < 2 * q + q' := by linarith
  exact ⟨by positivity, (div_le_one h2).mpr (by linarith)⟩

/-- The tail `q / (2q + q')` is sent midway between the values at the two ends. -/
theorem value_at_representative (hq : 0 < q) (hq' : 0 < q + q') :
    prefixValue p p' q q' (q / (2 * q + q')) =
      (prefixValue p p' q q' 0 + prefixValue p p' q q' 1) / 2 := by
  have h2 : 2 * q + q' ≠ 0 := by linarith
  have den : q + q' * (q / (2 * q + q')) ≠ 0 :=
    (denominator_pos hq hq' (representative_mem hq hq')).ne'
  have hw : q / (2 * q + q') * (2 * q + q') = q := div_mul_cancel₀ q h2
  unfold prefixValue
  simp only [mul_zero, add_zero, mul_one]
  rw [div_add_div _ _ hq.ne' hq'.ne', div_div,
    div_eq_div_iff den (mul_ne_zero (mul_ne_zero hq.ne' hq'.ne') two_ne_zero)]
  linear_combination (p' * q - p * q') * hw

/-- The tail's own midpoint is sent to the mediant of the two end values. -/
theorem value_at_half : prefixValue p p' q q' (1 / 2) = (2 * p + p') / (2 * q + q') := by
  unfold prefixValue
  rw [show p + p' * (1 / 2) = (2 * p + p') / 2 by ring,
    show q + q' * (1 / 2) = (2 * q + q') / 2 by ring,
    div_div_div_cancel_right₀ (two_ne_zero) ]

private theorem ends_difference (hq : 0 < q) (hq' : 0 < q + q') :
    prefixValue p p' q q' 1 - prefixValue p p' q q' 0 = (p' * q - p * q') / (q * (q + q')) := by
  rw [difference (by simpa using hq'.ne') (by simpa using hq.ne')]
  congr 1 <;> ring

private theorem between (hq : 0 < q) (hq' : 0 < q + q') {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ (p' * q - p * q') * (prefixValue p p' q q' t - prefixValue p p' q q' 0) ∧
      0 ≤ (p' * q - p * q') * (prefixValue p p' q q' 1 - prefixValue p p' q q' t) := by
  have dt := denominator_pos hq hq' ht
  have p0 : 0 < q + q' * 0 := by simpa using hq
  have p1 : 0 < q + q' * 1 := by simpa using hq'
  rw [difference dt.ne' p0.ne', difference p1.ne' dt.ne', ← mul_div_assoc, ← mul_div_assoc]
  constructor
  · apply div_nonneg _ (mul_pos dt p0).le
    have e : (p' * q - p * q') * ((p' * q - p * q') * (t - 0)) = (p' * q - p * q') ^ 2 * t := by
      ring
    rw [e]
    exact mul_nonneg (sq_nonneg _) ht.1
  · apply div_nonneg _ (mul_pos p1 dt).le
    have e : (p' * q - p * q') * ((p' * q - p * q') * (1 - t)) =
        (p' * q - p * q') ^ 2 * (1 - t) := by ring
    rw [e]
    exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr ht.2)

/-- After the prefix, the worst error of a report over every tail. The best
report is the value at `q / (2q + q')` and its error is `1 / (2q(q + q'))`.
Either sign of the determinant is allowed. -/
theorem output_within_iff (hq : 0 < q) (hq' : 0 < q + q') (det : |p * q' - p' * q| = 1)
    (y τ : ℝ) :
    Within (prefixValue p p' q q' '' Set.Icc 0 1) y τ ↔
      |y - prefixValue p p' q q' (q / (2 * q + q'))| + 1 / (2 * q * (q + q')) ≤ τ := by
  have ends := ends_difference (p := p) (p' := p') hq hq'
  have zero_mem : prefixValue p p' q q' 0 ∈ prefixValue p p' q q' '' Set.Icc 0 1 :=
    ⟨0, by norm_num, rfl⟩
  have one_mem : prefixValue p p' q q' 1 ∈ prefixValue p p' q q' '' Set.Icc 0 1 :=
    ⟨1, by norm_num, rfl⟩
  have hq0 := hq.ne'
  have hq1 := hq'.ne'
  rw [value_at_representative hq hq']
  rcases (abs_eq (zero_le_one' ℝ)).mp det with pos | neg
  · have δ : p' * q - p * q' = -1 := by linarith
    rw [δ] at ends
    have lo : IsLeast (prefixValue p p' q q' '' Set.Icc 0 1) (prefixValue p p' q q' 1) :=
      ⟨one_mem, by
        rintro _ ⟨t, ht, rfl⟩
        have h := (between (p := p) (p' := p') hq hq' ht).2
        rw [δ] at h
        linarith⟩
    have hi : IsGreatest (prefixValue p p' q q' '' Set.Icc 0 1) (prefixValue p p' q q' 0) :=
      ⟨zero_mem, by
        rintro _ ⟨t, ht, rfl⟩
        have h := (between (p := p) (p' := p') hq hq' ht).1
        rw [δ] at h
        linarith⟩
    have half : (prefixValue p p' q q' 0 - prefixValue p p' q q' 1) / 2 =
        1 / (2 * q * (q + q')) := by
      rw [show prefixValue p p' q q' 0 - prefixValue p p' q q' 1 =
        -(prefixValue p p' q q' 1 - prefixValue p p' q q' 0) by ring, ends]
      field_simp
    rw [within_iff lo.isGLB hi.isLUB, half, add_comm (prefixValue p p' q q' 1)]
  · have δ : p' * q - p * q' = 1 := by linarith
    rw [δ] at ends
    have lo : IsLeast (prefixValue p p' q q' '' Set.Icc 0 1) (prefixValue p p' q q' 0) :=
      ⟨zero_mem, by
        rintro _ ⟨t, ht, rfl⟩
        have h := (between (p := p) (p' := p') hq hq' ht).1
        rw [δ] at h
        linarith⟩
    have hi : IsGreatest (prefixValue p p' q q' '' Set.Icc 0 1) (prefixValue p p' q q' 1) :=
      ⟨one_mem, by
        rintro _ ⟨t, ht, rfl⟩
        have h := (between (p := p) (p' := p') hq hq' ht).2
        rw [δ] at h
        linarith⟩
    have half : (prefixValue p p' q q' 1 - prefixValue p p' q q' 0) / 2 =
        1 / (2 * q * (q + q')) := by
      rw [ends]
      field_simp
    rw [within_iff lo.isGLB hi.isLUB, half]

/-- Among the tails, only `q / (2q + q')` has a value with the least worst error. -/
theorem output_representative (hq : 0 < q) (hq' : 0 < q + q') (det : |p * q' - p' * q| = 1)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Within (prefixValue p p' q q' '' Set.Icc 0 1) (prefixValue p p' q q' t)
      (1 / (2 * q * (q + q'))) ↔ t = q / (2 * q + q') := by
  rw [output_within_iff hq hq' det]
  constructor
  · intro h
    have dt := denominator_pos hq hq' ht
    have dr := denominator_pos hq hq' (representative_mem hq hq')
    have zero : |prefixValue p p' q q' t - prefixValue p p' q q' (q / (2 * q + q'))| = 0 :=
      le_antisymm (by linarith) (abs_nonneg _)
    rw [transport det dt dr, div_eq_zero_iff] at zero
    rcases zero with h0 | h0
    · exact sub_eq_zero.mp (abs_eq_zero.mp h0)
    · exact absurd h0 (mul_pos dt dr).ne'
  · rintro rfl
    simp

/-- With ordinary continued-fraction denominators, the worst error after the
prefix of the value at the tail's own midpoint. -/
theorem half_within_iff (hq : 0 < q) (hq' : 0 ≤ q') (det : |p * q' - p' * q| = 1) (τ : ℝ) :
    Within (prefixValue p p' q q' '' Set.Icc 0 1) (prefixValue p p' q q' (1 / 2)) τ ↔
      1 / (q * (2 * q + q')) ≤ τ := by
  have hs : 0 < q + q' := by linarith
  have h2 : 0 < 2 * q + q' := by linarith
  have dh := denominator_pos hq hs (t := 1 / 2) (by norm_num)
  have dr := denominator_pos hq hs (representative_mem hq hs)
  have gap : |(1 : ℝ) / 2 - q / (2 * q + q')| = q' / (2 * (2 * q + q')) := by
    rw [abs_of_nonneg]
    · field_simp
      ring
    · rw [sub_nonneg, div_le_div_iff₀ h2 two_pos]
      linarith
  have product : (q + q' * (1 / 2)) * (q + q' * (q / (2 * q + q'))) = q * (q + q') := by
    field_simp
    ring
  have sum : q' / (2 * (2 * q + q')) / (q * (q + q')) + 1 / (2 * q * (q + q')) =
      1 / (q * (2 * q + q')) := by
    field_simp
    ring
  rw [output_within_iff hq hs det, transport det dh dr, gap, product, sum]

/-- The tail's midpoint keeps its optimality through the prefix exactly when
the prefix has `q' = 0`. -/
theorem half_optimal_iff (hq : 0 < q) (hq' : 0 < q + q') (det : |p * q' - p' * q| = 1) :
    Within (prefixValue p p' q q' '' Set.Icc 0 1) (prefixValue p p' q q' (1 / 2))
      (1 / (2 * q * (q + q'))) ↔ q' = 0 := by
  have h2 : 2 * q + q' ≠ 0 := by linarith
  rw [output_representative hq hq' det (by norm_num), eq_div_iff h2]
  constructor <;> intro h <;> linarith

/-- With `0 ≤ q' ≤ q`, as for the denominators of successive convergents, the
value at the tail's midpoint has worst error at most four thirds of the
least, with equality exactly when `q' = q`. -/
theorem half_loss (hq : 0 < q) (hq' : 0 ≤ q') (le : q' ≤ q) :
    1 / (q * (2 * q + q')) ≤ 4 / 3 * (1 / (2 * q * (q + q'))) ∧
      (1 / (q * (2 * q + q')) = 4 / 3 * (1 / (2 * q * (q + q'))) ↔ q' = q) := by
  have h1 : 0 < q * (2 * q + q') := by positivity
  have h3 : 0 < 3 * q * (q + q') := by positivity
  have e : 4 / 3 * (1 / (2 * q * (q + q'))) = 2 / (3 * q * (q + q')) := by
    field_simp
    ring
  rw [e]
  constructor
  · rw [div_le_div_iff₀ h1 h3]
    nlinarith [mul_nonneg hq.le (sub_nonneg.mpr le)]
  · rw [div_eq_div_iff h1.ne' h3.ne']
    constructor
    · intro h
      have zero : q * (q' - q) = 0 := by linear_combination h
      rcases mul_eq_zero.mp zero with h0 | h0
      · exact absurd h0 hq.ne'
      · linarith
    · rintro rfl
      ring

/-- The prefix `1 / (1 + t)`. Scored on the tail, one half is best and one
third is worse. Scored after the prefix, the order reverses, and three
quarters is the only report with worst error one quarter. -/
theorem reciprocal_witness (τ : ℝ) :
    let value := fun t : ℝ => 1 / (1 + t)
    let image := value '' Set.Icc (0 : ℝ) 1
    (Within (Set.Icc 0 1) (1 / 2) τ ↔ 1 / 2 ≤ τ) ∧
      (Within (Set.Icc 0 1) (1 / 3) τ ↔ 2 / 3 ≤ τ) ∧
      value (1 / 2) = 2 / 3 ∧ (Within image (2 / 3) τ ↔ 1 / 3 ≤ τ) ∧
      value (1 / 3) = 3 / 4 ∧ (Within image (3 / 4) τ ↔ 1 / 4 ≤ τ) ∧
      ((∃ y, Within image y τ) ↔ 1 / 4 ≤ τ) ∧ ∀ y, Within image y (1 / 4) ↔ y = 3 / 4 := by
  intro value image
  have same : prefixValue 1 0 1 1 = value := by
    funext t
    simp [prefixValue, value]
  have key : ∀ y σ : ℝ, Within image y σ ↔ |y - 3 / 4| + 1 / 4 ≤ σ := by
    intro y σ
    have h := output_within_iff (p := 1) (p' := 0) (q := 1) (q' := 1) one_pos (by norm_num)
      (by norm_num) y σ
    rw [same] at h
    rw [h]
    norm_num [value]
  have tail : ∀ z σ : ℝ, Within (Set.Icc 0 1) z σ ↔ |z - 1 / 2| + 1 / 2 ≤ σ := by
    intro z σ
    rw [Icc_within_iff zero_le_one]
    norm_num
  have a1 : |(1 : ℝ) / 3 - 1 / 2| = 1 / 6 := by
    rw [abs_of_neg] <;> norm_num
  have a2 : |(2 : ℝ) / 3 - 3 / 4| = 1 / 12 := by
    rw [abs_of_neg] <;> norm_num
  refine ⟨?_, ?_, by norm_num [value], ?_, by norm_num [value], ?_, ?_, ?_⟩
  · rw [tail]
    norm_num
  · rw [tail, a1]
    constructor <;> intro h <;> linarith
  · rw [key, a2]
    constructor <;> intro h <;> linarith
  · rw [key]
    norm_num
  · constructor
    · rintro ⟨y, h⟩
      linarith [(key y τ).mp h, abs_nonneg (y - 3 / 4)]
    · intro h
      exact ⟨3 / 4, (key _ τ).mpr (by simpa using h)⟩
  · intro y
    rw [key]
    constructor
    · intro h
      have zero : |y - 3 / 4| = 0 := le_antisymm (by linarith) (abs_nonneg _)
      linarith [abs_eq_zero.mp zero]
    · rintro rfl
      norm_num

end Prefix

end Landfall.MinimaxReport
