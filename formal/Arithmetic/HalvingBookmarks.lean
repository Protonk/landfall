import Arithmetic.Bookmarks.Enclosures
import Arithmetic.Bookmarks.HalvingGap
import Arithmetic.HalvingVisits

/-! Verification on the rooted walk. Ticks and native coordinates in this
module generate the public reports and specify the answer for the referee. -/
namespace Landfall.HalvingBookmarks

open CarryClock BookmarkReceiver MovePassage Filter

local notation "m" => (3 / 2 : ℝ)
local notation "M" => (3 / 2 : ℚ)
local notation "X" => orbit m
local notation "L" => Real.logb 2

private theorem cast_multiplier : (M : ℝ) = m := by norm_num

/-- Verifier's exact coordinates on the rooted walk. -/
def rootAt : ℕ → ℚ
  | 0 => 1
  | n + 1 =>
    let y := M * rootAt n
    if y < 2 then y else y / 2

theorem rootAt_cast (n : ℕ) : (rootAt n : ℝ) = X n := by
  induction n with
  | zero => simp [rootAt]
  | succ n ih =>
    rw [orbit_succ, step, ← ih]
    by_cases h : M * rootAt n < 2
    · have h' : m * (rootAt n : ℝ) < 2 := by rw [← cast_multiplier]; exact_mod_cast h
      simp [rootAt, h, h']
    · have h' : ¬ m * (rootAt n : ℝ) < 2 := by rw [← cast_multiplier]; exact_mod_cast h
      simp [rootAt, h, h']

private theorem root_mem (n : ℕ) : rootAt n ∈ Set.Ico 1 2 := by
  have mem := orbit_mem (by norm_num : m ∈ Set.Ico 1 2) n
  rw [← rootAt_cast] at mem
  exact ⟨by exact_mod_cast mem.1, by exact_mod_cast mem.2⟩

/-- Physical move n produced a witnessed halving at its arrival n+1. -/
def Halves (n : ℕ) : Prop := 2 ≤ M * rootAt n
instance (n : ℕ) : Decidable (Halves n) := inferInstanceAs (Decidable (_ ≤ _))

private theorem carry_eq (n : ℕ) : carry m (X n) = if Halves n then 1 else 0 := by
  rw [carry, ← rootAt_cast]
  by_cases h : Halves n
  · have h' : 2 ≤ m * (rootAt n : ℝ) := by rw [← cast_multiplier]; exact_mod_cast h
    simp [h, h'.not_gt]
  · have h' : m * (rootAt n : ℝ) < 2 := by rw [← cast_multiplier]; exact_mod_cast (lt_of_not_ge h : M * rootAt n < 2)
    simp [h, h']

private theorem endpoint_mem {n : ℕ} (h : Halves n) : rootAt (n + 1) ∈ Set.Ico 1 M := by
  refine ⟨(root_mem _).1, ?_⟩
  rw [rootAt, if_neg (not_lt.mpr h)]
  linarith [(root_mem n).2]

/-- Referee's tag at a witnessed opening. -/
def report (n : ℕ) : Tag := if Halves (n + 1) then .G else .H

private theorem step_report {n : ℕ} (half : Halves n) :
    Halves (n + (report n).moves) ∧ HalvingGap n (report n) ∧
    rootAt (n + (report n).moves + 1) = factor (report n) * rootAt (n + 1) := by
  have now : carry m (X n) = 1 := by simp [carry_eq, half]
  by_cases g : Halves (n + 1)
  · simp only [report, if_pos g, Tag.moves, factor]
    refine ⟨g, ⟨now, by simp only [carry_eq, if_pos g]⟩, ?_⟩
    rw [rootAt, if_neg (not_lt.mpr g)]
    ring
  · have stay : M * rootAt (n + 1) < 2 := lt_of_not_ge g
    have mid : rootAt (n + 2) = M * rootAt (n + 1) := if_pos stay
    have last : Halves (n + 2) := by
      unfold Halves
      rw [mid]
      linarith [(root_mem (n + 1)).1]
    simp only [report, if_neg g, Tag.moves, factor]
    refine ⟨last, ⟨now, by simp only [carry_eq, if_neg g], by simp only [carry_eq, if_pos last]⟩, ?_⟩
    rw [rootAt, if_neg (not_lt.mpr last), mid]
    ring

/-- Any tag satisfying the public return rule agrees with the referee's tag. -/
theorem report_of_gap {n : ℕ} {tag : Tag} (gap : HalvingGap n tag) : report n = tag := by
  cases tag with
  | G =>
    apply if_pos
    by_contra no
    have yes := gap.2
    simp only [carry_eq, if_neg no, Nat.zero_ne_one] at yes
  | H =>
    apply if_neg
    intro yes
    have silent := gap.2.1
    simp only [carry_eq, if_pos yes, Nat.one_ne_zero] at silent

/-- Index on the referee's walk after i complete public reports from first. -/
def moveAt (first : ℕ) : ℕ → ℕ
  | 0 => first
  | i + 1 => moveAt first i + (report (moveAt first i)).moves

def endpoint (first i : ℕ) : ℚ := rootAt (moveAt first i + 1)

private theorem witnessed {first : ℕ} (h : Halves first) (i : ℕ) : Halves (moveAt first i) := by
  induction i with
  | zero => exact h
  | succ i ih => exact (step_report ih).1

/-- Native mark immediately after the i-th report, counting the opening as zero. -/
theorem endpoint_band {first : ℕ} (h : Halves first) (i : ℕ) :
    endpoint first i ∈ Set.Ico 1 M :=
  endpoint_mem (witnessed h i)

theorem public_report {first : ℕ} (h : Halves first) (i : ℕ) :
    HalvingGap (moveAt first i) (report (moveAt first i)) ∧
    endpoint first (i + 1) = factor (report (moveAt first i)) * endpoint first i :=
  (step_report (witnessed h i)).2

/-- Each complete report adds one whole turn to the count at the opening. -/
theorem turns_at_report {first : ℕ} (h : Halves first) (i : ℕ) :
    turns m (moveAt first i + 1) = turns m (first + 1) + i := by
  induction i with
  | zero => simp [moveAt]
  | succ i ih =>
    have gap := (public_report h i).1
    rw [moveAt]
    cases eq : report (moveAt first i) with
    | G =>
      rw [eq] at gap
      rw [Tag.moves, turns_succ, gap.2, ih, Nat.add_assoc]
    | H =>
      rw [eq] at gap
      change turns m ((moveAt first i + 1 + 1) + 1) = _
      rw [turns_succ, gap.2.2, turns_succ m (moveAt first i + 1), gap.2.1, Nat.add_zero, ih, Nat.add_assoc]

private theorem count_strict {n k : ℕ} (lt : n < k) (h : Halves k) :
    turns m (n + 1) < turns m (k + 1) := by
  have mono : Monotone (turns m) := monotone_nat_of_le_succ fun j => by
    rw [turns_succ]; omega
  have le := mono (show n + 1 ≤ k by omega)
  rw [turns_succ m k, carry_eq, if_pos h]
  omega

private theorem count_unique {n k : ℕ} (hn : Halves n) (hk : Halves k)
    (eq : turns m (n + 1) = turns m (k + 1)) : n = k := by
  rcases lt_trichotomy n k with lt | he | gt
  · exact ((count_strict lt hk).ne eq).elim
  · exact he
  · exact ((count_strict gt hn).ne eq.symm).elim

/-- Every later physical halving can serve as the second bookmark. -/
theorem later_bookmark {first later : ℕ} (h : Halves first) (h' : Halves later) (lt : first < later) :
    ∃ j > 0, moveAt first j = later := by
  have inc := count_strict lt h'
  let j := turns m (later + 1) - turns m (first + 1)
  refine ⟨j, Nat.sub_pos_of_lt inc, count_unique (witnessed h j) h' ?_⟩
  rw [turns_at_report h]
  exact Nat.add_sub_of_le inc.le

private theorem stride_irr : Irrational (L m) := by
  simpa only [cast_multiplier] using rational_factor (q := 3 / 2) (by norm_num) (by norm_num)

private theorem visit {first : ℕ} (h : Halves first) {u v : ℚ}
    (lo : 1 ≤ u) (lt : u < v) (hi : v ≤ M) :
    ∃ i, endpoint first i ∈ Set.Ioo u v := by
  have start : 0 < turns m (first + 1) := by rw [turns_succ, carry_eq, if_pos h]; omega
  obtain ⟨n, j, half, count, inside⟩ := HalvingVisits.spaced_openings_dense
    (by norm_num : m ∈ Set.Ioo 1 2) stride_irr (first := turns m (first + 1)) (d := 1) start
    (by decide) (a := (u : ℝ)) (b := (v : ℝ)) (by exact_mod_cast lo)
    (by exact_mod_cast lt) (by rw [← cast_multiplier]; exact_mod_cast hi)
  have hn : Halves n := by
    by_contra no
    simp [carry_eq, no] at half
  have eq : moveAt first j = n :=
    count_unique (witnessed h j) hn (by rw [turns_at_report h]; simpa only [one_mul] using count.symm)
  rw [← rootAt_cast, ← eq] at inside
  exact ⟨j, by exact_mod_cast inside.1, by exact_mod_cast inside.2⟩

/-- The receiver started afresh at the first bookmark, fed precisely i tags. -/
def openingAt (first : ℕ) : ℕ → Opening
  | 0 => start
  | i + 1 => (openingAt first i).hear (report (moveAt first i))

/-- The multiplier tracks the current endpoint. Both bounds refer to the first one. -/
theorem opening_spec {first : ℕ} (h : Halves first) (i : ℕ) :
    let s := openingAt first i
    let x := endpoint first 0
    0 < s.a ∧ s.a * x = endpoint first i ∧ s.lo ≤ x ∧ x < s.hi ∧
      1 / s.a ≤ s.lo ∧ s.hi ≤ M / s.a := by
  let x := endpoint first 0
  have firstMem := endpoint_band h 0
  induction i with
  | zero =>
    simpa [openingAt, start, endpoint, moveAt] using firstMem
  | succ i ih =>
    obtain ⟨pos, coord, lo, hi, _, _⟩ := ih
    let tag := report (moveAt first i)
    let a := (openingAt first i).a * factor tag
    have fpos : 0 < factor tag := by cases tag <;> norm_num [factor]
    have apos : 0 < a := mul_pos pos fpos
    have next : a * x = endpoint first (i + 1) := by
      rw [(public_report h i).2, ← coord]
      dsimp [a, tag, x]
      ring
    have mem := endpoint_band h (i + 1)
    rw [← next, mul_comm a x] at mem
    exact ⟨apos, next, max_le lo ((div_le_iff₀ apos).mpr mem.1),
      lt_min hi ((lt_div_iff₀ apos).mpr mem.2), le_max_right _ _, min_le_right _ _⟩

private theorem half_lt_scale {first : ℕ} (h : Halves first) (i : ℕ) :
    1 / 2 < (openingAt first i).a := by
  obtain ⟨pos, coord, _⟩ := opening_spec h i
  have hx : endpoint first 0 < 2 := (endpoint_band h 0).2.trans (by norm_num)
  have hy : 1 ≤ endpoint first i := (endpoint_band h i).1
  nlinarith [mul_lt_mul_of_pos_left hx pos]

/-- Post-halving visits near each edge constrain opposite sides of the same
unknown opening. Both constraints survive every intervening report. -/
theorem opening_width_tendsto {first : ℕ} (h : Halves first) :
    Tendsto (fun i => (openingAt first i).hi - (openingAt first i).lo) atTop (nhds 0) := by
  have lower : Monotone (fun i => (openingAt first i).lo) :=
    monotone_nat_of_le_succ fun _ => le_max_left _ _
  have upper : Antitone (fun i => (openingAt first i).hi) :=
    antitone_nat_of_succ_le fun _ => min_le_left _ _
  apply tendsto_order.mpr
  constructor
  · intro e he
    apply Eventually.of_forall
    intro i
    obtain ⟨_, _, lo, hi, _⟩ := opening_spec h i
    exact he.trans (sub_pos.mpr (lo.trans_lt hi))
  · intro e he
    let d : ℚ := min (e / 4) (1 / 4)
    have dp : 0 < d := lt_min (by positivity) (by norm_num)
    have small : d ≤ 1 / 4 := min_le_right _ _
    have de : d ≤ e / 4 := min_le_left _ _
    obtain ⟨i, nearOne⟩ := visit h (u := 1) (v := 1 + d) le_rfl (by linarith) (by linarith)
    obtain ⟨j, nearTop⟩ := visit h (u := M - d) (v := M) (by linarith) (by linarith) le_rfl
    obtain ⟨pi, ci, _, _, li, _⟩ := opening_spec h i
    obtain ⟨pj, cj, _, _, _, uj⟩ := opening_spec h j
    have bottom : endpoint first 0 - e / 2 < 1 / (openingAt first i).a := by
      apply (lt_div_iff₀ pi).mpr
      nlinarith [nearOne.2, mul_lt_mul_of_pos_right (half_lt_scale h i) he]
    have top : M / (openingAt first j).a < endpoint first 0 + e / 2 := by
      apply (div_lt_iff₀ pj).mpr
      nlinarith [nearTop.1, mul_lt_mul_of_pos_right (half_lt_scale h j) he]
    refine eventually_atTop.mpr ⟨max i j, fun n hn => ?_⟩
    have l := lower ((le_max_left i j).trans hn)
    have u := upper ((le_max_right i j).trans hn)
    change (openingAt first i).lo ≤ (openingAt first n).lo at l
    change (openingAt first n).hi ≤ (openingAt first j).hi at u
    linarith

/-- Execute the frozen pair through k more reports after bookmark j. -/
def pairAt (first j : ℕ) : ℕ → Pair
  | 0 => bookmark (openingAt first j)
  | k + 1 => (pairAt first j k).hear (report (moveAt first (j + k)))

theorem pair_record (first j k : ℕ) :
    let b := (openingAt first j).a
    pairAt first j k = ⟨openingAt first (j + k), b, logCell (orderedRatio b) (8 + k)⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pairAt, ih]
    rfl

/-- Distinct ticks have distinct native coordinates on this rooted walk. -/
theorem distinct_positions {n k : ℕ} (lt : n < k) : rootAt n ≠ rootAt k := by
  intro eq
  have orbitEq : X n = X k := by simpa only [rootAt_cast] using congrArg (fun z : ℚ => (z : ℝ)) eq
  have bin : m ∈ Set.Ico 1 2 := by norm_num
  have same := congrArg L orbitEq
  rw [log_orbit bin, log_orbit bin] at same
  apply stride_irr.ne_rat (((turns m k : ℚ) - turns m n) / ((k : ℚ) - n))
  push_cast
  rw [eq_div_iff (sub_ne_zero.mpr (by exact_mod_cast lt.ne' : (k : ℝ) ≠ n))]
  linarith

/-- A nonempty span of reports has a nonunit ratio, strictly inside the log binade in increasing order. -/
theorem bookmarked_ratio {first j : ℕ} (h : Halves first) (hj : 0 < j) :
    let b := (openingAt first j).a
    b ≠ 1 ∧ orderedRatio b ∈ Set.Ioo 1 2 := by
  let b := (openingAt first j).a
  obtain ⟨pos, coord, _⟩ := opening_spec h j
  have inc : StrictMono (moveAt first) := by
    apply strictMono_nat_of_lt_succ
    intro i
    rw [moveAt]
    cases report (moveAt first i) <;> simp [Tag.moves]
  have distinct : endpoint first 0 ≠ endpoint first j :=
    distinct_positions (Nat.succ_lt_succ (inc hj))
  have ne : b ≠ 1 := by
    intro same
    exact distinct (by simpa only [show (openingAt first j).a = 1 from same, one_mul] using coord)
  have small : b < 2 := by
    have one : 1 ≤ endpoint first 0 := (endpoint_mem h).1
    have top : endpoint first j < 2 := (root_mem _).2
    nlinarith [mul_le_mul_of_nonneg_left one pos.le, show b = (openingAt first j).a from rfl]
  have invSmall : b⁻¹ < 2 := by
    rw [← one_div, div_lt_iff₀ pos]
    linarith [show 1 / 2 < b from half_lt_scale h j]
  refine ⟨ne, ?_, max_lt small invSmall⟩
  rcases lt_or_gt_of_ne ne with lt | gt
  · exact lt_max_of_lt_right ((one_lt_inv₀ pos).mpr lt)
  · exact lt_max_of_lt_left gt

/-- Every pair of distinct bookmarked endpoints has a rational native span
and a rational ordered ratio in (1,2), whose binary logarithm is irrational. -/
theorem no_tie {first j : ℕ} (h : Halves first) (hj : 0 < j) :
    let b := (openingAt first j).a
    Irrational (L (orderedRatio b : ℝ)) ∧
      L (orderedRatio b : ℝ) ≠ ((|b - 1| * endpoint first 0 : ℚ) : ℝ) := by
  have inside := (bookmarked_ratio h hj).2
  have irr := rational_factor inside.1 inside.2
  exact ⟨irr, irr.ne_rat _⟩

/-- Every definite output is correct at the finite prefix that produced it. -/
theorem verdict_sound {first j : ℕ} (h : Halves first) (hj : 0 < j) (k : ℕ) :
    match (pairAt first j k).verdict with
    | .first => correction (endpoint first j) < correction (endpoint first 0)
    | .second => correction (endpoint first 0) < correction (endpoint first j)
    | .undecided => True := by
  let b := (openingAt first j).a
  let x := endpoint first 0
  let s := openingAt first (j + k)
  let c := logCell (orderedRatio b) (8 + k)
  obtain ⟨ne, inside⟩ := bookmarked_ratio h hj
  obtain ⟨bpos, coord, _⟩ := opening_spec h j
  obtain ⟨_, _, lo, hi, _⟩ := opening_spec h (j + k)
  obtain ⟨_, logLo, logHi, _⟩ := logCell_spec ⟨inside.1.le, inside.2⟩ (8 + k)
  have scale : 0 < |b - 1| := abs_pos.mpr (sub_ne_zero.mpr ne)
  have diff := signed_difference (x := x) (b := b) (zero_lt_one.trans_le (endpoint_mem h).1) bpos
  rw [show b * x = endpoint first j from coord] at diff
  rw [pair_record, Pair.verdict]
  change (match (if |b - 1| * s.hi ≤ c.lo then (if b < 1 then Verdict.first else .second) else
    if c.hi ≤ |b - 1| * s.lo then (if b < 1 then .second else .first) else .undecided) with
    | .first => _ | .second => _ | .undecided => _)
  by_cases sep : |b - 1| * s.hi ≤ c.lo
  · rw [if_pos sep]
    have lt : |b - 1| * x < c.lo := (mul_lt_mul_of_pos_left hi scale).trans_le sep
    have sign := (show ((|b - 1| * x : ℚ) : ℝ) < (c.lo : ℝ) by exact_mod_cast lt).trans_le logLo
    by_cases side : b < 1 <;> simp only [side, if_true, if_false] at diff ⊢ <;> linarith
  · rw [if_neg sep]
    by_cases sep' : c.hi ≤ |b - 1| * s.lo
    · rw [if_pos sep']
      have le : c.hi ≤ |b - 1| * x := sep'.trans (mul_le_mul_of_nonneg_left lo scale.le)
      have sign := logHi.trans_le (show (c.hi : ℝ) ≤ ((|b - 1| * x : ℚ) : ℝ) by exact_mod_cast le)
      by_cases side : b < 1 <;> simp only [side, if_true, if_false] at diff ⊢ <;> linarith
    · rw [if_neg sep']
      trivial

private theorem overlap_bound {x y a b c d : ℝ} (ax : a ≤ x) (xb : x ≤ b)
    (cy : c ≤ y) (yd : y ≤ d) (cb : c < b) (ad : a < d) :
    |y - x| ≤ (b - a) + (d - c) := abs_le.mpr ⟨by linarith, by linarith⟩

/-- On any distinct pair, this receiver decides after finitely many public
reports and gives a definite answer at every sufficiently late prefix. -/
theorem verdict_eventually {first j : ℕ} (h : Halves first) (hj : 0 < j) :
    ∃ N, ∀ k ≥ N, (pairAt first j k).verdict ≠ .undecided := by
  let b := (openingAt first j).a
  let scale := |b - 1|
  let r := orderedRatio b
  let x := endpoint first 0
  let width (k : ℕ) := scale * ((openingAt first (j + k)).hi - (openingAt first (j + k)).lo) +
    (1 / 2 : ℚ) ^ (8 + k)
  have shift (j : ℕ) : Tendsto (fun k : ℕ => j + k) atTop atTop := by
    simpa only [Nat.add_comm j] using tendsto_add_atTop_nat j
  have powLim := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℚ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℚ) < 1)
  have lim : Tendsto width atTop (nhds 0) := by
    simpa only [width, Function.comp_def, mul_zero, add_zero] using
      ((tendsto_const_nhds (x := scale)).mul ((opening_width_tendsto h).comp (shift j))).add
        (powLim.comp (shift 8))
  have gap : 0 < |L (r : ℝ) - ((scale * x : ℚ) : ℝ)| := abs_pos.mpr (sub_ne_zero.mpr (no_tie h hj).2)
  obtain ⟨e, ep, small⟩ := exists_rat_btwn gap
  have ep' : 0 < e := by exact_mod_cast ep
  obtain ⟨N, narrow⟩ := eventually_atTop.mp (lim.eventually_lt_const ep')
  refine ⟨N, fun k hk pending => ?_⟩
  let s := openingAt first (j + k)
  let c := logCell r (8 + k)
  obtain ⟨_, _, lo, hi, _⟩ := opening_spec h (j + k)
  have inside := (bookmarked_ratio h hj).2
  obtain ⟨_, logLo, logHi, logWidth⟩ := logCell_spec ⟨inside.1.le, inside.2⟩ (8 + k)
  rw [pair_record, Pair.undecided_iff] at pending
  change c.lo < scale * s.hi ∧ scale * s.lo < c.hi at pending
  have scale0 : 0 ≤ scale := abs_nonneg _
  have low : scale * s.lo ≤ scale * x := mul_le_mul_of_nonneg_left lo scale0
  have high : scale * x ≤ scale * s.hi := mul_le_mul_of_nonneg_left hi.le scale0
  have bound := overlap_bound (by exact_mod_cast low : ((scale * s.lo : ℚ) : ℝ) ≤ ((scale * x : ℚ) : ℝ))
    (by exact_mod_cast high : ((scale * x : ℚ) : ℝ) ≤ ((scale * s.hi : ℚ) : ℝ))
    logLo logHi.le (by exact_mod_cast pending.1) (by exact_mod_cast pending.2)
  have w : width k = (scale * s.hi - scale * s.lo) + (c.hi - c.lo) := by
    change scale * (s.hi - s.lo) + (1 / 2 : ℚ) ^ (8 + k) = _
    rw [← logWidth, mul_sub]
  have short := narrow k hk
  rw [w] at short
  exact (not_lt_of_ge bound) (lt_trans (by exact_mod_cast short) small)

/-- Starting with any two physical halving occurrences, the eventual answer
identifies which of those two has the strictly larger correction. -/
theorem compare_bookmarks {first later : ℕ} (h : Halves first) (hl : Halves later) (lt : first < later) :
    ∃ j > 0, moveAt first j = later ∧ ∃ N, ∀ k ≥ N,
      ((pairAt first j k).verdict = .first ∧ correction (rootAt (later + 1)) < correction (rootAt (first + 1))) ∨
      ((pairAt first j k).verdict = .second ∧ correction (rootAt (first + 1)) < correction (rootAt (later + 1))) := by
  obtain ⟨j, hj, eq⟩ := later_bookmark h hl lt
  obtain ⟨N, decided⟩ := verdict_eventually h hj
  refine ⟨j, hj, eq, N, fun k hk => ?_⟩
  have sound := verdict_sound h hj k
  cases v : (pairAt first j k).verdict with
  | undecided => exact (decided k hk v).elim
  | first => exact Or.inl ⟨rfl, by simpa only [v, endpoint, eq, moveAt] using sound⟩
  | second => exact Or.inr ⟨rfl, by simpa only [v, endpoint, eq, moveAt] using sound⟩

end Landfall.HalvingBookmarks
