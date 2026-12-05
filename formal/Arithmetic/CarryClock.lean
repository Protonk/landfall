import Arithmetic.ClockIdentification
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-! Eve multiplies a coordinate on one binade by a fixed factor and halves it
when it leaves. The halving is observable without a clock. A reading whose
phase advances equally at every tick is compared with the count of halvings.
No logarithm is supplied to the scorer. -/
namespace Landfall.CarryClock

open Finset

local notation "L" => Real.logb 2

/-- Multiply by `m` and halve on leaving the binade. -/
noncomputable def step (m x : ℝ) : ℝ := if m * x < 2 then m * x else m * x / 2

/-- The halving, counted as one whole turn. -/
noncomputable def carry (m x : ℝ) : ℕ := if m * x < 2 then 0 else 1

/-- Eve's positions from the root. -/
noncomputable def orbit (m : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => step m (orbit m n)

/-- Whole turns completed after `n` ticks. -/
noncomputable def turns (m : ℝ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => turns m n + carry m (orbit m n)

@[simp] theorem orbit_zero (m : ℝ) : orbit m 0 = 1 := rfl
@[simp] theorem orbit_succ (m : ℝ) (n : ℕ) : orbit m (n + 1) = step m (orbit m n) := rfl
@[simp] theorem turns_zero (m : ℝ) : turns m 0 = 0 := rfl
@[simp] theorem turns_succ (m : ℝ) (n : ℕ) :
    turns m (n + 1) = turns m n + carry m (orbit m n) := rfl

theorem step_mem {m x : ℝ} (hm : m ∈ Set.Ico 1 2) (hx : x ∈ Set.Ico 1 2) :
    step m x ∈ Set.Ico 1 2 := by
  have below := mul_lt_mul_of_pos_right hm.2 (zero_lt_one.trans_le hx.1)
  unfold step
  split_ifs with h
  · exact ⟨one_le_mul_of_one_le_of_one_le hm.1 hx.1, h⟩
  · constructor <;> linarith [hx.2]

theorem orbit_mem {m : ℝ} (hm : m ∈ Set.Ico 1 2) (n : ℕ) : orbit m n ∈ Set.Ico 1 2 := by
  induction n with
  | zero => norm_num
  | succ n ih => exact step_mem hm ih

theorem step_carry (m x : ℝ) : step m x * 2 ^ carry m x = m * x := by
  unfold step carry
  split_ifs <;> ring

/-- The position and the turn count are computed by multiplying, comparing
with two and halving. Together they recover the power. -/
theorem orbit_pow (m : ℝ) (n : ℕ) : orbit m n * 2 ^ turns m n = m ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [orbit_succ, turns_succ, pow_add, pow_succ, ← ih]
    linear_combination (2 ^ turns m n) * step_carry m (orbit m n)

theorem log_mem {x : ℝ} (hx : x ∈ Set.Ico 1 2) : L x ∈ Set.Ico 0 1 := by
  refine ⟨Real.logb_nonneg (by norm_num) hx.1, ?_⟩
  have h := Real.logb_lt_logb (b := 2) (by norm_num) (zero_lt_one.trans_le hx.1) hx.2
  rwa [Real.logb_self_eq_one (by norm_num)] at h

theorem log_orbit {m : ℝ} (hm : m ∈ Set.Ico 1 2) (n : ℕ) :
    L (orbit m n) = n * L m - turns m n := by
  have pos : orbit m n ≠ 0 := (zero_lt_one.trans_le (orbit_mem hm n).1).ne'
  have h := congrArg L (orbit_pow m n)
  rw [Real.logb_mul pos (by positivity), Real.logb_pow, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num)] at h
  linarith

/-- The turn count is the integer part of the logarithmic advance. The count
itself comes from the walk. -/
theorem turns_floor {m : ℝ} (hm : m ∈ Set.Ico 1 2) (n : ℕ) :
    ⌊(n : ℝ) * L m⌋ = turns m n := by
  have h := log_mem (orbit_mem hm n)
  rw [log_orbit hm] at h
  rw [Int.floor_eq_iff]
  push_cast
  constructor <;> linarith [h.1, h.2]

/-- Exact powers decide a turn count. -/
theorem turns_eq {m : ℝ} (hm : m ∈ Set.Ico 1 2) {n c : ℕ}
    (lo : (2 : ℝ) ^ c ≤ m ^ n) (hi : m ^ n < 2 ^ (c + 1)) : turns m n = c := by
  have mem := orbit_mem hm n
  have pw := orbit_pow m n
  have two : (0 : ℝ) < 2 ^ turns m n := by positivity
  have below := le_mul_of_one_le_left two.le mem.1
  have above := mul_lt_mul_of_pos_right mem.2 two
  have a : (2 : ℝ) ^ turns m n < 2 ^ (c + 1) := by linarith
  have b : (2 : ℝ) ^ c < 2 ^ (turns m n + 1) := by rw [pow_succ]; linarith
  have a' := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp a
  have b' := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp b
  omega

/-- Phase advance of the reading `f` over one tick, with the halving counted
as a whole turn. -/
noncomputable def stride (f : ℝ → ℝ) (m x : ℝ) : ℝ := f (step m x) - f x + carry m x

/-- The strides telescope to the change in reading plus the clock-free halving count. -/
theorem sum_stride (f : ℝ → ℝ) (m : ℝ) (n : ℕ) :
    ∑ k ∈ range n, stride f m (orbit m k) = f (orbit m n) - f 1 + turns m n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, stride, orbit_succ, turns_succ]
    push_cast
    ring

/-- On the logarithmic clock every stride is the same. -/
theorem log_stride {m x : ℝ} (hm : m ∈ Set.Ico 1 2) (hx : x ∈ Set.Ico 1 2) :
    stride L m x = L m := by
  have m0 : m ≠ 0 := (zero_lt_one.trans_le hm.1).ne'
  have x0 : x ≠ 0 := (zero_lt_one.trans_le hx.1).ne'
  unfold stride step carry
  split_ifs
  · rw [Real.logb_mul m0 x0]
    push_cast
    ring
  · rw [Real.logb_div (mul_ne_zero m0 x0) (by norm_num), Real.logb_mul m0 x0,
      Real.logb_self_eq_one (by norm_num)]
    push_cast
    ring

theorem spread (g : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ range n, (n * g k - ∑ j ∈ range n, g j) ^ 2 =
      n * (n * ∑ k ∈ range n, g k ^ 2 - (∑ k ∈ range n, g k) ^ 2) := by
  simp only [sub_sq, mul_pow, sum_add_distrib, sum_sub_distrib, sum_const, card_range,
    nsmul_eq_mul, ← mul_sum, ← sum_mul]
  ring

/-- The timed inequality for arcs traversed at successive ticks. The square of
the total advance is at most the number of ticks times the sum of squared arcs. -/
theorem energy (g : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ range n, g k) ^ 2 ≤ n * ∑ k ∈ range n, g k ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have nonneg : 0 ≤ ∑ k ∈ range n, (n * g k - ∑ j ∈ range n, g j) ^ 2 :=
    sum_nonneg (fun _ _ => sq_nonneg _)
  rw [spread] at nonneg
  have h : (n : ℝ) * 0 ≤ n * (n * ∑ k ∈ range n, g k ^ 2 - (∑ k ∈ range n, g k) ^ 2) := by
    simpa using nonneg
  linarith [le_of_mul_le_mul_left h pos]

/-- Equality holds exactly when all the arcs are equal. -/
theorem energy_eq_iff (g : ℕ → ℝ) {n : ℕ} (hn : 0 < n) :
    (∑ k ∈ range n, g k) ^ 2 = n * ∑ k ∈ range n, g k ^ 2 ↔
      ∀ k < n, g k = (∑ j ∈ range n, g j) / n := by
  have n0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have id := spread g n
  constructor
  · intro eq k hk
    rw [eq, sub_self, mul_zero] at id
    have zero := (sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).mp id k (mem_range.mpr hk)
    rw [eq_div_iff n0]
    linarith [pow_eq_zero_iff (two_ne_zero) |>.mp zero]
  · intro equal
    have zero : ∑ k ∈ range n, (n * g k - ∑ j ∈ range n, g j) ^ 2 = 0 := by
      apply sum_eq_zero
      intro k hk
      rw [equal k (mem_range.mp hk), mul_div_cancel₀ _ n0, sub_self]
      norm_num
    rw [zero] at id
    have := (mul_eq_zero.mp id.symm).resolve_left n0
    linarith

/-- Two rates whose multiples stay within one turn of each other are equal. -/
theorem rate_unique {θ ρ : ℝ} (close : ∀ n : ℕ, |n * ρ - n * θ| ≤ 1) : ρ = θ := by
  by_contra ne
  have pos : 0 < |ρ - θ| := abs_pos.mpr (sub_ne_zero.mpr ne)
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / |ρ - θ|)
  have h := close n
  rw [← mul_sub, abs_mul, Nat.abs_cast] at h
  rw [div_lt_iff₀ pos] at hn
  linarith

/-- A reading rooted at one whose lifted values on the binade stay within one turn. -/
def Rooted (f : ℝ → ℝ) : Prop := f 1 = 0 ∧ ∀ x ∈ Set.Ico (1 : ℝ) 2, f x ∈ Set.Icc (0 : ℝ) 1

/-- The logarithm is such a reading and passes at every tick of every walk. -/
theorem log_passes {m : ℝ} (hm : m ∈ Set.Ico 1 2) :
    Rooted L ∧ ∀ k, stride L m (orbit m k) = L m :=
  ⟨⟨Real.logb_one, fun _ hx => ⟨(log_mem hx).1, (log_mem hx).2.le⟩⟩,
    fun k => log_stride hm (orbit_mem hm k)⟩

/-- For every rooted reading the counted turns bound the squared strides from
below. The bound uses the halvings and no value of the reading. -/
theorem counted_bound {f : ℝ → ℝ} {m : ℝ} (hm : m ∈ Set.Ico 1 2) (hf : Rooted f) (n : ℕ) :
    (turns m n : ℝ) ^ 2 ≤ n * ∑ k ∈ range n, stride f m (orbit m k) ^ 2 := by
  have h := energy (fun k => stride f m (orbit m k)) n
  rw [sum_stride, hf.1] at h
  have a := (hf.2 _ (orbit_mem hm n)).1
  have t : (0 : ℝ) ≤ turns m n := Nat.cast_nonneg _
  nlinarith [mul_nonneg a t, sq_nonneg (f (orbit m n))]

/-- On the logarithmic clock the same quantity is the square of the advance. -/
theorem log_energy {m : ℝ} (hm : m ∈ Set.Ico 1 2) (n : ℕ) :
    (n : ℝ) * ∑ k ∈ range n, stride L m (orbit m k) ^ 2 = (n * L m) ^ 2 := by
  rw [sum_congr rfl (fun k _ => by rw [log_stride hm (orbit_mem hm k)]), sum_const,
    card_range, nsmul_eq_mul]
  ring

/-- Equal strides through the first `N` ticks fix each reading from the turn
count, bracket the stride, and make the error grow linearly. -/
theorem window {f : ℝ → ℝ} {m ρ : ℝ} {N : ℕ} (hm : m ∈ Set.Ico 1 2) (hf : Rooted f)
    (equal : ∀ k < N, stride f m (orbit m k) = ρ) {n : ℕ} (hn : n ≤ N) :
    f (orbit m n) = n * ρ - turns m n ∧
      (turns m n : ℝ) ≤ n * ρ ∧ n * ρ ≤ turns m n + 1 ∧
      f (orbit m n) - L (orbit m n) = n * (ρ - L m) := by
  have total : f (orbit m n) = n * ρ - turns m n := by
    have h := sum_stride f m n
    rw [sum_congr rfl (fun k hk => equal k ((mem_range.mp hk).trans_le hn)), sum_const,
      card_range, nsmul_eq_mul, hf.1] at h
    linarith
  have a := hf.2 _ (orbit_mem hm n)
  rw [total] at a
  refine ⟨total, by linarith [a.1], by linarith [a.2], ?_⟩
  rw [total, log_orbit hm n]
  ring

/-- Equal strides at every tick force the stride to be the logarithm of the
factor and the reading to be logarithmic at each position Eve visits. The
reading need not be monotone or continuous. -/
theorem equal_strides {f : ℝ → ℝ} {m ρ : ℝ} (hm : m ∈ Set.Ico 1 2) (hf : Rooted f)
    (equal : ∀ k, stride f m (orbit m k) = ρ) :
    ρ = L m ∧ ∀ n, f (orbit m n) = L (orbit m n) := by
  have all : ∀ n, _ := fun n => window hm hf (fun k _ => equal k) (le_refl n)
  have rate : ρ = L m := by
    apply rate_unique
    intro n
    have a := all n
    have b := log_mem (orbit_mem hm n)
    rw [log_orbit hm n] at b
    rw [abs_le]
    constructor <;> linarith [a.2.1, a.2.2.1, b.1, b.2]
  refine ⟨rate, fun n => ?_⟩
  have h := (all n).2.2.2
  rw [rate, sub_self, mul_zero] at h
  linarith

/-- A marker advanced by a constant figure other than the logarithm leaves
Eve's turn at some finite tick. -/
theorem wrong_figure_exposed {m ρ : ℝ} (hm : m ∈ Set.Ico 1 2) (wrong : ρ ≠ L m) :
    ∃ n : ℕ, ¬ ((n : ℝ) * ρ - turns m n ∈ Set.Icc (0 : ℝ) 1) := by
  by_contra none
  push Not at none
  apply wrong
  apply rate_unique
  intro n
  have a := none n
  have b := log_mem (orbit_mem hm n)
  rw [log_orbit hm n] at b
  rw [abs_le]
  constructor <;> linarith [a.1, a.2, b.1, b.2]

/-- Every rational factor strictly inside the binade has an irrational logarithm. -/
theorem rational_factor {q : ℚ} (h1 : 1 < q) (h2 : q < 2) : Irrational (L (q : ℝ)) := by
  rintro ⟨r, hr⟩
  have qpos : (0 : ℝ) < q := by exact_mod_cast zero_lt_one.trans h1
  have hpos : (0 : ℝ) < (r : ℝ) := hr ▸ Real.logb_pos (by norm_num) (by exact_mod_cast h1)
  have hnum : 0 ≤ r.num := (Rat.num_pos.mpr (Rat.cast_pos.mp hpos)).le
  have hcast : (r.num.natAbs : ℝ) = (r.num : ℝ) := by
    simpa only [Int.cast_natCast] using
      congrArg (fun z : ℤ => (z : ℝ)) (Int.natAbs_of_nonneg hnum)
  have hexp : L (q : ℝ) * (r.den : ℝ) = (r.num.natAbs : ℝ) := by
    rw [← hr, Rat.cast_def, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr r.den_nz), hcast]
  have hpow : (q : ℝ) ^ r.den = (2 : ℝ) ^ r.num.natAbs := calc
    _ = ((2 : ℝ) ^ L (q : ℝ)) ^ r.den := by
      rw [Real.rpow_logb (by norm_num) (by norm_num) qpos]
    _ = _ := by
      rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2), hexp, Real.rpow_natCast]
  have hq : q ^ r.den = ((2 ^ r.num.natAbs : ℕ) : ℚ) := by exact_mod_cast hpow
  have den := congrArg Rat.den hq
  rw [Rat.den_pow, Rat.den_natCast] at den
  have one : q.den = 1 := by
    rcases Nat.pow_eq_one.mp den with h | h
    · exact h
    · exact absurd h r.den_nz
  have int : ((q.num : ℤ) : ℚ) = q := (Rat.den_eq_one_iff q).mp one
  rw [← int] at h1 h2
  have a : 1 < q.num := by exact_mod_cast h1
  have b : q.num < 2 := by exact_mod_cast h2
  omega

/-- On the phase circle the halving count disappears. -/
theorem orbit_phase {m : ℝ} (hm : m ∈ Set.Ico 1 2) (n : ℕ) :
    (L (orbit m n) : AddCircle (1 : ℝ)) = n • (L m : AddCircle (1 : ℝ)) := by
  have whole : ((turns m n : ℝ) : AddCircle (1 : ℝ)) = 0 :=
    (AddCircle.coe_eq_zero_iff _).2 ⟨turns m n, by simp⟩
  rw [log_orbit hm, AddCircle.coe_sub, whole, sub_zero, ← nsmul_eq_mul, AddCircle.coe_nsmul]

/-- The forward multiples of an irrational stride are dense on the phase circle. -/
theorem dense_multiples {θ : ℝ} (irr : Irrational θ) :
    DenseRange (fun k : ℕ => k • (θ : AddCircle (1 : ℝ))) := by
  rw [← denseRange_zsmul_iff_nsmul, AddCircle.denseRange_zsmul_coe_iff]
  simpa using irr

/-- With an irrational logarithm the positions enter every phase interval. -/
theorem dense_orbit {m : ℝ} (hm : m ∈ Set.Ico 1 2) (irr : Irrational (L m))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ n : ℕ, L (orbit m n) ∈ Set.Ioo a b := by
  have opn : IsOpen ((↑) '' Set.Ioo a b : Set (AddCircle (1 : ℝ))) :=
    QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  obtain ⟨n, z, hz, eq⟩ := (dense_multiples irr).exists_mem_open opn
    ((Set.nonempty_Ioo.mpr hab).image _)
  rw [← orbit_phase hm n] at eq
  have zmem : z ∈ Set.Ico 0 (0 + (1 : ℝ)) :=
    ⟨ha.trans hz.1.le, by simpa using hz.2.trans_le hb⟩
  have pmem : L (orbit m n) ∈ Set.Ico 0 (0 + (1 : ℝ)) := by
    simpa using log_mem (orbit_mem hm n)
  have same := (AddCircle.coe_eq_coe_iff_of_mem_Ico zmem pmem).mp eq
  exact ⟨n, same ▸ hz⟩

/-- A monotone reading that is logarithmic at Eve's positions is logarithmic
on the whole binade. -/
theorem monotone_reading {f : ℝ → ℝ} {m : ℝ} (hm : m ∈ Set.Ico 1 2) (irr : Irrational (L m))
    (mono : MonotoneOn f (Set.Ico 1 2)) (visited : ∀ n, f (orbit m n) = L (orbit m n)) :
    Set.EqOn f L (Set.Ico 1 2) := by
  intro x hx
  rcases hx.1.eq_or_lt with rfl | above
  · simpa using visited 0
  have lx := log_mem hx
  have pos : 0 < L x := Real.logb_pos (by norm_num) above
  have x0 : 0 < x := zero_lt_one.trans above
  apply le_antisymm
  · by_contra h
    push Not at h
    obtain ⟨n, hn⟩ := dense_orbit hm irr pos.le (lt_min h lx.2) (min_le_right _ _)
    have mem := orbit_mem hm n
    have lt := (Real.logb_lt_logb_iff (by norm_num) x0 (zero_lt_one.trans_le mem.1)).mp hn.1
    have le := mono hx mem lt.le
    rw [visited n] at le
    linarith [hn.2, min_le_left (f x) 1]
  · by_contra h
    push Not at h
    obtain ⟨n, hn⟩ := dense_orbit hm irr (le_max_right (f x) 0) (max_lt h pos) lx.2.le
    have mem := orbit_mem hm n
    have lt := (Real.logb_lt_logb_iff (by norm_num) (zero_lt_one.trans_le mem.1) x0).mp hn.2
    have le := mono mem hx lt.le
    rw [visited n] at le
    linarith [hn.1, le_max_left (f x) 0]

/-- Equal strides along one walk with an irrational logarithm identify a
monotone rooted reading on the binade. -/
theorem clock_identified {f : ℝ → ℝ} {m ρ : ℝ} (hm : m ∈ Set.Ico 1 2)
    (irr : Irrational (L m)) (hf : Rooted f) (mono : MonotoneOn f (Set.Ico 1 2))
    (equal : ∀ k, stride f m (orbit m k) = ρ) : Set.EqOn f L (Set.Ico 1 2) :=
  monotone_reading hm irr mono (equal_strides hm hf equal).2

/-- Any rational figure strictly inside the binade may drive the walk. -/
theorem any_rational_figure {f : ℝ → ℝ} {q : ℚ} {ρ : ℝ} (h1 : 1 < q) (h2 : q < 2)
    (hf : Rooted f) (mono : MonotoneOn f (Set.Ico 1 2))
    (equal : ∀ k, stride f (q : ℝ) (orbit (q : ℝ) k) = ρ) : Set.EqOn f L (Set.Ico 1 2) :=
  clock_identified ⟨by exact_mod_cast h1.le, by exact_mod_cast h2⟩ (rational_factor h1 h2)
    hf mono equal

/-! The first two ticks of the walk by three halves. -/

theorem first_strides (f : ℝ → ℝ) :
    stride f (3/2) (orbit (3/2) 0) = f (3/2) - f 1 ∧
      stride f (3/2) (orbit (3/2) 1) = f (9/8) - f (3/2) + 1 := by
  norm_num [stride, step, carry]

/-- Two copies of the piece from the root to three halves must make one turn
and the piece from the root to nine eighths. -/
theorem two_ticks {f : ℝ → ℝ} (root : f 1 = 0)
    (equal : stride f (3/2) (orbit (3/2) 0) = stride f (3/2) (orbit (3/2) 1)) :
    2 * f (3/2) = 1 + f (9/8) := by
  rw [(first_strides f).1, (first_strides f).2, root] at equal
  linarith

theorem affine_unequal :
    stride (fun x => x - 1) (3/2) (orbit (3/2) 0) = 1/2 ∧
      stride (fun x => x - 1) (3/2) (orbit (3/2) 1) = 5/8 := by
  norm_num [stride, step, carry]

theorem log_nine_eighths : L (9/8) = 2 * L (3/2) - 1 := by
  have h : (9/8 : ℝ) = (3/2) ^ 2 / 2 := by norm_num
  rw [h, Real.logb_div (by norm_num) (by norm_num), Real.logb_pow,
    Real.logb_self_eq_one (by norm_num)]
  norm_num

/-- The reflected clock is a quarter turn out at the second tick. -/
theorem reflected_unequal :
    stride ClockIdentification.reflected (3/2) (orbit (3/2) 1) -
      stride ClockIdentification.reflected (3/2) (orbit (3/2) 0) = 1/4 := by
  rw [(first_strides _).1, (first_strides _).2]
  simp only [ClockIdentification.reflected, Real.logb_one, log_nine_eighths]
  ring

/-- A reading that interpolates linearly from the root to three halves passes
the second tick only with the value four sevenths there. The logarithm is
irrational, so the chord through the logarithmic vertex fails. -/
theorem chord_unequal {f : ℝ → ℝ} (root : f 1 = 0) (chord : f (9/8) = f (3/2) / 4)
    (vertex : f (3/2) = L (3/2)) :
    stride f (3/2) (orbit (3/2) 0) ≠ stride f (3/2) (orbit (3/2) 1) := by
  intro equal
  have h := two_ticks root equal
  rw [chord, vertex] at h
  have irr := rational_factor (q := 3/2) (by norm_num) (by norm_num)
  apply irr.ne_rat (4/7)
  push_cast
  linarith

/-- Twelve equal strides bracket the stride between the two classical
approximations of the fifth. -/
theorem twelve_ticks {f : ℝ → ℝ} {ρ : ℝ} (hf : Rooted f)
    (equal : ∀ k < 12, stride f (3/2) (orbit (3/2) k) = ρ) : 7/12 ≤ ρ ∧ ρ ≤ 3/5 := by
  have hm : (3/2 : ℝ) ∈ Set.Ico 1 2 := by norm_num
  have t5 : turns (3/2) 5 = 2 := turns_eq hm (by norm_num) (by norm_num)
  have t12 : turns (3/2) 12 = 7 := turns_eq hm (by norm_num) (by norm_num)
  have a := (window hm hf equal (show 5 ≤ 12 by norm_num)).2.2.1
  have b := (window hm hf equal (le_refl 12)).2.1
  rw [t5] at a
  rw [t12] at b
  constructor <;> norm_num at a b ⊢ <;> linarith

/-- The figure seven twelfths is exposed at tick fifty-three. -/
theorem seven_twelfths_fails :
    turns (3/2) 53 = 31 ∧ ¬ (((53 : ℕ) : ℝ) * (7/12) - turns (3/2) 53 ∈ Set.Icc (0 : ℝ) 1) := by
  have hm : (3/2 : ℝ) ∈ Set.Ico 1 2 := by norm_num
  have t : turns (3/2) 53 = 31 := turns_eq hm (by norm_num) (by norm_num)
  refine ⟨t, ?_⟩
  rw [t]
  norm_num

/-! The machine's own address marks give the other answer. -/

/-- Equal phases on the dyadic marks of every depth force the affine reading. -/
theorem dyadic_marks_force_affine {f : ℝ → ℝ} (mono : MonotoneOn f (Set.Icc 1 2))
    (equal : ∀ n j : ℕ, j ≤ 2 ^ n → f (1 + j / 2 ^ n) = j / 2 ^ n) :
    Set.EqOn f (fun x => x - 1) (Set.Icc 1 2) := by
  intro x hx
  rcases hx.2.eq_or_lt with rfl | below
  · have h := equal 0 1 (by norm_num)
    norm_num at h ⊢
    exact h
  have near : ∀ n : ℕ, |f x - (x - 1)| ≤ 1 / 2 ^ n := by
    intro n
    have pow : (0 : ℝ) < 2 ^ n := by positivity
    have nonneg : 0 ≤ (x - 1) * 2 ^ n := mul_nonneg (by linarith [hx.1]) pow.le
    set j := ⌊(x - 1) * 2 ^ n⌋₊ with hj
    have lo : (j : ℝ) ≤ (x - 1) * 2 ^ n := Nat.floor_le nonneg
    have hi : (x - 1) * 2 ^ n < j + 1 := Nat.lt_floor_add_one _
    have bound : j + 1 ≤ 2 ^ n := by
      have : (j : ℝ) < 2 ^ n := by nlinarith
      have : j < 2 ^ n := by exact_mod_cast this
      omega
    have lo' : (j : ℝ) / 2 ^ n ≤ x - 1 := by
      rw [div_le_iff₀ pow]
      exact lo
    have hi' : x - 1 ≤ ((j : ℝ) + 1) / 2 ^ n := by
      rw [le_div_iff₀ pow]
      exact hi.le
    have left : 1 + (j : ℝ) / 2 ^ n ≤ x := by linarith
    have right : x ≤ 1 + ((j + 1 : ℕ) : ℝ) / 2 ^ n := by
      push_cast
      linarith
    have m1 : (1 : ℝ) + (j : ℝ) / 2 ^ n ∈ Set.Icc (1 : ℝ) 2 :=
      ⟨by linarith [div_nonneg (Nat.cast_nonneg j) pow.le], by linarith [hx.2]⟩
    have m2 : (1 : ℝ) + ((j + 1 : ℕ) : ℝ) / 2 ^ n ∈ Set.Icc (1 : ℝ) 2 := by
      refine ⟨by linarith [hx.1], ?_⟩
      have : ((j + 1 : ℕ) : ℝ) / 2 ^ n ≤ 1 := by
        rw [div_le_one pow]
        exact_mod_cast bound
      linarith
    have a := mono m1 hx left
    have b := mono hx m2 right
    rw [equal n j (by omega)] at a
    rw [equal n (j + 1) bound] at b
    push_cast at b
    have width : ((j : ℝ) + 1) / 2 ^ n - j / 2 ^ n = 1 / 2 ^ n := by ring
    rw [abs_le]
    constructor <;> linarith
  by_contra ne
  have pos : 0 < |f x - (x - 1)| := abs_pos.mpr (sub_ne_zero.mpr ne)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one pos (by norm_num : (1 / 2 : ℝ) < 1)
  have h := near n
  rw [one_div, ← inv_pow, ← one_div] at h
  linarith

/-! An algebraic relation closes the walk. Without one a finite machine
must bring together two tick counts that the carries tell apart. -/

/-- A relation between powers of the factor and of two returns every position
after the same number of ticks and turns. -/
theorem relation_closes {m : ℝ} (hm : m ∈ Set.Ico 1 2) {q p : ℕ} (rel : m ^ q = 2 ^ p)
    (n : ℕ) : orbit m (n + q) = orbit m n ∧ turns m (n + q) = turns m n + p := by
  have lam : (q : ℝ) * L m = p := by
    have h := congrArg L rel
    rwa [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h
  have t : turns m (n + q) = turns m n + p := by
    have h := turns_floor hm (n + q)
    have e : ((n + q : ℕ) : ℝ) * L m = (n : ℝ) * L m + (p : ℕ) := by
      push_cast
      linarith
    rw [e, Int.floor_add_natCast, turns_floor hm n] at h
    exact_mod_cast h.symm
  refine ⟨?_, t⟩
  apply Real.logb_injOn_pos (by norm_num : (1 : ℝ) < 2)
  · exact Set.mem_Ioi.mpr (zero_lt_one.trans_le (orbit_mem hm (n + q)).1)
  · exact Set.mem_Ioi.mpr (zero_lt_one.trans_le (orbit_mem hm n).1)
  rw [log_orbit hm, log_orbit hm, t]
  push_cast
  linarith

/-- Without a relation Eve never stands on the root again. -/
theorem never_returns {m : ℝ} (hm : m ∈ Set.Ico 1 2) (irr : Irrational (L m)) {n : ℕ}
    (hn : 0 < n) : orbit m n ≠ 1 := by
  intro back
  have h := log_orbit hm n
  rw [back, Real.logb_one] at h
  apply irr.ne_rat ((turns m n : ℚ) / n)
  have n0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  push_cast
  rw [eq_div_iff n0]
  linarith

theorem turns_add (m : ℝ) (a q : ℕ) :
    turns m (a + q) = turns m a + ∑ t ∈ range q, carry m (orbit m (a + t)) := by
  induction q with
  | zero => simp
  | succ q ih => rw [← add_assoc, turns_succ, ih, sum_range_succ, add_assoc]

/-- Carries that repeat from some tick would make the logarithm rational. -/
theorem periodic_carries {m : ℝ} (hm : m ∈ Set.Ico 1 2) {i q : ℕ} (hq : 0 < q)
    (periodic : ∀ t, carry m (orbit m (i + q + t)) = carry m (orbit m (i + t))) :
    ¬ Irrational (L m) := by
  set P := ∑ t ∈ range q, carry m (orbit m (i + t)) with hP
  have shift : ∀ s t, carry m (orbit m (i + s * q + t)) = carry m (orbit m (i + t)) := by
    intro s
    induction s with
    | zero => intro t; simp
    | succ s ih =>
      intro t
      have e : i + (s + 1) * q + t = i + q + (s * q + t) := by ring
      rw [e, periodic, ← add_assoc]
      exact ih t
  have lin : ∀ s, turns m (i + s * q) = turns m i + s * P := by
    intro s
    induction s with
    | zero => simp
    | succ s ih =>
      have e : i + (s + 1) * q = i + s * q + q := by ring
      rw [e, turns_add, ih, sum_congr rfl (fun t _ => shift s t)]
      ring
  have rate : (q : ℝ) * L m = P := by
    apply rate_unique
    intro s
    have a := log_mem (orbit_mem hm (i + s * q))
    have b := log_mem (orbit_mem hm i)
    rw [log_orbit hm, lin s] at a
    rw [log_orbit hm] at b
    push_cast at a
    rw [abs_le]
    constructor <;> linarith [a.1, a.2, b.1, b.2]
  intro irr
  apply irr.ne_rat ((P : ℚ) / q)
  have q0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  push_cast
  rw [eq_div_iff q0]
  linarith

/-- A machine with finitely many states that advances once per tick reaches
one state after two different tick counts. The carries required after them
differ at some later tick. -/
theorem finite_machine_merges {σ : Type} [Finite σ] (next : σ → σ) (start : σ) {m : ℝ}
    (hm : m ∈ Set.Ico 1 2) (irr : Irrational (L m)) :
    ∃ i j, i < j ∧ next^[i] start = next^[j] start ∧
      ∃ t, carry m (orbit m (i + t)) ≠ carry m (orbit m (j + t)) := by
  obtain ⟨a, b, ne, eq⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => next^[k] start)
  wlog lt : a < b generalizing a b
  · exact this b a ne.symm eq.symm (lt_of_le_of_ne (not_lt.mp lt) ne.symm)
  refine ⟨a, b, lt, eq, ?_⟩
  by_contra none
  push Not at none
  obtain ⟨q, hq, rfl⟩ : ∃ q, 0 < q ∧ b = a + q := ⟨b - a, by omega, by omega⟩
  exact periodic_carries hm hq (fun t => (none t).symm) irr

end Landfall.CarryClock
