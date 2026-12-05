import Arithmetic.CarryClock

/-! What can be counted between local halving reports on the walk by 3/2? -/
namespace Landfall.SilentMoves

/-- A genuinely inert annotation runs the identity on the entire chosen state.
Erasing all such annotations preserves the state after any finite execution. -/
theorem erase_idles {S E : Type*} (advance : S → E → S) (s : S) (trace : List (Option E)) :
    trace.foldl (fun z e => e.elim z (advance z)) s =
      (trace.filterMap id).foldl advance s := by
  induction trace generalizing s with
  | nil => rfl
  | cons e rest ih => cases e <;> simp [ih]

open CarryClock

/-- Immediately after a halving the coordinate is below 3/2. From there the
next halving is either immediate or preceded by precisely one multiplication. -/
theorem until_next_halving {x : ℝ} (hx : x ∈ Set.Ico 1 (3 / 2 : ℝ)) :
    (4 / 3 ≤ x → carry (3 / 2) x = 1 ∧ step (3 / 2) x = 3 * x / 4) ∧
    (x < 4 / 3 → carry (3 / 2) x = 0 ∧ carry (3 / 2) (step (3 / 2) x) = 1 ∧
      step (3 / 2) (step (3 / 2) x) = 9 * x / 8) := by
  constructor
  · intro high
    have wraps : ¬ (3 / 2 : ℝ) * x < 2 := by linarith
    simp only [step, carry, if_neg wraps, true_and]
    ring
  · intro low
    have stays : (3 / 2 : ℝ) * x < 2 := by linarith
    have wraps : ¬ (3 / 2 : ℝ) * (3 / 2 * x) < 2 := by linarith [hx.1]
    simp only [step, carry, if_pos stays, if_neg wraps, true_and]
    ring

/-- False is an ordinary halving. True reports that the preceding actual
multiplication also halved. The list begins just after a witnessed halving. -/
def moves (reports : List Bool) : List Bool :=
  reports.flatMap (fun consecutive => if consecutive then [true] else [false, true])

theorem report_count (reports : List Bool) :
    (moves reports).length + reports.count true = 2 * reports.length := by
  induction reports with
  | nil => rfl
  | cons b rest ih =>
    cases b <;> simp [moves] at * <;> omega

/-- Starting immediately after a halving, follow the physical rule above to
the next n actual reports, preserving the final coordinate. -/
noncomputable def listen : ℕ → ℝ → List Bool × ℝ
  | 0, x => ([], x)
  | n+1, x =>
    if x < 4 / 3 then
      let (tail, y) := listen n (9 * x / 8)
      (false :: tail, y)
    else
      let (tail, y) := listen n (3 * x / 4)
      (true :: tail, y)

theorem short_return {x : ℝ} (hx : x ∈ Set.Ico (256 / 243 : ℝ) (9 / 8)) :
    listen 3 x = ([false, false, true], 243 * x / 256) := by
  have h₀ : x < 4 / 3 := by linarith [hx.2]
  have h₁ : 9 * x / 8 < 4 / 3 := by linarith [hx.2]
  have h₂ : ¬ 9 * (9 * x / 8) / 8 < 4 / 3 := by linarith [hx.1]
  simp [listen, h₀, h₁, h₂]
  ring

theorem long_return {x : ℝ} (hx : x ∈ Set.Ico 1 (256 / 243 : ℝ)) :
    listen 4 x = ([false, false, false, true], 2187 * x / 2048) := by
  have h₀ : x < 4 / 3 := by linarith [hx.2]
  have h₁ : 9 * x / 8 < 4 / 3 := by linarith [hx.2]
  have h₂ : 9 * (9 * x / 8) / 8 < 4 / 3 := by linarith [hx.2]
  have h₃ : ¬ 9 * (9 * (9 * x / 8) / 8) / 8 < 4 / 3 := by linarith [hx.1]
  simp [listen, h₀, h₁, h₂, h₃]
  ring

/-- Both endpoints were tagged. Even if the receiver only gets the number
of halvings between them, a narrow multiplicative interval isolates a power. -/
def Fits (k d : ℕ) : Prop :=
  (2 : ℝ) ^ k < 9 / 8 * (3 / 2 : ℝ) ^ d ∧
  (3 / 2 : ℝ) ^ d < 9 / 8 * (2 : ℝ) ^ k

theorem fits_of_band {x y unit : ℝ} (hx : x ∈ Set.Ico unit (unit * (9 / 8)))
    (hy : y ∈ Set.Ico unit (unit * (9 / 8))) (pos : 0 < unit) {k d : ℕ}
    (transport : x * (3 / 2 : ℝ) ^ d = y * 2 ^ k) : Fits k d := by
  have xPos : 0 < x := pos.trans_le hx.1
  have xy : x < 9 / 8 * y := by linarith [hx.2, hy.1]
  have yx : y < 9 / 8 * x := by linarith [hy.2, hx.1]
  constructor
  · apply lt_of_mul_lt_mul_left (a := x) _ xPos.le
    calc
      x * 2 ^ k < (9 / 8 * y) * 2 ^ k := mul_lt_mul_of_pos_right xy (by positivity)
      _ = x * (9 / 8 * (3 / 2 : ℝ) ^ d) := by linear_combination -(9 / 8) * transport
  · apply lt_of_mul_lt_mul_left (a := x) _ xPos.le
    calc
      x * (3 / 2 : ℝ) ^ d = y * 2 ^ k := transport
      _ < (9 / 8 * x) * 2 ^ k := mul_lt_mul_of_pos_right yx (by positivity)
      _ = x * (9 / 8 * 2 ^ k) := by ring

private theorem ordered_counts {k d e : ℕ} (first : Fits k d) (second : Fits k e) :
    ¬ d < e := by
  intro smaller
  have growth : (3 / 2 : ℝ) ^ (d + 1) ≤ (3 / 2 : ℝ) ^ e :=
    pow_le_pow_right₀ (by norm_num) smaller
  rw [pow_succ] at growth
  linarith [first.1, second.2, (show 0 < (3 / 2 : ℝ) ^ d by positivity)]

theorem unique_count {k d e : ℕ} (first : Fits k d) (second : Fits k e) : d = e := by
  have left := ordered_counts first second
  have right := ordered_counts second first
  omega

/-- With the one-bit promise at each tagged gate, one unit of lifted advance
per gate interval fails already on the first two different return types. -/
theorem unequal_gate_advances {u v w : ℝ}
    (hu : u ∈ Set.Ico 0 (1/2)) (hv : v ∈ Set.Ico 0 (1/2)) (hw : w ∈ Set.Ico 0 (1/2)) :
    v - u + 3 < 7/2 ∧ 7/2 < w - v + 4 := by
  constructor <;> linarith [hu.1, hv.1, hv.2, hw.1]

theorem twentieth_gate {u v : ℝ} (hu : u ∈ Set.Ico 0 (1/2)) (hv : v ∈ Set.Ico 0 (1/2)) :
    v - u + 69 < 118 * (4825 / 8192) := by linarith [hu.1, hv.2]

/-- A fixed advance A per consecutive halving and B per ordinary halving
decomposes into drift per multiplication and an affine change of native phase. -/
theorem weighted_returns {A B θ d k Δt Δq : ℝ} (native : Δt = d * θ - k)
    (paid : Δq + k = (2*k - d) * A + (d - k) * B) :
    Δq = (B - A + (2*A - B - 1)*θ)*d + (1 - 2*A + B)*Δt := by
  rw [native]
  linear_combination paid

/-- A competing phase for an observer who reads one point bit at each
halving and has no specified mark at an absolute origin. -/
theorem competing_point_word {t : ℝ} (ht : t ∈ Set.Ico 0 1) :
    ⌊2 * (1/4 + t/2)⌋ = ⌊2 * t⌋ := by
  by_cases low : t < 1/2
  · have placed : ⌊2 * (1/4 + t/2)⌋ = 0 := Int.floor_eq_zero_iff.mpr
      ⟨by linarith [ht.1], by linarith⟩
    exact placed.trans (Int.floor_eq_zero_iff.mpr ⟨by linarith [ht.1], by linarith⟩).symm
  · have placed : ⌊2 * (1/4 + t/2)⌋ = 1 := Int.floor_eq_iff.mpr
      ⟨by push_cast; linarith, by push_cast; linarith [ht.2]⟩
    have native : ⌊2 * t⌋ = 1 := Int.floor_eq_iff.mpr
      ⟨by push_cast; linarith, by push_cast; linarith [ht.2]⟩
    exact placed.trans native.symm

end Landfall.SilentMoves
