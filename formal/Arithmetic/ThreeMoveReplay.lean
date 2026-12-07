import Arithmetic.CarryClock

/-! The counter changes direction at the private ticks. Its final reading and
the public endpoint total are in notch units. The native orbit is verifier data. -/
namespace Landfall.ThreeMoveReplay

open CarryClock

theorem two_move_deficit (a b : ℝ) : 2 * (a^2 + b^2) - (a+b)^2 = (a-b)^2 := by ring

structure Payments where
  first : ℝ
  middle : ℝ
  last : ℝ

noncomputable def Payments.total (s : Payments) := s.first + s.middle + s.last
noncomputable def Payments.alternating (s : Payments) := s.first - s.middle + s.last
noncomputable def Payments.reverseAfterFirst (s : Payments) := s.first - s.middle - s.last
noncomputable def Payments.reverseAfterSecond (s : Payments) := s.first + s.middle - s.last
def Payments.allPay (s : Payments) (p : ℝ) := s.first = p ∧ s.middle = p ∧ s.last = p

theorem alternating_record_iff (s : Payments) (p : ℝ) :
    (s.total = 3 * p ∧ s.alternating = p) ↔ (s.middle = p ∧ s.first + s.last = 2 * p) := by
  unfold Payments.total Payments.alternating
  constructor <;> rintro ⟨h, k⟩ <;> constructor <;> linarith

theorem first_reversal_iff (s : Payments) (p : ℝ) (total : s.total = 3 * p)
    (counter : s.alternating = p) : s.reverseAfterFirst = -p ↔ s.allPay p := by
  obtain ⟨middle, outer⟩ := (alternating_record_iff s p).mp ⟨total, counter⟩
  unfold Payments.reverseAfterFirst Payments.allPay
  constructor
  · intro light
    exact ⟨by linarith, middle, by linarith⟩
  · rintro ⟨a, b, c⟩
    linarith

theorem second_reversal_iff (s : Payments) (p : ℝ) (total : s.total = 3 * p)
    (counter : s.alternating = p) : s.reverseAfterSecond = p ↔ s.allPay p := by
  obtain ⟨middle, outer⟩ := (alternating_record_iff s p).mp ⟨total, counter⟩
  unfold Payments.reverseAfterSecond Payments.allPay
  constructor
  · intro light
    exact ⟨by linarith, middle, by linarith⟩
  · rintro ⟨a, b, c⟩
    linarith

local notation "m" => (3 / 2 : ℝ)
local notation "X" => orbit m

theorem rooted_GH :
    (X 6, X 7, X 8, X 9) = (729/512, 2187/2048, 6561/4096, 19683/16384) ∧
    (carry m (X 5), carry m (X 6), carry m (X 7), carry m (X 8)) = (1, 1, 0, 1) := by
  norm_num [orbit, step, carry]

/-- One whole turn pays 24 spaces. The halving is on the move *out of* n. -/
noncomputable def payment (f : ℝ → ℝ) (n : ℕ) :=
  f (X (n+1)) - f (X n) + 24 * carry m (X n)

noncomputable def payments (f : ℝ → ℝ) : Payments :=
  ⟨payment f 6, payment f 7, payment f 8⟩

/-- A fixed scale and precisely the observed marks and counter on this G–H. -/
structure Fits (f : ℝ → ℝ) : Prop where
  increasing : StrictMonoOn f (Set.Icc 1 2)
  root : f 1 = 0
  seam : f 2 = 24
  piece : f m = 14
  opening : f (X 6) = 12
  closing : f (X 9) = 6
  counter : (payments f).alternating = 14

theorem total_of_fits {f : ℝ → ℝ} (fits : Fits f) : (payments f).total = 42 := by
  have hc₆ : carry m (X 6) = 1 := by norm_num [carry, orbit, step]
  have hc₇ : carry m (X 7) = 0 := by norm_num [carry, orbit, step]
  have hc₈ : carry m (X 8) = 1 := by norm_num [carry, orbit, step]
  unfold Payments.total payments payment
  dsimp only
  rw [fits.opening, fits.closing, hc₆, hc₇, hc₈]
  push_cast
  ring

-- Join the given knots by straight segments; continue the last with slope one.
private noncomputable def interpolate (a u : ℝ) : List (ℝ × ℝ) → ℝ → ℝ
  | [], x => u + (x-a)
  | (b,v) :: rest, x =>
      if x < b then u + (v-u)/(b-a)*(x-a) else interpolate b v rest x

private def rising (a u : ℝ) : List (ℝ × ℝ) → Prop
  | [] => True
  | (b,v) :: rest => a < b ∧ u < v ∧ rising b v rest

private theorem interpolate_spec (a u : ℝ) (knots : List (ℝ × ℝ)) (ord : rising a u knots) :
    StrictMono (interpolate a u knots) ∧ interpolate a u knots a = u := by
  induction knots generalizing a u with
  | nil =>
    exact ⟨fun _ _ h => by dsimp [interpolate]; linarith, by simp [interpolate]⟩
  | cons point rest ih =>
    obtain ⟨b,v⟩ := point
    obtain ⟨hab, huv, tail⟩ := ord
    obtain ⟨mono, atB⟩ := ih b v tail
    have slope : 0 < (v-u)/(b-a) := div_pos (sub_pos.mpr huv) (sub_pos.mpr hab)
    have line : StrictMono (fun x : ℝ => u + (v-u)/(b-a)*(x-a)) :=
      fun _ _ h => add_lt_add_right (mul_lt_mul_of_pos_left (sub_lt_sub_right h a) slope) _
    have join : u + (v-u)/(b-a)*(b-a) = v := by
      rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne')]; ring
    refine ⟨?_, by simp [interpolate, hab]⟩
    intro x y xy
    by_cases hy : y < b
    · simpa only [interpolate, if_pos hy, if_pos (xy.trans hy)] using line xy
    · by_cases hx : x < b
      · simp only [interpolate, if_pos hx, if_neg hy]
        calc
          _ < u + (v-u)/(b-a)*(b-a) := line hx
          _ = interpolate b v rest b := join.trans atB.symm
          _ ≤ _ := mono.monotone (le_of_not_gt hy)
      · simpa only [interpolate, if_neg hx, if_neg hy] using mono xy

/-- h is the covered halving notch. Each admissible h gives one installed scale. -/
theorem rooted_realization (h : ℝ) (lo : 0 < h) (hi : h < 6) :
    ∃ f, Fits f ∧ f (X 7) = h ∧ f (X 8) = 14+h ∧ payments f = ⟨12+h, 14, 16-h⟩ := by
  let knots : List (ℝ × ℝ) :=
    [(2187/2048, h), (19683/16384, 6), (729/512, 12), (3/2, 14), (6561/4096, 14+h), (2, 24)]
  let f := interpolate 1 0 knots
  have ord : rising 1 0 knots := by
    norm_num [knots, rising]
    exact ⟨lo, hi, by linarith, by linarith⟩
  have strict := (interpolate_spec 1 0 knots ord).1
  have values : payments f = ⟨12+h, 14, 16-h⟩ := by
    unfold payments payment
    congr 1 <;> norm_num [f, knots, interpolate, orbit, step, carry] <;> ring
  refine ⟨f, ⟨strict.strictMonoOn _, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, values⟩
  all_goals first | (rw [values]; dsimp [Payments.alternating]; ring) |
    norm_num [f, knots, interpolate, orbit, step]

theorem possible_hidden_marks_iff (a b : ℝ) :
    (∃ f, Fits f ∧ f (X 7) = a ∧ f (X 8) = b) ↔ 0 < a ∧ a < 6 ∧ b = 14+a := by
  constructor
  · rintro ⟨f, fits, rfl, rfl⟩
    have lower : f 1 < f (X 7) := fits.increasing (by norm_num)
      (by norm_num [orbit, step]) (by norm_num [orbit, step])
    have upper : f (X 7) < f (X 9) := fits.increasing
      (by norm_num [orbit, step]) (by norm_num [orbit, step]) (by norm_num [orbit, step])
    rw [fits.root] at lower
    rw [fits.closing] at upper
    have mid := ((alternating_record_iff (payments f) 14).mp
      ⟨by norm_num; exact total_of_fits fits, fits.counter⟩).1
    change f (X 8) - f (X 7) + 24 * (carry m (X 7) : ℝ) = 14 at mid
    have silent : carry m (X 7) = 0 := by norm_num [carry, orbit, step]
    rw [silent] at mid
    exact ⟨lower, upper, by linarith⟩
  · rintro ⟨lo, hi, rfl⟩
    obtain ⟨f, fits, first, second, _⟩ := rooted_realization a lo hi
    exact ⟨f, fits, first, second⟩

theorem same_record_opposite_verdicts :
    (∃ f, Fits f ∧ payments f = ⟨14, 14, 14⟩) ∧
    (∃ f, Fits f ∧ payments f = ⟨15, 14, 13⟩) := by
  constructor
  · obtain ⟨f, fits, _, _, row⟩ := rooted_realization 2 (by norm_num) (by norm_num)
    exact ⟨f, fits, by rw [row]; norm_num⟩
  · obtain ⟨f, fits, _, _, row⟩ := rooted_realization 3 (by norm_num) (by norm_num)
    exact ⟨f, fits, by rw [row]; norm_num⟩

end Landfall.ThreeMoveReplay
