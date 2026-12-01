import Arithmetic.SixBit
import Mathlib.Data.Complex.Basic

namespace Landfall.TwoOrders

open SixBit (Address bits target Uniform)

inductive Order where
  | forward
  | oddFirst
  deriving DecidableEq

/-- Change the order of observation on one address. The target stays indexed by that address. -/
def input : Order → Address → List Bool
  | .forward, j => bits j
  | .oddFirst, j =>
    let bit (i : Fin 6) := (bits j).get i
    [bit 0, bit 2, bit 4, bit 1, bit 3, bit 5]

private theorem input_length (o : Order) (j : Address) : (input o j).length = 6 := by
  cases o <;> rfl

/-- The source chooses between the two addresses by a fair coin. -/
def draw (a b : Address) (coin : Bool) : Address := if coin then b else a

def P := draw 0 53
def Q := draw 5 48

def mean {α K : Type*} [Field K] (source : Bool → α) (f : α → K) : K :=
  (f (source false) + f (source true)) / 2

/-- The state is the residue after the strict prefix. The bit is the one about to enter. -/
def edge (o : Order) (j : Address) (i : Fin 6) : Fin 3 × Bool :=
  let xs := input o j
  (Reader.stateAfter Reader.modThree 0 0 (xs.take i.val),
   xs[i.val]'(by simpa only [xs, input_length] using i.isLt))

def observations (o : Order) (source : Bool → Address) (i : Fin 6) :=
  [edge o (source false) i, edge o (source true) i]

/-- Each list has two atoms of mass 1/2, including multiplicity at a repeated edge. -/
theorem layer_law (o : Order) : ∀ i, (observations o P i).Perm (observations o Q i) := by
  cases o <;> decide

noncomputable def score (o : Order) (w : Reader.Charge (Fin 3)) (j : Address) : ℝ :=
  Reader.run Reader.modThree w 0 0 (input o j)

private theorem score_eq_sum (o : Order) (w : Reader.Charge (Fin 3)) (j : Address) :
    score o w j = ∑ i : Fin 6, w i (edge o j i).1 (edge o j i).2 := by
  cases o <;> simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty] <;> rfl

private theorem mean_score_of_layers (o : Order) (a b : Bool → Address)
    (balanced : ∀ i, (observations o a i).Perm (observations o b i)) (w : Reader.Charge (Fin 3)) :
    mean a (score o w) = mean b (score o w) := by
  unfold mean
  simp only [score_eq_sum, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simpa [observations] using
    ((balanced i).map (fun e => w i e.1 e.2)).sum_eq

theorem score_mean (o : Order) (w : Reader.Charge (Fin 3)) :
    mean P (score o w) = mean Q (score o w) :=
  mean_score_of_layers o P Q (layer_law o) w

theorem summed_mean (u v : Reader.Charge (Fin 3)) :
    mean P (fun j => score .forward u j + score .oddFirst v j) =
      mean Q (fun j => score .forward u j + score .oddFirst v j) := by
  have hf := score_mean .forward u
  have ho := score_mean .oddFirst v
  unfold mean at *
  linarith

theorem target_mean_gap :
    mean Q target - mean P target = Real.logb 2 (161 / 156) / 2 ∧
    0 < Real.logb 2 (161 / 156) := by
  have gap := SixBit.target_gap (p := [5, 48]) (q := [0, 53]) (ratio := 161 / 156)
    (by decide +kernel) (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Rat.cast_div, Rat.cast_ofNat] at gap
  constructor
  · change (target 5 + target 48) / 2 - (target 0 + target 53) / 2 = _
    linarith
  · exact Real.logb_pos (by norm_num) (by norm_num)

theorem summed_error_lower_bound (u v : Reader.Charge (Fin 3)) {τ : ℝ}
    (fit : Uniform (fun j => score .forward u j + score .oddFirst v j) τ) :
    Real.logb 2 (161 / 156) / 4 ≤ τ := by
  let s := fun j => score .forward u j + score .oddFirst v j
  have equal := summed_mean u v
  change (s 0 + s 53) / 2 = (s 5 + s 48) / 2 at equal
  have gap := target_mean_gap.1
  change (target 5 + target 48) / 2 - (target 0 + target 53) / 2 = _ at gap
  have bounds (j : Address) : -τ ≤ s j - target j ∧ s j - target j ≤ τ := abs_le.mp (fit j)
  linarith only [equal, gap, (bounds 5).1, (bounds 48).1, (bounds 0).2, (bounds 53).2]

theorem original_forward (w : Reader.Charge (Fin 3)) :
    score .forward w 0 + score .forward w 63 = score .forward w 15 + score .forward w 48 := by
  have eq := mean_score_of_layers .forward (draw 0 63) (draw 15 48) (by decide) w
  simpa [mean, draw] using eq

theorem original_odd_counterexample : ∃ w : Reader.Charge (Fin 3),
    score .oddFirst w 0 + score .oddFirst w 63 = 1 ∧
    score .oddFirst w 15 + score .oddFirst w 48 = 0 := by
  let w : Reader.Charge (Fin 3) := fun i s b => if (i, s, b) = (1, 0, false) then 1 else 0
  refine ⟨w, ?_⟩
  simp [score, input, Reader.run, Reader.modThree, w]
  change (1 + 0 : ℝ) = 1 ∧ (0 + 0 : ℝ) = 0
  norm_num

/-- Address positions one and six, most significant first. In both reading orders these
bits arrive on ticks one and six. -/
def firstBit (j : Address) := j.val.testBit 5
def sixthBit (j : Address) := j.val.testBit 0
def event (j : Address) := firstBit j == sixthBit j
def markedBit (lastPort : Bool) := if lastPort then sixthBit else firstBit

/-- On tick one store the incoming bit. On tick six replace it with the verdict. -/
def verdictStep (i : ℕ) (saved b : Bool) : Bool :=
  if i = 0 then b else if i = 5 then saved == b else saved

def verdict (o : Order) (j : Address) : Bool :=
  Reader.stateAfter verdictStep 0 false (input o j)

theorem verdict_eq_event (o : Order) : ∀ j, verdict o j = event j := by
  cases o <;> decide

def indicator (hit : Bool) : ℝ := if hit then 1 else 0

theorem verdict_probabilities (o : Order) :
    mean P (fun j => indicator (verdict o j)) = 1 ∧ mean Q (fun j => indicator (verdict o j)) = 0 := by
  simp only [verdict_eq_event]
  change ((1 + 1 : ℝ) / 2 = 1) ∧ ((0 + 0 : ℝ) / 2 = 0)
  norm_num

/-- Each specified bit at either marked position has probability 1/2 for either source. -/
theorem wire_marginals (which value : Bool) :
    let read := fun j => indicator (markedBit which j == value)
    mean P read = 1 / 2 ∧ mean Q read = 1 / 2 := by
  cases which <;> cases value <;> norm_num [mean, P, Q, draw, indicator, markedBit, firstBit, sixthBit,
    Nat.testBit, Nat.shiftRight_eq_div_pow]

/-- Only the two marked transitions turn the pointer. Its starting phase is 1. -/
noncomputable def phase (o : Order) (v : ℂ) (j : Address) : ℂ :=
  Reader.stateAfter (fun i z b => if (i = 0 ∨ i = 5) ∧ b = true then z * v else z)
    0 1 (input o j)

theorem phase_from_marks (o : Order) (v : ℂ) (j : Address) :
    phase o v j = (if firstBit j then v else 1) * (if sixthBit j then v else 1) := by
  cases o <;> cases h : firstBit j <;> cases k : sixthBit j <;>
    simp [phase, Reader.stateAfter, input, bits, firstBit, sixthBit] at h k ⊢ <;> simp [h, k]

/-- In particular take the counterclockwise quarter-turn Complex.I (Complex.I_sq). -/
theorem phase_means (o : Order) (v : ℂ) (hv : v ^ 2 = -1) :
    mean P (phase o v) = 0 ∧ mean Q (phase o v) = v := by
  have h := phase_from_marks o v
  simp only [mean, h]
  change (1 * 1 + v * v) / 2 = 0 ∧ (1 * v + v * 1) / 2 = v
  rw [← sq v, hv]
  constructor <;> ring

end Landfall.TwoOrders
