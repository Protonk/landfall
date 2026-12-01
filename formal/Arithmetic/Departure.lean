import Arithmetic.TurnedMarks

namespace Landfall.Departure

open SixBit (Address bits)
open TurnedMarks (mark turn fromRegister)
open TwoOrders (event indicator)

/-- The two departure tiles start at height one, with these horizontal offsets. -/
noncomputable def offset (shifted : Bool) : ℝ := if shifted then 1 / 2 else 0

noncomputable def translatedMark (a : ℝ) (d k : ℕ) : ℂ := (a : ℂ) + mark d k

def prefixIndex (j : Address) (d : ℕ) := Reader.address ((bits j).take d)

private theorem sixth_prefix (j : Address) : prefixIndex j 6 = j.val := SixBit.bits_address j

/-- Initial endpoints of the two edges visited on this path, in depth order. -/
noncomputable def marks (a : ℝ) (j : Address) : ℂ × ℂ :=
  (translatedMark a 1 (prefixIndex j 1), translatedMark a 6 (prefixIndex j 6))

noncomputable def observe (a : ℝ) (j : Address) : ℂ × ℂ := Prod.map turn turn (marks a j)

theorem zero_observation (j : Address) :
    observe 0 j = (TurnedMarks.turnedMark j false, TurnedMarks.turnedMark j true) := by
  simp [observe, marks, translatedMark, prefixIndex, TurnedMarks.turnedMark]

noncomputable def coordinate (w : ℂ) : ℝ := -w.re / w.im

theorem chart_coordinate (a : ℝ) (d k : ℕ) :
    coordinate (turn (translatedMark a d k)) = 2 ^ d * a + k := by
  have hy : 0 < (translatedMark a d k).im := by simp [translatedMark, mark]
  rw [coordinate, (TurnedMarks.turn_coordinate _ hy).2]
  simp only [translatedMark, mark, Complex.add_re, Complex.ofReal_re, Complex.add_im,
    Complex.ofReal_im, zero_add]
  field_simp

/-- Subtract the known translation at the depth of the mark, then read the integer index. -/
noncomputable def relativeIndex (a : ℝ) (d : ℕ) (w : ℂ) := ⌊coordinate w - 2 ^ d * a⌋₊

theorem relative_index (a : ℝ) (d k : ℕ) :
    relativeIndex a d (turn (translatedMark a d k)) = k := by
  simp [relativeIndex, chart_coordinate]

noncomputable def readAddress (a : ℝ) (sixth : ℂ) : Address :=
  Fin.ofNat 64 (relativeIndex a 6 sixth)

theorem known_root_address (a : ℝ) (j : Address) : readAddress a (observe a j).2 = j := by
  change Fin.ofNat 64 (relativeIndex a 6 (turn (translatedMark a 6 (prefixIndex j 6)))) = j
  rw [relative_index, sixth_prefix]
  exact Fin.ext (Nat.mod_eq_of_lt j.isLt)

theorem known_root_verdict {ι : Type*} (runId : ι) (a : ℝ) (j : Address) :
    event (readAddress a (observe a j).2) = (fromRegister runId j).verdict := by
  rw [known_root_address]
  exact (TwoOrders.verdict_eq_event .forward j).symm

theorem witness_words :
    bits 53 = [true, true, false, true, false, true] ∧
    bits 21 = [false, true, false, true, false, true] := by decide

theorem witness_marks :
    let pair : ℂ × ℂ := ((1 + Complex.I) / 2, (53 + Complex.I) / 64)
    marks 0 53 = pair ∧ marks (1 / 2) 21 = pair := by
  simp only [marks, prefixIndex, witness_words.1, witness_words.2]
  change (translatedMark 0 1 1, translatedMark 0 6 53) = _ ∧
    (translatedMark (1 / 2) 1 0, translatedMark (1 / 2) 6 21) = _
  constructor <;> apply Prod.ext <;> apply Complex.ext <;>
    norm_num [translatedMark, mark, Complex.div_re, Complex.div_im, Complex.normSq_apply]

theorem collision :
    observe 0 53 = observe (1 / 2) 21 ∧ event 53 = true ∧ event 21 = false :=
  ⟨congrArg (Prod.map turn turn) (witness_marks.1.trans witness_marks.2.symm), by decide, by decide⟩

theorem no_pair_decoder : ¬ ∃ read : ℂ × ℂ → Bool,
    ∀ shifted j, read (observe (offset shifted) j) = event j := by
  rintro ⟨read, correct⟩
  have left := correct false 53
  have right := correct true 21
  simpa [collision.2.1, collision.2.2] using left.symm.trans
    ((congrArg read collision.1).trans right)

/-- The four fresh child choices, most significant first. -/
def children (u : Fin 16) (i : Fin 4) : Bool := u.val.testBit (3 - i.val)

theorem children_bijective : Function.Bijective children := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  exact ⟨by decide, by simp⟩

/-- Enter the common half-interval, follow four fresh choices, then take the right child. -/
def freshWord (shifted : Bool) (u : Fin 16) : List Bool :=
  (!shifted) :: (List.ofFn (children u) ++ [true])

def freshAddress (shifted : Bool) (u : Fin 16) : Address :=
  ⟨Reader.address (freshWord shifted u), by
    simpa [freshWord] using SquareCarry.address_lt (freshWord shifted u)⟩

theorem fresh_bits (shifted : Bool) (u : Fin 16) :
    bits (freshAddress shifted u) = freshWord shifted u := by
  apply Reader.address_injective_at_length
  · simp [bits, freshWord]
  · exact SixBit.bits_address _

theorem fresh_addresses : ∀ u : Fin 16,
    (freshAddress false u).val = 33 + 2 * u.val ∧
    (freshAddress true u).val = 1 + 2 * u.val := by decide

noncomputable def freshPair (shifted : Bool) (u : Fin 16) :=
  observe (offset shifted) (freshAddress shifted u)

theorem fresh_pairs (u : Fin 16) : freshPair false u = freshPair true u := by
  unfold freshPair observe
  apply congrArg (Prod.map turn turn)
  have first (b : Bool) : prefixIndex (freshAddress b u) 1 = (!b).toNat := by
    simp [prefixIndex, fresh_bits, freshWord, Reader.address]
  simp only [marks, first, sixth_prefix, (fresh_addresses u).1, (fresh_addresses u).2]
  apply Prod.ext <;> apply Complex.ext <;> norm_num [translatedMark, mark, offset]
  ring

theorem fresh_events : ∀ u, event (freshAddress false u) = true ∧
    event (freshAddress true u) = false := by decide

noncomputable def uniformMean (f : Fin 16 → ℝ) : ℝ := (∑ u, f u) / 16

/-- Push the uniform sixteen-outcome law through the observation. Its mass is defined
    on every set of exact ordered pairs, allowing dependencies between the marks. -/
noncomputable def jointLaw (sample : Fin 16 → ℂ × ℂ) (s : Set (ℂ × ℂ)) : ℝ := by
  classical exact uniformMean fun u => if sample u ∈ s then 1 else 0

theorem same_joint_law : jointLaw (freshPair false) = jointLaw (freshPair true) :=
  congrArg jointLaw (funext fresh_pairs)

private theorem fresh_pair_injective (shifted : Bool) : Function.Injective (freshPair shifted) := by
  have addresses : Function.Injective (freshAddress shifted) := by cases shifted <;> decide
  intro u v eq
  apply addresses
  simpa only [freshPair, known_root_address] using
    congrArg (fun p : ℂ × ℂ => readAddress (offset shifted) p.2) eq

theorem fresh_atom (shifted : Bool) (u : Fin 16) :
    jointLaw (freshPair shifted) {freshPair shifted u} = 1 / 16 := by
  simp [jointLaw, uniformMean, (fresh_pair_injective shifted).eq_iff]

/-- Under two independent draws the two observed pairs coincide on the diagonal. -/
theorem independent_agreement :
    uniformMean (fun u => uniformMean (fun v =>
      if freshPair false u = freshPair true v then 1 else 0)) = 1 / 16 := by
  simp [uniformMean, fresh_pairs, (fresh_pair_injective true).eq_iff]

noncomputable def freshProbability (shifted : Bool) : ℝ :=
  uniformMean fun u => indicator (event (freshAddress shifted u))

theorem fresh_probabilities : freshProbability false = 1 ∧ freshProbability true = 0 := by
  simp [freshProbability, uniformMean, fun u => (fresh_events u).1, fun u => (fresh_events u).2, indicator]

theorem joint_law_insufficient : ¬ ∃ f : (Set (ℂ × ℂ) → ℝ) → ℝ,
    ∀ shifted, f (jointLaw (freshPair shifted)) = freshProbability shifted := by
  rintro ⟨f, correct⟩
  have left := correct false
  have right := correct true
  rw [same_joint_law, fresh_probabilities.1] at left
  rw [fresh_probabilities.2] at right
  linarith

/-- The third physical observation is the turned initial endpoint of the departure tile. -/
noncomputable def departureMark (shifted : Bool) := turn (translatedMark (offset shifted) 0 0)

theorem departure_coordinate (shifted : Bool) : coordinate (departureMark shifted) = offset shifted := by
  simp [departureMark, chart_coordinate]

noncomputable def departureBit (w : ℂ) : Bool := decide (0 < coordinate w)

theorem departureBit_eq (shifted : Bool) : departureBit (departureMark shifted) = shifted := by
  rw [departureBit, departure_coordinate]
  cases shifted <;> norm_num [offset]

/-- After departure only the Boolean is carried to the depth-six decoder. -/
theorem departureBit_verdict {ι : Type*} (runId : ι) (shifted : Bool) (j : Address) :
    let saved := departureBit (departureMark shifted)
    event (readAddress (offset saved) (observe (offset shifted) j).2) = (fromRegister runId j).verdict := by
  simpa only [departureBit_eq] using known_root_verdict runId (offset shifted) j

/-- Any sufficient record taken from the departure endpoint must have two distinct values. -/
theorem must_distinguish {σ : Type*} (keep : ℂ → σ) (read : σ → ℂ × ℂ → Bool)
    (correct : ∀ shifted j, read (keep (departureMark shifted)) (observe (offset shifted) j) = event j) :
    keep (departureMark false) ≠ keep (departureMark true) := by
  intro same
  have left := correct false 53
  have right := correct true 21
  simp only [offset, Bool.false_eq_true, if_false, if_true, collision.1, collision.2.1,
    collision.2.2, same] at left right
  exact Bool.noConfusion (left.symm.trans right)

end Landfall.Departure
