import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators

/-! Prefix states of a binary stream and one late request from a public menu.
Coordinate `i : Fin n` in a menu names the state after reading gap `i`,
at prefix length `i + 1`. The state at length zero is public. -/

namespace Landfall.ParityMenu

/-- The running XOR after exactly `k` inputs, including the initial state. -/
def state {n : ℕ} (x : Fin n → Bool) (k : Fin (n + 1)) : Bool :=
  ((List.ofFn x).scanl Bool.xor false)[k.val]'(by simp)

@[simp] theorem state_zero {n : ℕ} (x : Fin n → Bool) : state x 0 = false :=
  List.getElem_scanl_zero

theorem state_succ {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    state x i.succ = (state x i.castSucc ^^ x i) := by
  simpa [state, Fin.succ] using
    (List.getElem_succ_scanl (f := Bool.xor) (b := false) (l := List.ofFn x)
      (i := i.val) (by simp))

/-- The gaps that connect successive prescribed states. -/
def gaps {n : ℕ} (y : Fin (n + 1) → Bool) (i : Fin n) : Bool := y i.castSucc ^^ y i.succ

theorem state_gaps {n : ℕ} (y : Fin (n + 1) → Bool) (start : y 0 = false) :
    state (gaps y) = y := by
  funext k
  induction k using Fin.induction with
  | zero => simpa using start.symm
  | succ i ih => simp [state_succ, gaps, ih]

theorem gaps_state {n : ℕ} (x : Fin n → Bool) : gaps (state x) = x := by
  funext i
  simp [gaps, state_succ]

/-- Flipping gap i flips exactly the states whose prefix includes it. -/
theorem state_flip {n : ℕ} (x : Fin n → Bool) (i : Fin n) (k : Fin (n + 1)) :
    state (Function.update x i (!x i)) k = (decide (i.val < k.val) ^^ state x k) := by
  induction k using Fin.induction with
  | zero => simp
  | succ k ih =>
    rw [state_succ, state_succ, ih]
    by_cases same : k = i
    · subst k
      simp [Bool.xor_comm]
    · have cut : (i.val < k.val + 1) ↔ i.val < k.val := by
        have ne : k.val ≠ i.val := fun h => same (Fin.ext h)
        omega
      simp [Fin.succ, cut, Function.update_of_ne same]

/-- Any prescribed answers on the menu extend to one realizable full state word. -/
theorem menu_surjective {n : ℕ} (T : Finset (Fin n)) :
    Function.Surjective (fun (x : Fin n → Bool) (i : T) => state x i.val.succ) := by
  intro answers
  let y : Fin (n + 1) → Bool :=
    Fin.cases false (fun i => if h : i ∈ T then answers ⟨i, h⟩ else false)
  refine ⟨gaps y, ?_⟩
  funext i
  change state (gaps y) i.val.succ = answers i
  rw [state_gaps y (by simp [y])]
  simp [y, i.property]

/-- Only the fixed-width record crosses the cut. The receiver gets one menu coordinate. -/
theorem handoff_iff {n : ℕ} (T : Finset (Fin n)) (b : ℕ) :
    (∃ (send : (Fin n → Bool) → (Fin b → Bool)) (read : (Fin b → Bool) → T → Bool),
       ∀ x i, read (send x) i = state x i.val.succ) ↔ T.card ≤ b := by
  constructor
  · rintro ⟨send, read, correct⟩
    have onto : Function.Surjective read := by
      intro answers
      obtain ⟨x, hx⟩ := menu_surjective T answers
      exact ⟨send x, (funext (correct x)).trans hx⟩
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    simpa using Fintype.card_le_of_surjective read onto
  · intro fits
    let slots := T.orderIsoOfFin rfl
    refine ⟨fun x p => if h : p.val < T.card then state x (slots ⟨p.val, h⟩).val.succ else false,
      fun record i => record ((slots.symm i).castLE fits), ?_⟩
    intro x i
    simp [(slots.symm i).isLt]

end Landfall.ParityMenu
