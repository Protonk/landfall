import Arithmetic.ParityMenu
import Arithmetic.ParityScan
import Arithmetic.Continuation.FirstGap
import Mathlib.Order.Interval.Finset.Fin

/-! A public menu of nonempty prefixes, asked through the actual encoded
continuation index. Here `n = S - 1` and menu coordinate `i` means length `i + 1`. -/

namespace Landfall.ContinuationMenu

open CircuitInterface PrefixParity ParityMenu

private theorem state_eq_prefix {n : ℕ} (x : Fin n → Bool) (k : Fin (n + 1)) :
    state x k = prefixXor (List.ofFn x) k.val := by
  unfold state prefixXor
  rw [List.getElem_scanl]
  exact List.foldr_eq_foldl.symm

private theorem query_length {n : ℕ} (i : Fin n) :
    n + 2 - (queryAtGap i).toNat = i.val + 1 := by
  have := i.isLt
  change n + 2 - (n + 1 - i.val) = i.val + 1
  omega

/-- The encoded index S+1-k reads the state after k gaps, for k = i+1. -/
theorem answer_at_gap {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    answer x true (queryAtGap i) = state x i.succ := by
  have hi := i.isLt
  have valid : 2 ≤ (queryAtGap i).toNat := by change 2 ≤ n + 1 - i.val; omega
  rw [answer_true_prefix x _ valid, query_length, state_eq_prefix]
  rfl

theorem answer_menu_surjective {n : ℕ} (T : Finset (Fin n)) :
    Function.Surjective (fun (x : Fin n → Bool) (i : T) => answer x true (queryAtGap i.val)) := by
  simpa only [answer_at_gap] using menu_surjective T

/-- Look up a requested prefix length in the public menu. Zero and off-menu
lengths have a fixed default. The receiver uses only the menu and its record. -/
private def readLength {n : ℕ} (T : Finset (Fin n)) (answers : T → Bool) : ℕ → Bool
  | 0 => false
  | i + 1 =>
    if h : i < n then
      if hi : (⟨i, h⟩ : Fin n) ∈ T then answers ⟨⟨i, h⟩, hi⟩ else false
    else false

private theorem readLength_at {n : ℕ} (T : Finset (Fin n)) (answers : T → Bool) (i : T) :
    readLength T answers (i.val.val + 1) = answers i := by
  simp [readLength, i.val.isLt, i.property]

/-- Dido's only late input is the binary index. Correctness is promised on T. -/
theorem answer_menu_iff {n : ℕ} (T : Finset (Fin n)) (b : ℕ) :
    (∃ (send : (Fin n → Bool) → (Fin b → Bool))
       (read : (Fin b → Bool) → BitVec (indexWidth n) → Bool),
       ∀ (x : Fin n → Bool) (i : T), read (send x) (queryAtGap i.val) =
         answer x true (queryAtGap i.val)) ↔ T.card ≤ b := by
  rw [← handoff_iff T b]
  constructor
  · rintro ⟨send, read, correct⟩
    exact ⟨send, fun r i => read r (queryAtGap i.val),
      fun x i => (correct x i).trans (answer_at_gap x i.val)⟩
  · rintro ⟨send, read, correct⟩
    refine ⟨send, fun r j => readLength T (read r) (n + 2 - j.toNat), ?_⟩
    intro x i
    dsimp only
    rw [query_length, readLength_at, correct, answer_at_gap]

/-- The empty continuation exposes precisely the nonempty proper prefixes. -/
private def properMenu : (n : ℕ) → Finset (Fin n)
  | 0 => ∅
  | m + 1 => Finset.Iio (Fin.last m)

private theorem mem_properMenu {n : ℕ} (i : Fin n) : i ∈ properMenu n ↔ i.val + 1 < n := by
  cases n with
  | zero => exact i.elim0
  | succ m =>
    rw [properMenu, Finset.mem_Iio]
    change i.val < m ↔ i.val + 1 < m + 1
    omega

private theorem card_properMenu (n : ℕ) : (properMenu n).card = n - 1 := by
  cases n <;> simp [properMenu]

private theorem read_proper {n : ℕ} (x : Fin n → Bool) (k : ℕ) (hk : k = 0 ∨ k < n) :
    readLength (properMenu n) (fun i => state x i.val.succ) k = prefixXor (List.ofFn x) k := by
  cases k with
  | zero => rfl
  | succ k =>
    let i : Fin n := ⟨k, by omega⟩
    have mem : i ∈ properMenu n := (mem_properMenu i).2 (by dsimp [i]; omega)
    exact (readLength_at _ _ ⟨i, mem⟩).trans (state_eq_prefix x i.succ)

private def readEmpty {n : ℕ} (answers : properMenu n → Bool) (j : BitVec (indexWidth n)) : Bool :=
  match j.toNat with
  | 0 | 1 => false
  | 2 => true
  | a + 3 => readLength (properMenu n) answers (n + 2 - (a + 3))

private theorem readEmpty_correct {n : ℕ} (x : Fin n → Bool) (j : BitVec (indexWidth n)) :
    readEmpty (fun i => state x i.val.succ) j = answer x false j := by
  rw [answer_bits]
  unfold readEmpty
  match j.toNat with
  | 0 | 1 | 2 => rfl
  | a + 3 => exact read_proper x _ (by omega)

private theorem readEmpty_at {n : ℕ} (answers : properMenu n → Bool) (i : properMenu n) :
    readEmpty answers (queryAtGap i.val) = answers i := by
  have h := (mem_properMenu i.val).1 i.property
  have high : 3 ≤ (queryAtGap i.val).toNat := by change 3 ≤ n + 1 - i.val.val; omega
  have len := query_length i.val
  unfold readEmpty
  generalize (queryAtGap i.val).toNat = j at high len ⊢
  match j with
  | 0 | 1 | 2 => omega
  | a + 3 =>
    change readLength (properMenu n) answers (n + 2 - (a + 3)) = answers i
    rw [len, readLength_at]

/-- With the empty continuation public, correctness on *all* encoded indices
costs n-1 bits (natural subtraction also covers zero and one gap). -/
theorem empty_handoff_iff (n b : ℕ) :
    (∃ (send : (Fin n → Bool) → (Fin b → Bool))
       (read : (Fin b → Bool) → BitVec (indexWidth n) → Bool),
       ∀ x j, read (send x) j = answer x false j) ↔ n - 1 ≤ b := by
  rw [← card_properMenu, ← handoff_iff (properMenu n) b]
  constructor
  · rintro ⟨send, read, correct⟩
    refine ⟨send, fun r i => read r (queryAtGap i.val), ?_⟩
    intro x i
    dsimp only
    rw [correct, ← readEmpty_correct, readEmpty_at]
  · rintro ⟨send, read, correct⟩
    refine ⟨send, fun r j => readEmpty (read r) j, ?_⟩
    intro x j
    dsimp only
    rw [funext (correct x), readEmpty_correct]

/-- Read the Boolean values from a balanced scan, with all unused index
encodings included. This models prefix values and selection, before gate emission. -/
def scanAnswer {n : ℕ} (x : Fin n → Bool) (e : Bool) (j : BitVec (indexWidth n)) : Bool :=
  let ps := ParityScan.balanced (List.ofFn x)
  let full := ps[n]?.getD false
  match j.toNat with
  | 0 => e
  | 1 => e && !full
  | 2 => !e || full
  | a + 3 => ps[n + 2 - (a + 3)]?.getD false

theorem scanAnswer_eq_answer {n : ℕ} (x : Fin n → Bool) (e : Bool) (j : BitVec (indexWidth n)) :
    scanAnswer x e j = answer x e j := by
  rw [answer_bits]
  unfold scanAnswer
  rw [ParityScan.balanced_eq_scanl]
  have entry (k : ℕ) (hk : k ≤ n) :
      ((List.ofFn x).scanl Bool.xor false)[k]?.getD false = prefixXor (List.ofFn x) k := by
    rw [List.getElem?_eq_getElem (by simpa using Nat.lt_succ_of_le hk)]
    simp [List.getElem_scanl, prefixXor, List.foldr_eq_foldl]
  match j.toNat with
  | 0 => rfl
  | 1 | 2 => simp only [entry n le_rfl]
  | a + 3 => exact entry _ (by omega)

end Landfall.ContinuationMenu
