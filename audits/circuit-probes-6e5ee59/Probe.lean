import Arithmetic.ContinuationMenu

/-! Scratch probes of the circuit branch at `6e5ee59`. Nothing here belongs to the
maintained inventory. From `formal/` run
`lake env lean -DwarningAsError=true ../audits/circuit-probes-6e5ee59/Probe.lean`. -/

namespace Landfall.Probe
open CircuitInterface PrefixParity ParityMenu ContinuationMenu

private theorem state_eq_prefix {n : ℕ} (x : Fin n → Bool) (k : Fin (n + 1)) :
    state x k = prefixXor (List.ofFn x) k.val := by
  unfold state prefixXor
  rw [List.getElem_scanl]
  exact List.foldr_eq_foldl.symm

private theorem prefix_last {m : ℕ} (x : Fin (m + 1) → Bool) (k : ℕ) (hk : k ≤ m) :
    prefixXor (List.ofFn (Function.update x (Fin.last m) (!x (Fin.last m)))) k =
      prefixXor (List.ofFn x) k := by
  have h := state_flip x (Fin.last m) ⟨k, by omega⟩
  rw [state_eq_prefix, state_eq_prefix] at h
  simpa [show ¬ m < k by omega] using h

/-- Dido already holds the whole empty-continuation word. Upgrading it to answer
every digit-2 index costs one bit when there is a gap, and nothing otherwise. -/
theorem upgrade_iff (n b : ℕ) :
    (∃ (send : (Fin n → Bool) → (Fin b → Bool))
       (read : (Fin b → Bool) → (BitVec (indexWidth n) → Bool) → BitVec (indexWidth n) → Bool),
       ∀ x j, read (send x) (answer x false) j = answer x true j) ↔ min n 1 ≤ b := by
  constructor
  · rintro ⟨send, read, correct⟩
    cases n with
    | zero => simp
    | succ m =>
      by_contra hb
      have b0 : b = 0 := by omega
      subst b0
      let x : Fin (m + 1) → Bool := fun _ => false
      let x' : Fin (m + 1) → Bool := Function.update x (Fin.last m) (!x (Fin.last m))
      have record : send x = send x' := Subsingleton.elim _ _
      have old : answer x false = answer x' false := by
        funext j
        rw [answer_bits, answer_bits]
        generalize j.toNat = k
        match k with
        | 0 => rfl
        | 1 => rfl
        | 2 => rfl
        | i + 3 => exact (prefix_last x _ (by omega)).symm
      have h1 := correct x (queryAtGap (Fin.last m))
      have h2 := correct x' (queryAtGap (Fin.last m))
      rw [answer_at_gap] at h1 h2
      rw [← record, ← old, h1] at h2
      rw [state_flip] at h2
      simp at h2
  · intro fits
    refine ⟨fun x _ => prefixXor (List.ofFn x) n,
      fun r old j => match j.toNat with
        | 0 => true
        | 1 => !(if h : 0 < b then r ⟨0, h⟩ else false)
        | 2 => (if h : 0 < b then r ⟨0, h⟩ else false)
        | _ + 3 => old j, ?_⟩
    intro x j
    have p : (if _h : 0 < b then prefixXor (List.ofFn x) n else false) =
        prefixXor (List.ofFn x) n := by
      by_cases h : 0 < b
      · simp [h]
      · have : n = 0 := by omega
        subst this
        simp [h, prefixXor]
    have hf := answer_bits x false j
    dsimp only
    rw [answer_bits x true j, p]
    revert hf
    generalize answer x false j = o
    generalize j.toNat = k
    intro hf
    match k with
    | 0 => rfl
    | 1 => simp
    | 2 => simp
    | i + 3 => simpa using hf

/-- At any one public index the late selector costs at most one bit. -/
theorem selector_one_bit (n : ℕ) (j : BitVec (indexWidth n)) :
    ∃ (send : (Fin n → Bool) → (Fin 1 → Bool)) (read : (Fin 1 → Bool) → Bool → Bool),
      ∀ x e, read (send x) e = answer x e j := by
  refine ⟨fun x _ => answer x true j, fun r e => if e then r 0 else
    match j.toNat with
    | 0 | 1 => false
    | 2 => true
    | _ + 3 => r 0, ?_⟩
  intro x e
  cases e with
  | true => simp
  | false =>
    have ht := answer_bits x true j
    simp only [Bool.false_eq_true, reduceIte]
    rw [answer_bits x false j]
    revert ht
    generalize answer x true j = o
    generalize j.toNat = k
    intro ht
    match k with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | i + 3 => simpa using ht

def cutCount {n : ℕ} (T : Finset (Fin n)) (t : ℕ) : ℕ :=
  ((T.image fun i => min (i.val + 1) t).erase 0).card

private def cutSet {n : ℕ} (T : Finset (Fin n)) (t : ℕ) : Finset ℕ :=
  (T.image fun i => min (i.val + 1) t).erase 0

private theorem mem_cutSet {n : ℕ} {T : Finset (Fin n)} {t u : ℕ} :
    u ∈ cutSet T t ↔ u ≠ 0 ∧ ∃ i ∈ T, min (i.val + 1) t = u := by
  simp [cutSet]

private theorem cutSet_le {n : ℕ} {T : Finset (Fin n)} {t u : ℕ} (hu : u ∈ cutSet T t) : u ≤ t := by
  obtain ⟨_, i, _, rfl⟩ := mem_cutSet.1 hu
  exact Nat.min_le_right _ _

/-- The running state at a natural position, false beyond the row. -/
private def st {n : ℕ} (x : Fin n → Bool) (k : ℕ) : Bool :=
  if h : k < n + 1 then state x ⟨k, h⟩ else false

private theorem st_zero {n : ℕ} (x : Fin n → Bool) : st x 0 = false := by
  simp [st]

private theorem st_val {n : ℕ} (x : Fin n → Bool) (k : Fin (n + 1)) : st x k.val = state x k := by
  simp [st, k.isLt]

private theorem st_succ {n : ℕ} (x : Fin n → Bool) (k : ℕ) (h : k < n) :
    st x (k + 1) = (st x k ^^ x ⟨k, h⟩) := by
  have h1 : k + 1 < n + 1 := by omega
  have h2 : k < n + 1 := by omega
  simp only [st, h1, h2, dif_pos]
  exact state_succ x ⟨k, h⟩

private theorem st_prefix {n : ℕ} (x x' : Fin n → Bool) (k : ℕ)
    (h : ∀ i : Fin n, i.val < k → x i = x' i) : st x k = st x' k := by
  induction k with
  | zero => rw [st_zero, st_zero]
  | succ k ih =>
    by_cases hk : k < n
    · rw [st_succ x k hk, st_succ x' k hk, ih (fun i hi => h i (by omega)), h ⟨k, hk⟩ (by simp)]
    · have : ¬ k + 1 < n + 1 := by omega
      simp [st, this]

private theorem st_suffix {n : ℕ} (x x' : Fin n → Bool) (t : ℕ)
    (h : ∀ i : Fin n, t ≤ i.val → x i = x' i) (k : ℕ) (hk : t ≤ k) (hn : k ≤ n) :
    (st x k ^^ st x t) = (st x' k ^^ st x' t) := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hk' : k < n := by omega
    have e := ih (by omega)
    rw [st_succ x k hk', st_succ x' k hk', h ⟨k, hk'⟩ hk]
    revert e
    generalize st x k = a
    generalize st x t = c
    generalize st x' k = a'
    generalize st x' t = c'
    generalize x' ⟨k, hk'⟩ = g
    cases a <;> cases c <;> cases a' <;> cases c' <;> cases g <;> simp

/-- Two pasts read against one future. From the cut on, their states differ exactly
as they did at the cut, so the all-zero future shows every distinction a common
future can show. -/
theorem same_future {n : ℕ} (x x' : Fin n → Bool) (t : ℕ)
    (agree : ∀ i : Fin n, t ≤ i.val → x i = x' i) (k : Fin (n + 1)) (hk : t ≤ k.val) :
    (state x k ^^ state x' k) =
      (state x ⟨t, lt_of_le_of_lt hk k.isLt⟩ ^^ state x' ⟨t, lt_of_le_of_lt hk k.isLt⟩) := by
  have h := st_suffix x x' t agree k.val hk (by omega)
  have ht : t < n + 1 := lt_of_le_of_lt hk k.isLt
  have cut : state x ⟨t, ht⟩ = st x t := (st_val x ⟨t, ht⟩).symm
  have cut' : state x' ⟨t, ht⟩ = st x' t := (st_val x' ⟨t, ht⟩).symm
  rw [← st_val x k, ← st_val x' k, cut, cut']
  revert h
  generalize st x k.val = a
  generalize st x t = c
  generalize st x' k.val = a'
  generalize st x' t = c'
  cases a <;> cases c <;> cases a' <;> cases c' <;> simp

private def cutSend {n : ℕ} (U : Finset ℕ) (b : ℕ) (x : Fin n → Bool) : Fin b → Bool :=
  fun p => if h : p.val < U.card then st x (U.orderIsoOfFin rfl ⟨p.val, h⟩).val else false

private def lookup (U : Finset ℕ) {b : ℕ} (fits : U.card ≤ b) (r : Fin b → Bool) (u : ℕ) : Bool :=
  if h : u ∈ U then r (((U.orderIsoOfFin rfl).symm ⟨u, h⟩).castLE fits) else false

private theorem lookup_send {n : ℕ} (U : Finset ℕ) {b : ℕ} (fits : U.card ≤ b)
    (x : Fin n → Bool) {u : ℕ} (hu : u ∈ U) : lookup U fits (cutSend U b x) u = st x u := by
  simp [lookup, cutSend, hu]

private theorem promise_lower {n : ℕ} (T : Finset (Fin n)) (t b : ℕ)
    (send : (Fin n → Bool) → (Fin b → Bool)) (read : (Fin b → Bool) → T → Bool)
    (correct : ∀ x, (∀ i : Fin n, t ≤ i.val → x i = false) →
      ∀ i : T, read (send x) i = state x i.val.succ) : cutCount T t ≤ b := by
  let y : (cutSet T t → Bool) → Fin (n + 1) → Bool := fun a k =>
    if h : min k.val t ∈ cutSet T t then a ⟨min k.val t, h⟩ else false
  have y0 : ∀ a, y a 0 = false := by
    intro a
    have : (0 : ℕ) ∉ cutSet T t := fun h => (mem_cutSet.1 h).1 rfl
    simp [y, this]
  have zero : ∀ a (i : Fin n), t ≤ i.val → gaps (y a) i = false := by
    intro a i hi
    have h1 : min i.val t = t := Nat.min_eq_right hi
    have h2 : min (i.val + 1) t = t := Nat.min_eq_right (by omega)
    simp [gaps, y, h1, h2]
  have inj : Function.Injective (fun a => send (gaps (y a))) := by
    intro a a' eq
    funext ⟨u, hu⟩
    obtain ⟨_, i, hi, hmin⟩ := mem_cutSet.1 hu
    have h1 := correct (gaps (y a)) (zero a) ⟨i, hi⟩
    have h2 := correct (gaps (y a')) (zero a') ⟨i, hi⟩
    rw [state_gaps _ (y0 a)] at h1
    rw [state_gaps _ (y0 a')] at h2
    have same : y a i.succ = y a' i.succ := by
      rw [← h1, ← h2]
      exact congrArg (fun r => read r ⟨i, hi⟩) eq
    simpa [y, hmin, hu] using same
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  have card := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, Fintype.card_fin] at card
  exact card

private theorem cut_upper {n : ℕ} (T : Finset (Fin n)) (t b : ℕ) (fits : cutCount T t ≤ b) :
    ∃ (send : (Fin n → Bool) → (Fin b → Bool))
      (read : (Fin b → Bool) → (Fin n → Bool) → T → Bool),
      (∀ x x', (∀ i : Fin n, i.val < t → x i = x' i) → send x = send x') ∧
      (∀ r x x', (∀ i : Fin n, t ≤ i.val → x i = x' i) → read r x = read r x') ∧
      ∀ x i, read (send x) x i = state x i.val.succ := by
  have fits' : (cutSet T t).card ≤ b := fits
  refine ⟨cutSend (cutSet T t) b, fun r x i =>
    if i.val.val + 1 ≤ t then lookup (cutSet T t) fits' r (i.val.val + 1)
    else (lookup (cutSet T t) fits' r t ^^ (st x (i.val.val + 1) ^^ st x t)), ?_, ?_, ?_⟩
  · intro x x' agree
    funext p
    unfold cutSend
    split
    · rename_i h
      apply st_prefix
      intro i hi
      apply agree
      have := cutSet_le ((cutSet T t).orderIsoOfFin rfl ⟨p.val, h⟩).property
      omega
    · rfl
  · intro r x x' agree
    funext i
    dsimp only
    split
    · rfl
    · rename_i hk
      rw [st_suffix x x' t agree _ (by omega) i.val.isLt]
  · intro x i
    dsimp only
    rw [← st_val]
    change _ = st x (i.val.val + 1)
    split
    · rename_i hk
      exact lookup_send _ _ _ (mem_cutSet.2 ⟨by omega, i.val, i.property, Nat.min_eq_left hk⟩)
    · rename_i hk
      have ht : lookup (cutSet T t) fits' (cutSend (cutSet T t) b x) t = st x t := by
        by_cases h0 : t = 0
        · subst h0
          have : (0 : ℕ) ∉ cutSet T 0 := fun h => (mem_cutSet.1 h).1 rfl
          simp [lookup, this, st_zero]
        · exact lookup_send _ _ _
            (mem_cutSet.2 ⟨h0, i.val, i.property, Nat.min_eq_right (by omega)⟩)
      rw [ht]
      cases st x t <;> cases st x (i.val.val + 1) <;> rfl

/-- Heads whose gaps from position t on are all zero (last digit exceeds n - t). -/
theorem promise_iff {n : ℕ} (T : Finset (Fin n)) (t b : ℕ) :
    (∃ (send : (Fin n → Bool) → (Fin b → Bool)) (read : (Fin b → Bool) → T → Bool),
       ∀ x, (∀ i : Fin n, t ≤ i.val → x i = false) →
         ∀ i : T, read (send x) i = state x i.val.succ) ↔ cutCount T t ≤ b := by
  constructor
  · rintro ⟨send, read, correct⟩
    exact promise_lower T t b send read correct
  · intro fits
    obtain ⟨send, read, _, suffix, correct⟩ := cut_upper T t b fits
    refine ⟨send, fun r i => read r (fun _ => false) i, ?_⟩
    intro x hx i
    dsimp only
    rw [suffix _ (fun _ => false) x (fun i hi => (hx i hi).symm)]
    exact correct x i

/-- Stop Alice after t gaps: `send` sees only gaps below t, `read` sees the record,
the gaps from t on, and the late menu request. -/
theorem cut_iff {n : ℕ} (T : Finset (Fin n)) (t b : ℕ) :
    (∃ (send : (Fin n → Bool) → (Fin b → Bool))
       (read : (Fin b → Bool) → (Fin n → Bool) → T → Bool),
       (∀ x x', (∀ i : Fin n, i.val < t → x i = x' i) → send x = send x') ∧
       (∀ r x x', (∀ i : Fin n, t ≤ i.val → x i = x' i) → read r x = read r x') ∧
       ∀ x i, read (send x) x i = state x i.val.succ) ↔ cutCount T t ≤ b := by
  constructor
  · rintro ⟨send, read, _, suffix, correct⟩
    refine promise_lower T t b send (fun r i => read r (fun _ => false) i) ?_
    intro x hx i
    rw [suffix _ (fun _ => false) x (fun i hi => (hx i hi).symm)]
    exact correct x i
  · exact cut_upper T t b

end Landfall.Probe

#print axioms Landfall.Probe.upgrade_iff
#print axioms Landfall.Probe.selector_one_bit
#print axioms Landfall.Probe.same_future
#print axioms Landfall.Probe.promise_iff
#print axioms Landfall.Probe.cut_iff
