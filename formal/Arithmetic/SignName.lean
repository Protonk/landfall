import Arithmetic.Stopping
import Mathlib.Order.PiLex
import Mathlib.SetTheory.Ordinal.Arithmetic

/-! Finite dyadic genealogy in the ordinal sign-sequence presentation of the surreals.
At the first differing position the order is minus, end of name, plus.
Simplicity means being an initial segment, allowing equality. -/

namespace Landfall.SignName

open scoped Ordinal
noncomputable section

structure Name where
  length : Ordinal.{0}
  sign : {i // i < length} → Bool

def polarity (b : Bool) : ℤ := if b then 1 else - 1

def digit (s : Name) (i : Ordinal.{0}) : ℤ :=
  if h : i < s.length then polarity (s.sign ⟨i, h⟩) else 0

def key (s : Name) : Lex (Ordinal.{0} → ℤ) := toLex (digit s)

def Initial (s t : Name) : Prop :=
  s.length ≤ t.length ∧ ∀ i < s.length, digit s i = digit t i

/-- An initial segment of full length is the same sign name, including its signs. -/
theorem eq_of_initial {a b : Name} (h : Initial a b) (full : b.length ≤ a.length) : a = b := by
  obtain ⟨l, f⟩ := a
  obtain ⟨k, g⟩ := b
  have eq : l = k := le_antisymm h.1 full
  subst k
  congr 1
  funext i
  have same := h.2 i.val i.property
  simp only [digit, dif_pos i.property] at same
  change polarity (f i) = polarity (g i) at same
  cases hf : f i <;> cases hg : g i <;> simp_all [polarity]

def natIndex (i : Ordinal.{0}) : ℕ :=
  open Classical in if h : ∃ n : ℕ, i = n then h.choose else 0

@[simp] theorem natIndex_cast (n : ℕ) : natIndex n = n := by
  have h : ∃ k : ℕ, (n : Ordinal.{0}) = k := ⟨n, rfl⟩
  simp only [natIndex, dif_pos h]
  exact_mod_cast h.choose_spec.symm

def finite (w : List Bool) : Name :=
  ⟨w.length, fun i => w[natIndex i.val]?.getD false⟩

def Prefix (w : List Bool) (x : Name) : Prop :=
  ∀ (n : ℕ) (h : n < w.length), digit x n = polarity w[n]

private theorem end_digit (x : Name) {i : Ordinal} (h : x.length ≤ i) : digit x i = 0 := by
  simp [digit, not_lt.mpr h]

private theorem digit_cases (x : Name) (i : Ordinal) :
    digit x i = -1 ∨ digit x i = 0 ∨ digit x i = 1 := by
  unfold digit polarity
  split <;> simp_all (config := { decide := true }) [ite_eq_iff']

private theorem finite_at (w : List Bool) (n : ℕ) (h : n < w.length) :
    digit (finite w) n = polarity w[n] := by
  simp [digit, finite, h]

theorem prefix_self (w : List Bool) : Prefix w (finite w) := finite_at w

theorem prefix_snoc (w : List Bool) (b : Bool) (x : Name) :
    Prefix (w ++ [b]) x ↔ Prefix w x ∧ digit x w.length = polarity b := by
  constructor
  · intro H
    exact ⟨fun n hn => by
      have e := H n (by simp; omega)
      rw [List.getElem_append_left hn] at e
      exact e,
      by simpa using H w.length (by simp)⟩
  · rintro ⟨H, last⟩ n hn
    by_cases h : n < w.length
    · simpa [List.getElem_append_left h] using H n h
    · have : n = w.length := by simp at hn; omega
      subst n
      simpa using last

private theorem before_end {w : List Bool} {x : Name} (h : Prefix w x) :
    ∀ i < (w.length : Ordinal), digit (finite w) i = digit x i := by
  intro i hi
  obtain ⟨n, rfl⟩ := Ordinal.eq_natCast_of_le_natCast hi.le
  have hn : n < w.length := by exact_mod_cast hi
  exact (finite_at w n hn).trans (h n hn).symm

theorem initial_of_prefix {w : List Bool} {x : Name} (h : Prefix w x) : Initial (finite w) x := by
  refine ⟨?_, before_end h⟩
  by_contra! hl
  change x.length < (w.length : Ordinal) at hl
  obtain ⟨n, hn⟩ := Ordinal.eq_natCast_of_le_natCast hl.le
  rw [hn] at hl
  have hd := h n (by exact_mod_cast hl)
  rw [end_digit x hn.le] at hd
  unfold polarity at hd
  split at hd <;> norm_num at hd

/-- A finite parent compares with each extension by the first sign past the parent. -/
theorem compare_parent {w : List Bool} {x : Name} (h : Prefix w x) :
    (key (finite w) < key x ↔ digit x w.length = 1) ∧
      (key x < key (finite w) ↔ digit x w.length = -1) := by
  have pre := before_end h
  have z : digit (finite w) w.length = 0 := end_digit _ le_rfl
  rcases digit_cases x w.length with d | d | d
  · have lt : key x < key (finite w) :=
      ⟨w.length, fun j hj => (pre j hj).symm, by change digit x _ < digit (finite w) _; rw [d, z]; decide⟩
    simp [d, lt]
    exact lt_asymm lt
  · have len : x.length ≤ (w.length : Ordinal) := by
      by_contra! hl
      simp only [digit, dif_pos hl, polarity] at d
      split at d <;> norm_num at d
    have eq : key (finite w) = key x := by
      apply congrArg toLex
      funext i
      rcases lt_or_ge i (w.length : Ordinal) with hi | hi
      · exact pre i hi
      · exact (end_digit _ hi).trans (end_digit _ (len.trans hi)).symm
    simp [eq, d]
    exact lt_irrefl _
  · have lt : key (finite w) < key x := ⟨w.length, pre, by change digit (finite w) _ < digit x _; rw [d, z]; decide⟩
    simp [d, lt]
    exact lt_asymm lt

def node : ℕ → ℕ → List Bool
  | 0, _ => [true, true, false]
  | m + 1, j => node m (j / 2) ++ [decide (j % 2 = 1)]

def vertex : ℕ → ℕ → List Bool
  | 0, j => if j = 0 then [true] else [true, true]
  | m + 1, j => if j % 2 = 0 then vertex m (j / 2) else node m (j / 2)

@[simp] theorem vertex_even (m j : ℕ) : vertex (m + 1) (2 * j) = vertex m j := by simp [vertex]
@[simp] theorem vertex_odd (m j : ℕ) : vertex (m + 1) (2 * j + 1) = node m j := by simp [vertex, show (2 * j + 1) / 2 = j by omega]
@[simp] theorem node_even (m j : ℕ) : node (m + 1) (2 * j) = node m j ++ [false] := by simp [node]
@[simp] theorem node_odd (m j : ℕ) : node (m + 1) (2 * j + 1) = node m j ++ [true] := by simp [node, show (2 * j + 1) / 2 = j by omega]

private theorem root_bracket (x : Name) :
    key (finite [true]) < key x ∧ key x < key (finite [true, true]) ↔
      Prefix [true, true, false] x := by
  have empty (t : Name) : Prefix [] t := by simp [Prefix]
  have pos : key (finite []) < key (finite [true]) :=
    ((compare_parent (empty _)).1).mpr (finite_at [true] 0 (by decide))
  have one (t : Name) : Prefix [true] t ↔ key (finite []) < key t := by
    change Prefix ([] ++ [true]) t ↔ _
    rw [prefix_snoc, and_iff_right (empty t)]
    exact (compare_parent (empty t)).1.symm
  constructor
  · rintro ⟨lo, hi⟩
    have h := (one x).mpr (pos.trans lo)
    have hh := (prefix_snoc [true] true x).mpr ⟨h, (compare_parent h).1.mp lo⟩
    exact (prefix_snoc [true, true] false x).mpr ⟨hh, (compare_parent hh).2.mp hi⟩
  · intro h
    obtain ⟨hh, last⟩ := (prefix_snoc [true, true] false x).mp h
    obtain ⟨hp, next⟩ := (prefix_snoc [true] true x).mp hh
    exact ⟨(compare_parent hp).1.mpr next, (compare_parent hh).2.mpr last⟩

private theorem split_bracket {a b c : List Bool}
    (h : ∀ t, key (finite a) < key t ∧ key t < key (finite b) ↔ Prefix c t)
    (x : Name) :
    ((key (finite a) < key x ∧ key x < key (finite c)) ↔ Prefix (c ++ [false]) x) ∧
    ((key (finite c) < key x ∧ key x < key (finite b)) ↔ Prefix (c ++ [true]) x) := by
  have mid := (h _).mpr (prefix_self c)
  constructor
  · rw [prefix_snoc]
    constructor
    · rintro ⟨lo, hi⟩
      have p := (h _).mp ⟨lo, hi.trans mid.2⟩
      exact ⟨p, (compare_parent p).2.mp hi⟩
    · rintro ⟨p, s⟩
      exact ⟨((h _).mpr p).1, (compare_parent p).2.mpr s⟩
  · rw [prefix_snoc]
    constructor
    · rintro ⟨lo, hi⟩
      have p := (h _).mp ⟨mid.1.trans lo, hi⟩
      exact ⟨p, (compare_parent p).1.mp lo⟩
    · rintro ⟨p, s⟩
      exact ⟨(compare_parent p).1.mpr s, ((h _).mpr p).2⟩

/-- All ordinal-length names strictly between the endpoints extend the midpoint name. -/
theorem bracket_iff (m j : ℕ) (hj : j < 2 ^ m) (x : Name) :
    key (finite (vertex m j)) < key x ∧ key x < key (finite (vertex m (j + 1))) ↔
      Prefix (node m j) x := by
  induction m generalizing j x with
  | zero =>
    have : j = 0 := by simpa using hj
    subst j
    exact root_bracket x
  | succ m ih =>
    rw [pow_succ] at hj
    obtain ⟨k, rfl | rfl⟩ : ∃ k, j = 2 * k ∨ j = 2 * k + 1 := ⟨j / 2, by omega⟩
    · simpa only [vertex_even, vertex_odd, node_even] using
        (split_bracket (ih k (by omega)) x).1
    · rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, vertex_even, vertex_odd, node_odd]
      exact (split_bracket (ih k (by omega)) x).2

theorem simplest_midpoint (m j : ℕ) (hj : j < 2 ^ m) :
    let a := finite (vertex m j)
    let b := finite (vertex m (j + 1))
    let c := finite (node m j)
    (key a < key c ∧ key c < key b) ∧
      ∀ x, key a < key x → key x < key b → Initial c x :=
  ⟨(bracket_iff m j hj _).mpr (prefix_self _),
    fun x lo hi => initial_of_prefix ((bracket_iff m j hj x).mp ⟨lo, hi⟩)⟩

/-- Both endpoint names occur as proper initial segments, with their next signs exhibited. -/
theorem endpoint_ancestry (m j : ℕ) (hj : j < 2 ^ m) :
    (vertex m j ++ [true]).IsPrefix (node m j) ∧
    (vertex m (j + 1) ++ [false]).IsPrefix (node m j) := by
  induction m generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    subst j
    exact ⟨⟨[false], rfl⟩, ⟨[], rfl⟩⟩
  | succ m ih =>
    rw [pow_succ] at hj
    obtain ⟨k, rfl | rfl⟩ : ∃ k, j = 2 * k ∨ j = 2 * k + 1 := ⟨j / 2, by omega⟩
    · simp only [vertex_even, vertex_odd, node_even]
      exact ⟨(ih k (by omega)).1.trans (List.prefix_append ..), List.prefix_refl _⟩
    · rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, vertex_even, vertex_odd, node_odd]
      exact ⟨List.prefix_refl _, (ih k (by omega)).2.trans (List.prefix_append ..)⟩

def markName (p : List Bool) := vertex p.length (Reader.address p)
def upperName (p : List Bool) := vertex p.length (Reader.address p + 1)

theorem node_at_word (p : List Bool) :
    node p.length (Reader.address p) = [true, true, false] ++ p := by
  induction p using List.reverseRecOn with
  | nil => rfl
  | append_singleton p b ih =>
    cases b <;> simp [Reader.address_snoc, Bool.toNat, ih]

theorem sibling_names (p : List Bool) :
    markName (p ++ [false]) = markName p ∧ markName (p ++ [true]) = node p.length (Reader.address p) ∧
    (markName p ++ [true]).IsPrefix (markName (p ++ [true])) ∧
    (upperName p ++ [false]).IsPrefix (markName (p ++ [true])) := by
  simpa [markName, upperName, Reader.address_snoc, Bool.toNat] using
    endpoint_ancestry _ _ (SquareCarry.address_lt p)


/-- A continuing walk keeps the name of a completed endpoint through any finite run of zeros. -/
theorem zero_extensions (p : List Bool) (n : ℕ) :
    markName (p ++ List.replicate n false) = markName p := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ', ← List.append_assoc, (sibling_names _).1, ih]

/-- In a finite sign expansion the initial run contributes units. From the
first change of sign onward the contributions have weights 1/2, 1/4, ... . -/
def fractional : List Bool → ℝ
  | [] => 0
  | b :: bs => ((polarity b : ℝ) + fractional bs) / 2

def afterFirst (first : Bool) : List Bool → ℝ
  | [] => 0
  | b :: bs => if b = first then (polarity b : ℝ) + afterFirst first bs else fractional (b :: bs)

def value : List Bool → ℝ
  | [] => 0
  | b :: bs => (polarity b : ℝ) + afterFirst b bs

private theorem fractional_snoc (w : List Bool) (b : Bool) :
    fractional (w ++ [b]) = fractional w + (polarity b : ℝ) / 2 ^ (w.length + 1) := by
  induction w with
  | nil => simp [fractional]
  | cons a w ih => simp [fractional, ih, pow_succ]; ring

private theorem value_tail (w : List Bool) :
    value ([true, true, false] ++ w) = 3 / 2 + fractional w / 2 := by
  simp [value, afterFirst, fractional, polarity]
  ring

private theorem node_form (m j : ℕ) :
    ∃ w : List Bool, w.length = m ∧ node m j = [true, true, false] ++ w := by
  induction m generalizing j with
  | zero => exact ⟨[], rfl, rfl⟩
  | succ m ih =>
    obtain ⟨w, len, eq⟩ := ih (j / 2)
    exact ⟨w ++ [decide (j % 2 = 1)], by simp [len], by simp only [node, eq, List.append_assoc]⟩

theorem node_length (m j : ℕ) : (node m j).length = m + 3 := by
  obtain ⟨w, len, eq⟩ := node_form m j
  simp [eq, len]

private theorem value_child (m j : ℕ) (b : Bool) :
    value (node m j ++ [b]) = value (node m j) + (polarity b : ℝ) / 2 ^ (m + 2) := by
  obtain ⟨w, len, eq⟩ := node_form m j
  rw [eq, List.append_assoc, value_tail, value_tail, fractional_snoc, len]
  rw [pow_succ (2 : ℝ) (m + 1)]
  ring

theorem value_node (m j : ℕ) (hj : j < 2 ^ m) :
    value (node m j) = (SquareCarry.edge m j + SquareCarry.edge m (j + 1)) / 2 := by
  induction m generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    subst j
    norm_num [node, value, afterFirst, fractional, polarity, SquareCarry.edge]
  | succ m ih =>
    rw [pow_succ] at hj
    obtain ⟨k, rfl | rfl⟩ : ∃ k, j = 2 * k ∨ j = 2 * k + 1 := ⟨j / 2, by omega⟩
    all_goals
      simp only [node_even, node_odd, value_child, ih k (by omega)]
      simp [SquareCarry.edge, pow_succ, polarity]
      ring

theorem value_vertex (m j : ℕ) (hj : j ≤ 2 ^ m) : value (vertex m j) = SquareCarry.edge m j := by
  induction m generalizing j with
  | zero =>
    have : j = 0 ∨ j = 1 := by simp at hj; omega
    obtain rfl | rfl := this <;> norm_num [vertex, value, afterFirst, polarity, SquareCarry.edge]
  | succ m ih =>
    rw [pow_succ] at hj
    obtain ⟨k, rfl | rfl⟩ : ∃ k, j = 2 * k ∨ j = 2 * k + 1 := ⟨j / 2, by omega⟩
    · rw [vertex_even, ih k (by omega)]
      simp [SquareCarry.edge, pow_succ]
      ring
    · rw [vertex_odd, value_node m k (by omega)]
      simp [SquareCarry.edge, pow_succ]
      ring

/-- The numerical bracket of a walk and the simplest new name taken by its 1 child. -/
theorem native_bracket (p : List Bool) :
    let m := p.length
    let j := Reader.address p
    value (markName p) = SquareCarry.edge m j ∧ value (upperName p) = SquareCarry.edge m (j + 1) ∧
    value (markName (p ++ [false])) = value (markName p) ∧
    value (markName (p ++ [true])) = (value (markName p) + value (upperName p)) / 2 := by
  have bound := SquareCarry.address_lt p
  have lo := value_vertex _ _ bound.le
  have hi := value_vertex _ _ (Nat.succ_le_of_lt bound)
  exact ⟨lo, hi, congrArg value (sibling_names p).1, by
    rw [(sibling_names p).2.1, value_node _ _ bound]
    exact congrArg (· / 2) (congrArg₂ (· + ·) lo.symm hi.symm)⟩

end
end Landfall.SignName
