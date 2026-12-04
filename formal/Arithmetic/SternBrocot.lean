import Arithmetic.CarryClock
import Arithmetic.DepartureMass

/-! Eve's address word read a second way. Each letter keeps the left or the
right child of a cell whose ends are fractions, cut at the mediant. The same
word still names a dyadic mark for Landfall's reader. A reading that gives the
two children of every cell equal arcs takes the dyadic value at every end, so
its clock is the count of letters. The binade logarithm fails that test at the
first cut, and a reading that passes it fails the carry clock at the second
tick. No logarithm is supplied to either test. -/
namespace Landfall.SternBrocot

local notation "L" => Real.logb 2

/-- The two ends `a/b` and `c/d` of a cell, kept as numerators and denominators. -/
structure Cell where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ

/-- The cell from `0/1` to `1/1`. -/
def root : Cell := ⟨0, 1, 1, 1⟩

/-- Cut at the mediant. Keep the left child on `false` and the right child on `true`. -/
def Cell.child (I : Cell) : Bool → Cell
  | false => ⟨I.a, I.b, I.a + I.c, I.b + I.d⟩
  | true => ⟨I.a + I.c, I.b + I.d, I.c, I.d⟩

/-- The cell reached from `I` by a word read from its first letter. -/
def Cell.descend (I : Cell) (w : List Bool) : Cell := w.foldl Cell.child I

/-- The cell of a word, starting from the root. -/
def cell (w : List Bool) : Cell := root.descend w

noncomputable def Cell.left (I : Cell) : ℝ := (I.a : ℝ) / I.b

noncomputable def Cell.right (I : Cell) : ℝ := (I.c : ℝ) / I.d

noncomputable def Cell.mediant (I : Cell) : ℝ := ((I.a : ℝ) + I.c) / ((I.b : ℝ) + I.d)

/-- Determinant one and positive denominators. -/
def Cell.Unimodular (I : Cell) : Prop := I.b * I.c = I.a * I.d + 1 ∧ 0 < I.b ∧ 0 < I.d

theorem cell_snoc (w : List Bool) (bit : Bool) : cell (w ++ [bit]) = (cell w).child bit := by
  simp [cell, Cell.descend, List.foldl_append]

theorem Cell.Unimodular.child {I : Cell} (h : I.Unimodular) (bit : Bool) :
    (I.child bit).Unimodular := by
  obtain ⟨det, hb, hd⟩ := h
  cases bit <;> simp only [Cell.child, Cell.Unimodular] <;> refine ⟨?_, ?_, ?_⟩ <;>
    first | omega | nlinarith [det]

theorem Cell.Unimodular.descend {I : Cell} (h : I.Unimodular) (w : List Bool) :
    (I.descend w).Unimodular := by
  induction w generalizing I with
  | nil => exact h
  | cons bit w ih => exact ih (h.child bit)

/-- Every cell of the tree has determinant one and positive denominators. -/
theorem unimodular (w : List Bool) : (cell w).Unimodular :=
  Cell.Unimodular.descend ⟨rfl, Nat.one_pos, Nat.one_pos⟩ w

theorem det (w : List Bool) : (cell w).b * (cell w).c = (cell w).a * (cell w).d + 1 :=
  (unimodular w).1

theorem pos (w : List Bool) : 0 < (cell w).b ∧ 0 < (cell w).d := (unimodular w).2

/-- The length of a cell is the reciprocal of the product of its denominators. -/
theorem Cell.Unimodular.width {I : Cell} (h : I.Unimodular) :
    I.right - I.left = 1 / ((I.b : ℝ) * I.d) := by
  have hb : (0 : ℝ) < I.b := Nat.cast_pos.mpr h.2.1
  have hd : (0 : ℝ) < I.d := Nat.cast_pos.mpr h.2.2
  have det : (I.b : ℝ) * I.c = I.a * I.d + 1 := by exact_mod_cast h.1
  unfold Cell.right Cell.left
  rw [div_sub_div _ _ hd.ne' hb.ne', div_eq_div_iff (mul_pos hd hb).ne' (mul_pos hb hd).ne']
  linear_combination ((I.b : ℝ) * I.d) * det

/-- The mediant lies strictly inside the cell. -/
theorem Cell.Unimodular.mediant_mem {I : Cell} (h : I.Unimodular) :
    I.left < I.mediant ∧ I.mediant < I.right := by
  have hb : (0 : ℝ) < I.b := Nat.cast_pos.mpr h.2.1
  have hd : (0 : ℝ) < I.d := Nat.cast_pos.mpr h.2.2
  have hbd : (0 : ℝ) < I.b + I.d := add_pos hb hd
  have det : (I.b : ℝ) * I.c = I.a * I.d + 1 := by exact_mod_cast h.1
  unfold Cell.left Cell.mediant Cell.right
  constructor
  · rw [div_lt_div_iff₀ hb hbd]
    nlinarith
  · rw [div_lt_div_iff₀ hbd hd]
    nlinarith

/-- The two children share the mediant and keep the outer ends. -/
theorem Cell.child_ends (I : Cell) :
    (I.child false).left = I.left ∧ (I.child false).right = I.mediant ∧
      (I.child true).left = I.mediant ∧ (I.child true).right = I.right := by
  simp [Cell.child, Cell.left, Cell.right, Cell.mediant]

/-- Every later cell lies inside the one it descends from. -/
theorem Cell.Unimodular.nested {I : Cell} (h : I.Unimodular) (w : List Bool) :
    I.left ≤ (I.descend w).left ∧ (I.descend w).right ≤ I.right := by
  induction w generalizing I with
  | nil => exact ⟨le_refl _, le_refl _⟩
  | cons bit w ih =>
    have inner := ih (h.child bit)
    have ends := I.child_ends
    have mid := h.mediant_mem
    change (I.left ≤ ((I.child bit).descend w).left ∧ ((I.child bit).descend w).right ≤ I.right)
    cases bit
    · rw [ends.1, ends.2.1] at inner
      exact ⟨inner.1, inner.2.trans mid.2.le⟩
    · rw [ends.2.2.1, ends.2.2.2] at inner
      exact ⟨mid.1.le.trans inner.1, inner.2⟩

theorem width (w : List Bool) :
    (cell w).right - (cell w).left = 1 / (((cell w).b : ℝ) * (cell w).d) :=
  (unimodular w).width

theorem mediant_mem (w : List Bool) :
    (cell w).left < (cell w).mediant ∧ (cell w).mediant < (cell w).right :=
  (unimodular w).mediant_mem

theorem child_ends (w : List Bool) :
    (cell (w ++ [false])).left = (cell w).left ∧
      (cell (w ++ [false])).right = (cell w).mediant ∧
      (cell (w ++ [true])).left = (cell w).mediant ∧
      (cell (w ++ [true])).right = (cell w).right := by
  rw [cell_snoc, cell_snoc]
  exact (cell w).child_ends

private theorem root_left : root.left = 0 := by norm_num [root, Cell.left]

private theorem root_right : root.right = 1 := by norm_num [root, Cell.right]

private theorem left_lt_right (w : List Bool) : (cell w).left < (cell w).right :=
  (mediant_mem w).1.trans (mediant_mem w).2

theorem left_mem (w : List Bool) : (cell w).left ∈ Set.Icc (0 : ℝ) 1 := by
  have n := Cell.Unimodular.nested (I := root) ⟨rfl, Nat.one_pos, Nat.one_pos⟩ w
  rw [root_left, root_right] at n
  exact ⟨n.1, (left_lt_right w).le.trans n.2⟩

theorem right_mem (w : List Bool) : (cell w).right ∈ Set.Icc (0 : ℝ) 1 := by
  have n := Cell.Unimodular.nested (I := root) ⟨rfl, Nat.one_pos, Nat.one_pos⟩ w
  rw [root_left, root_right] at n
  exact ⟨n.1.trans (left_lt_right w).le, n.2⟩

private theorem det_real (w : List Bool) :
    ((cell w).b : ℝ) * (cell w).c = (cell w).a * (cell w).d + 1 := by
  exact_mod_cast det w

private theorem b_pos (w : List Bool) : (0 : ℝ) < (cell w).b := Nat.cast_pos.mpr (pos w).1

private theorem d_pos (w : List Bool) : (0 : ℝ) < (cell w).d := Nat.cast_pos.mpr (pos w).2

/-- A run of `n` equal letters `false` reaches the cell from `0` to `1/(n+1)`. Its
dyadic partner has length `1/2^n`. -/
theorem one_sided (n : ℕ) : cell (List.replicate n false) = ⟨0, 1, 1, n + 1⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ', cell_snoc, ih]
    simp only [Cell.child, Cell.mk.injEq, true_and]
    omega

/-- A reading on the unit interval that is rooted at both ends and gives the two
children of every cell equal arcs. -/
def EqualChildren (f : ℝ → ℝ) : Prop :=
  f 0 = 0 ∧ f 1 = 1 ∧ ∀ w, f (cell w).mediant = (f (cell w).left + f (cell w).right) / 2

/-- On the two arcs of one cut, the timed inequality has equality exactly when the
children are equal. This is `CarryClock.energy_eq_iff` with two ticks. -/
theorem timed_equality_iff (f : ℝ → ℝ) (I : Cell) :
    (f I.right - f I.left) ^ 2 =
        2 * ((f I.mediant - f I.left) ^ 2 + (f I.right - f I.mediant) ^ 2) ↔
      f I.mediant = (f I.left + f I.right) / 2 := by
  have h := CarryClock.energy_eq_iff
    (fun k => if k = 0 then f I.mediant - f I.left else f I.right - f I.mediant)
    (show 0 < 2 by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, if_true, one_ne_zero,
    if_false, Nat.cast_ofNat] at h
  constructor
  · intro eq
    have both := (h.mp (by linear_combination eq)) 0 (by norm_num)
    simp only [if_true] at both
    linarith
  · intro mid
    have eq := h.mpr (by
      intro k hk
      interval_cases k <;> simp <;> linarith)
    linear_combination eq

/-- Equal children force the dyadic value of the address at both ends of every cell. -/
theorem equal_children_force_dyadic {f : ℝ → ℝ} (hf : EqualChildren f) (w : List Bool) :
    f (cell w).left = (Reader.address w : ℝ) / 2 ^ w.length ∧
      f (cell w).right = ((Reader.address w : ℝ) + 1) / 2 ^ w.length := by
  induction w using List.reverseRecOn with
  | nil =>
    simp [cell, Cell.descend, Cell.left, Cell.right, root, Reader.address, hf.1, hf.2.1]
  | append_singleton w bit ih =>
    have mid := hf.2.2 w
    rw [ih.1, ih.2] at mid
    have ends := child_ends w
    have two : (0 : ℝ) < 2 ^ w.length := by positivity
    rw [List.length_append, List.length_singleton, pow_succ]
    cases bit
    · have addr : (Reader.address (w ++ [false]) : ℝ) = 2 * Reader.address w := by
        rw [Reader.address_snoc]
        simp
      rw [ends.1, ends.2.1, ih.1, mid, addr]
      constructor <;> ring
    · have addr : (Reader.address (w ++ [true]) : ℝ) = 2 * Reader.address w + 1 := by
        rw [Reader.address_snoc]
        simp
      rw [ends.2.2.1, ends.2.2.2, ih.2, mid, addr]
      constructor <;> ring

/-- Every cell of depth `n` has the same arc, `1/2^n`. -/
theorem cell_arc {f : ℝ → ℝ} (hf : EqualChildren f) (w : List Bool) :
    f (cell w).right - f (cell w).left = 1 / 2 ^ w.length := by
  rw [(equal_children_force_dyadic hf w).1, (equal_children_force_dyadic hf w).2]
  ring

/-- The same word names Landfall's native mark and the left end of its cell. The
native mantissa is the reading of that end. -/
theorem native_mark {f : ℝ → ℝ} (hf : EqualChildren f) (w : List Bool) :
    ReadingPair.mark w = 1 + f (cell w).left := by
  rw [(equal_children_force_dyadic hf w).1]
  rfl

/-- Every point of the unit interval lies in a cell of each depth. -/
theorem cover {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    ∃ w : List Bool, w.length = n ∧ (cell w).left ≤ x ∧ x ≤ (cell w).right := by
  induction n with
  | zero =>
    refine ⟨[], rfl, ?_, ?_⟩
    · simpa [cell, Cell.descend, Cell.left, root] using hx.1
    · simpa [cell, Cell.descend, Cell.right, root] using hx.2
  | succ n ih =>
    obtain ⟨w, len, lo, hi⟩ := ih
    have ends := child_ends w
    rcases le_total x (cell w).mediant with h | h
    · exact ⟨w ++ [false], by simp [len], by rw [ends.1]; exact lo, by rw [ends.2.1]; exact h⟩
    · exact ⟨w ++ [true], by simp [len], by rw [ends.2.2.1]; exact h, by rw [ends.2.2.2]; exact hi⟩

/-- At most one monotone reading has equal children. -/
theorem equal_children_unique {f g : ℝ → ℝ} (hf : EqualChildren f) (hg : EqualChildren g)
    (fmono : MonotoneOn f (Set.Icc 0 1)) (gmono : MonotoneOn g (Set.Icc 0 1)) :
    Set.EqOn f g (Set.Icc 0 1) := by
  intro x hx
  have near : ∀ n : ℕ, |f x - g x| ≤ 1 / 2 ^ n := by
    intro n
    obtain ⟨w, rfl, lo, hi⟩ := cover hx n
    have f1 := fmono (left_mem w) hx lo
    have f2 := fmono hx (right_mem w) hi
    have g1 := gmono (left_mem w) hx lo
    have g2 := gmono hx (right_mem w) hi
    have fa := cell_arc hf w
    have ga := cell_arc hg w
    rw [(equal_children_force_dyadic hf w).1] at f1 fa
    rw [(equal_children_force_dyadic hg w).1] at g1 ga
    rw [abs_le]
    constructor <;> linarith
  by_contra ne
  have gap : 0 < |f x - g x| := abs_pos.mpr (sub_ne_zero.mpr ne)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one gap (by norm_num : (1 / 2 : ℝ) < 1)
  have h := near n
  rw [one_div_pow] at hn
  linarith

/-! Such a reading exists. It is built from the pairing alone: at `x` take the
supremum of the dyadic values of the words whose cells start at or before `x`. -/

/-- The dyadic value of a word: its address over two to its length. -/
noncomputable def value (w : List Bool) : ℝ := (Reader.address w : ℝ) / 2 ^ w.length

private theorem address_cons (b : Bool) (w : List Bool) :
    Reader.address (b :: w) = b.toNat * 2 ^ w.length + Reader.address w := by
  induction w using List.reverseRecOn with
  | nil => simp [Reader.address]
  | append_singleton w c ih =>
    rw [← List.cons_append, Reader.address_snoc, ih, Reader.address_snoc, List.length_append,
      List.length_singleton, pow_succ]
    ring

theorem value_cons (b : Bool) (w : List Bool) :
    value (b :: w) = (b.toNat : ℝ) / 2 + value w / 2 := by
  unfold value
  rw [address_cons, List.length_cons, pow_succ]
  push_cast
  field_simp

theorem value_snoc (w : List Bool) (b : Bool) :
    value (w ++ [b]) = value w + (b.toNat : ℝ) / 2 ^ (w.length + 1) := by
  unfold value
  rw [Reader.address_snoc, List.length_append, List.length_singleton, pow_succ]
  push_cast
  field_simp

theorem value_mem (w : List Bool) : value w ∈ Set.Ico (0 : ℝ) 1 := by
  have lt : (Reader.address w : ℝ) < 2 ^ w.length := by exact_mod_cast SquareCarry.address_lt w
  unfold value
  exact ⟨div_nonneg (Nat.cast_nonneg _) (by positivity), (div_lt_one (by positivity)).mpr lt⟩

/-- The pairing keeps order: a cell that starts no later has no larger dyadic value. -/
theorem value_le_of_left_le {I : Cell} (h : I.Unimodular) (v w : List Bool)
    (le : (I.descend v).left ≤ (I.descend w).left) : value v ≤ value w := by
  induction v generalizing I w with
  | nil => simpa [value, Reader.address] using (value_mem w).1
  | cons b v ih =>
    have ends := I.child_ends
    have mid := h.mediant_mem
    cases w with
    | nil =>
      change ((I.child b).descend v).left ≤ I.left at le
      cases b
      · have le' : ((I.child false).descend v).left ≤ ((I.child false).descend []).left := by
          change ((I.child false).descend v).left ≤ (I.child false).left
          rw [ends.1]
          exact le
        have small := ih (h.child false) [] le'
        have nonneg := (value_mem v).1
        rw [value_cons]
        simp only [value, Reader.address, List.foldl_nil, Nat.cast_zero, zero_div,
          Bool.toNat_false] at small ⊢
        linarith
      · have inner := ((h.child true).nested v).1
        rw [ends.2.2.1] at inner
        linarith [mid.1]
    | cons c w =>
      change ((I.child b).descend v).left ≤ ((I.child c).descend w).left at le
      rw [value_cons, value_cons]
      cases b <;> cases c
      · have := ih (h.child false) w le
        linarith
      · have a := (value_mem v).2
        have b := (value_mem w).1
        simp only [Bool.toNat_false, Bool.toNat_true, Nat.cast_zero, Nat.cast_one, zero_div]
        linarith
      · exfalso
        have above := ((h.child true).nested v).1
        have below := ((h.child false).nested w).2
        have strict := ((h.child false).descend w).mediant_mem
        rw [ends.2.2.1] at above
        rw [ends.2.1] at below
        linarith [strict.1, strict.2]
      · have := ih (h.child true) w le
        linarith

/-- The reading built from the pairing. The rule `EqualChildren` sends each Farey sum to
the midpoint of the two values, which is how the question-mark function is constructed
(Panti, arXiv:0705.0584, §1; Kesseböhmer and Stratmann, arXiv:0706.0453, Remark 3.2).
`questionMark_unique` shows that this is the only monotone reading that obeys the rule. -/
noncomputable def questionMark (x : ℝ) : ℝ :=
  sSup {y : ℝ | ∃ w : List Bool, (cell w).left ≤ x ∧ value w = y}

private theorem bounded (x : ℝ) :
    BddAbove {y : ℝ | ∃ w : List Bool, (cell w).left ≤ x ∧ value w = y} :=
  ⟨1, fun _ ⟨w, _, eq⟩ => eq ▸ (value_mem w).2.le⟩

/-- At the left end of a cell the reading is the dyadic value of the word. -/
theorem questionMark_left (w : List Bool) : questionMark (cell w).left = value w := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨w, le_refl _, rfl⟩, ?_⟩
  rintro y ⟨v, le, rfl⟩
  exact value_le_of_left_le ⟨rfl, Nat.one_pos, Nat.one_pos⟩ v w le

theorem questionMark_monotone : MonotoneOn questionMark (Set.Icc 0 1) := by
  intro x hx y _ le
  apply csSup_le_csSup (bounded y)
  · exact ⟨value [], [], by simpa [cell, Cell.descend, root_left] using hx.1, rfl⟩
  · rintro z ⟨w, lw, rfl⟩
    exact ⟨w, lw.trans le, rfl⟩

private theorem value_ones (n : ℕ) : value (List.replicate n true) = 1 - 1 / 2 ^ n := by
  induction n with
  | zero => simp [value, Reader.address]
  | succ n ih =>
    rw [List.replicate_succ, value_cons, ih, pow_succ]
    simp only [Bool.toNat_true, Nat.cast_one]
    field_simp
    ring

private theorem questionMark_one : questionMark 1 = 1 := by
  apply le_antisymm
  · have nonempty : {y : ℝ | ∃ w : List Bool, (cell w).left ≤ 1 ∧ value w = y}.Nonempty :=
      ⟨value [], [], by simp [cell, Cell.descend, root_left], rfl⟩
    apply csSup_le nonempty
    rintro y ⟨w, _, rfl⟩
    exact (value_mem w).2.le
  · by_contra short
    have gap : 0 < 1 - questionMark 1 := by linarith [not_le.mp short]
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one gap (by norm_num : (1 / 2 : ℝ) < 1)
    have mem : value (List.replicate n true) ∈
        {y : ℝ | ∃ w : List Bool, (cell w).left ≤ 1 ∧ value w = y} :=
      ⟨List.replicate n true, (left_mem _).2, rfl⟩
    have le := le_csSup (bounded 1) mem
    rw [value_ones] at le
    rw [one_div_pow] at hn
    change 1 - 1 / 2 ^ n ≤ questionMark 1 at le
    linarith

/-- At the right end of a cell the reading is the next dyadic value. -/
theorem questionMark_right (w : List Bool) :
    questionMark (cell w).right = value w + 1 / 2 ^ w.length := by
  induction w using List.reverseRecOn with
  | nil =>
    have : (cell []).right = 1 := by simp [cell, Cell.descend, root_right]
    rw [this, questionMark_one]
    simp [value, Reader.address]
  | append_singleton w bit ih =>
    have ends := child_ends w
    cases bit
    · rw [ends.2.1, ← ends.2.2.1, questionMark_left, value_snoc, value_snoc, List.length_append,
        List.length_singleton]
      simp
    · rw [ends.2.2.2, ih, value_snoc, List.length_append, List.length_singleton, pow_succ]
      simp only [Bool.toNat_true, Nat.cast_one]
      field_simp
      ring

/-- The reading built from the pairing gives the children of every cell equal arcs. -/
theorem questionMark_equal_children : EqualChildren questionMark := by
  refine ⟨?_, questionMark_one, fun w => ?_⟩
  · have h := questionMark_left []
    rwa [show (cell []).left = 0 by simp [cell, Cell.descend, root_left],
      show value [] = 0 by simp [value, Reader.address]] at h
  · rw [← (child_ends w).2.2.1, questionMark_left, questionMark_left, questionMark_right,
      value_snoc, pow_succ]
    simp only [Bool.toNat_true, Nat.cast_one]
    field_simp
    ring

/-- Exactly one monotone reading on the unit interval has equal children. -/
theorem questionMark_unique {g : ℝ → ℝ} (hg : EqualChildren g)
    (mono : MonotoneOn g (Set.Icc 0 1)) : Set.EqOn g questionMark (Set.Icc 0 1) :=
  equal_children_unique hg questionMark_equal_children mono questionMark_monotone

/-- A one-sided run of `n` letters reaches a cell of length `1/(n+1)` whose arc is `1/2^n`.
Equal reports of one coordinate are unequal reports of the other. -/
theorem one_sided_lengths (n : ℕ) :
    (cell (List.replicate n false)).right - (cell (List.replicate n false)).left =
        1 / ((n : ℝ) + 1) ∧
      questionMark (cell (List.replicate n false)).right -
        questionMark (cell (List.replicate n false)).left = 1 / 2 ^ n := by
  constructor
  · rw [width, one_sided]
    push_cast
    ring
  · have h := cell_arc questionMark_equal_children (List.replicate n false)
    rwa [List.length_replicate] at h

/-- The word `01` names the point `1/3`, whose reciprocal has integer part three. Every
other point of its cell has integer part two. -/
theorem point_and_continuation :
    ⌊(1 : ℝ) / (cell [false, true]).left⌋ = 3 ∧
      ∀ x : ℝ, (cell [false, true]).left < x → x ≤ (cell [false, true]).right →
        ⌊(1 : ℝ) / x⌋ = 2 := by
  have left : (cell [false, true]).left = 1 / 3 := by
    norm_num [cell, Cell.descend, root, Cell.child, Cell.left]
  have right : (cell [false, true]).right = 1 / 2 := by
    norm_num [cell, Cell.descend, root, Cell.child, Cell.right]
  rw [left, right]
  constructor
  · norm_num
  · intro x lo hi
    have xpos : 0 < x := by linarith
    rw [Int.floor_eq_iff]
    constructor
    · rw [le_div_iff₀ xpos]
      push_cast
      linarith
    · rw [div_lt_iff₀ xpos]
      push_cast
      linarith

/-! The other two readings on the record fail the test at the first cuts. -/

/-- The binade logarithm of the first mediant exceeds one half. -/
theorem log_first_cut : (1 : ℝ) / 2 < L (1 + (cell []).mediant) := by
  have h : (1 : ℝ) + (cell []).mediant = 3 / 2 := by
    norm_num [cell, Cell.descend, root, Cell.mediant]
  rw [h]
  have lt := Real.logb_lt_logb (b := 2) (by norm_num) (by norm_num) (by norm_num : (2 : ℝ) < (3 / 2) ^ 2)
  rw [Real.logb_self_eq_one (by norm_num), Real.logb_pow] at lt
  push_cast at lt
  linarith

theorem log_not_equal_children : ¬ EqualChildren (fun x => L (1 + x)) := by
  intro h
  have mid := h.2.2 []
  have cut := log_first_cut
  have left : (cell []).left = 0 := by norm_num [cell, Cell.descend, root, Cell.left]
  have right : (cell []).right = 1 := by norm_num [cell, Cell.descend, root, Cell.right]
  simp only [left, right] at mid
  norm_num at mid
  linarith

theorem affine_not_equal_children : ¬ EqualChildren (fun x => x) := by
  intro h
  have mid := h.2.2 [false]
  norm_num [cell, Cell.descend, root, Cell.child, Cell.mediant, Cell.left, Cell.right] at mid

/-! Three weights on the first cut of `[0, 1/2]` at `1/3`. -/

theorem length_share :
    ((cell [false, false]).right - (cell [false, false]).left) /
      ((cell [false]).right - (cell [false]).left) = 2 / 3 := by
  norm_num [cell, Cell.descend, root, Cell.child, Cell.left, Cell.right]

theorem count_share {f : ℝ → ℝ} (hf : EqualChildren f) :
    (f (cell [false, false]).right - f (cell [false, false]).left) /
      (f (cell [false]).right - f (cell [false]).left) = 1 / 2 := by
  rw [cell_arc hf, cell_arc hf]
  norm_num

theorem log_share :
    (2 : ℝ) / 3 <
      (L (1 + (cell [false, false]).right) - L (1 + (cell [false, false]).left)) /
        (L (1 + (cell [false]).right) - L (1 + (cell [false]).left)) := by
  have e1 : (1 : ℝ) + (cell [false, false]).right = 4 / 3 := by
    norm_num [cell, Cell.descend, root, Cell.child, Cell.right]
  have e2 : (1 : ℝ) + (cell [false, false]).left = 1 := by
    norm_num [cell, Cell.descend, root, Cell.child, Cell.left]
  have e3 : (1 : ℝ) + (cell [false]).right = 3 / 2 := by
    norm_num [cell, Cell.descend, root, Cell.child, Cell.right]
  have e4 : (1 : ℝ) + (cell [false]).left = 1 := by
    norm_num [cell, Cell.descend, root, Cell.child, Cell.left]
  rw [e1, e2, e3, e4, Real.logb_one, sub_zero, sub_zero]
  have pos : 0 < L (3 / 2) := Real.logb_pos (by norm_num) (by norm_num)
  have lt := Real.logb_lt_logb (b := 2) (by norm_num) (by norm_num)
    (by norm_num : ((3 : ℝ) / 2) ^ 2 < (4 / 3) ^ 3)
  rw [Real.logb_pow, Real.logb_pow] at lt
  push_cast at lt
  rw [lt_div_iff₀ pos]
  linarith

/-- The logarithmic weight of a cell is that of one plus a unit fraction. -/
theorem log_weight (w : List Bool) :
    L (1 + (cell w).right) - L (1 + (cell w).left) =
      L (1 + 1 / (((cell w).d : ℝ) * ((cell w).a + (cell w).b))) := by
  have hb := b_pos w
  have hd := d_pos w
  have ha : (0 : ℝ) ≤ (cell w).a := Nat.cast_nonneg _
  have hc : (0 : ℝ) ≤ (cell w).c := Nat.cast_nonneg _
  have hab : (0 : ℝ) < (cell w).a + (cell w).b := by linarith
  have h := det_real w
  have lpos : (0 : ℝ) < 1 + (cell w).left := by
    unfold Cell.left
    have := div_nonneg ha hb.le
    linarith
  have rpos : (0 : ℝ) < 1 + (cell w).right := by
    unfold Cell.right
    have := div_nonneg hc hd.le
    linarith
  have num : (((cell w).c : ℝ) + (cell w).d) * (cell w).b =
      (cell w).d * ((cell w).a + (cell w).b) + 1 := by
    linear_combination h
  rw [← Real.logb_div rpos.ne' lpos.ne']
  congr 1
  unfold Cell.right Cell.left
  calc (1 + ((cell w).c : ℝ) / (cell w).d) / (1 + ((cell w).a : ℝ) / (cell w).b)
      = ((((cell w).c : ℝ) + (cell w).d) * (cell w).b) /
          ((cell w).d * ((cell w).a + (cell w).b)) := by
        field_simp
        ring
    _ = ((cell w).d * (((cell w).a : ℝ) + (cell w).b) + 1) /
          ((cell w).d * ((cell w).a + (cell w).b)) := by
        rw [num]
    _ = 1 + 1 / (((cell w).d : ℝ) * ((cell w).a + (cell w).b)) := by
        field_simp

/-! One word names a dyadic cell and a Stern–Brocot cell. Landfall's two laws for Eve's
word are read on both. -/

/-- Eve's fair weight of a word is the equal-children weight of its cell. -/
theorem fair_weight (w : List Bool) :
    ReleaseMass.fair w = questionMark (cell w).right - questionMark (cell w).left := by
  rw [cell_arc questionMark_equal_children]
  rfl

/-- The rooted logarithmic weight of a word is the stipulated rule at the unshifted
departure, applied to the readings of the two ends of its cell. -/
theorem rooted_weight (w : List Bool) :
    ReleaseMass.rooted w =
      DepartureMass.mass false (questionMark (cell w).left) (questionMark (cell w).right) := by
  rw [questionMark_left, questionMark_right]
  simp only [ReleaseMass.rooted, DepartureMass.mass, ReadingPair.mark, SquareCarry.edge, value,
    Departure.offset, Bool.false_eq_true, ↓reduceIte, sub_zero]
  congr 2
  push_cast
  ring

/-- The same rule applied to the two ends themselves is the weight that the law with
distribution function `log₂ (1 + x)` gives the cell. -/
theorem log_weight_mass (w : List Bool) :
    DepartureMass.mass false (cell w).left (cell w).right =
      L (1 + 1 / (((cell w).d : ℝ) * ((cell w).a + (cell w).b))) := by
  have lpos : (0 : ℝ) < 1 + (cell w).left := by linarith [(left_mem w).1]
  have rpos : (0 : ℝ) < 1 + (cell w).right := by linarith [(right_mem w).1]
  rw [← log_weight w, ← Real.logb_div rpos.ne' lpos.ne']
  simp only [DepartureMass.mass, Departure.offset, Bool.false_eq_true, ↓reduceIte, sub_zero]

/-- The word `01` under the three rules. It has fair weight `1/4`. The logarithmic rule
gives `log₂ (6/5)` to its dyadic cell and `log₂ (9/8)` to its Stern–Brocot cell, whose
length is `1/6`. -/
theorem three_weights :
    ReleaseMass.fair [false, true] = 1 / 4 ∧
      ReleaseMass.rooted [false, true] = L (6 / 5) ∧
      DepartureMass.mass false (cell [false, true]).left (cell [false, true]).right = L (9 / 8) ∧
      (cell [false, true]).right - (cell [false, true]).left = 1 / 6 := by
  have a : Reader.address [false, true] = 1 := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num [ReleaseMass.fair]
  · simp only [ReleaseMass.rooted, ReadingPair.mark, SquareCarry.edge, a, List.length_cons,
      List.length_nil]
    norm_num
  · rw [log_weight_mass]
    norm_num [cell, Cell.descend, root, Cell.child]
  · rw [width]
    norm_num [cell, Cell.descend, root, Cell.child]

/-! The elementary maps and the count of elementary steps in one accelerated step. -/

/-- The Farey map. Both formulas give one at one half. -/
noncomputable def farey (x : ℝ) : ℝ := if x < 1 / 2 then x / (1 - x) else (1 - x) / x

/-- The tent map. -/
noncomputable def tent (u : ℝ) : ℝ := if u < 1 / 2 then 2 * u else 2 - 2 * u

private theorem farey_low {x : ℝ} (hx : x ≤ 1 / 2) : farey x = x / (1 - x) := by
  unfold farey
  split_ifs with h
  · rfl
  · have : x = 1 / 2 := le_antisymm hx (not_lt.mp h)
    rw [this]
    norm_num

private theorem tent_low {u : ℝ} (hu : u ≤ 1 / 2) : tent u = 2 * u := by
  unfold tent
  split_ifs with h
  · rfl
  · have : u = 1 / 2 := le_antisymm hu (not_lt.mp h)
    rw [this]
    norm_num

/-- On the closed interval from `1/(k+1)` to `1/k`, `k` Farey steps subtract `k`
from the reciprocal. That is one step of the accelerated map with digit `k`. -/
theorem farey_iterate {k : ℕ} (hk : 0 < k) {x : ℝ} (lo : 1 / ((k : ℝ) + 1) ≤ x)
    (hi : x ≤ 1 / k) : farey^[k] x = 1 / x - k := by
  induction k generalizing x with
  | zero => omega
  | succ k ih =>
    have kpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have xpos : 0 < x := lt_of_lt_of_le (by positivity) lo
    rcases Nat.eq_zero_or_pos k with rfl | hk'
    · have half : 1 / 2 ≤ x := by norm_num at lo ⊢; linarith
      have : farey x = (1 - x) / x := by
        unfold farey
        rw [if_neg (not_lt.mpr half)]
      rw [Function.iterate_one, this]
      field_simp
      push_cast
      ring
    · have kr : (0 : ℝ) < k := Nat.cast_pos.mpr hk'
      push_cast at lo hi
      have xle : x ≤ 1 / 2 := by
        refine hi.trans ?_
        rw [div_le_div_iff₀ kpos (by norm_num)]
        have : (1 : ℝ) ≤ k := by exact_mod_cast hk'
        linarith
      have one_sub : 0 < 1 - x := by linarith
      rw [Function.iterate_succ_apply, farey_low xle]
      have lo' : 1 / ((k : ℝ) + 1) ≤ x / (1 - x) := by
        rw [div_le_div_iff₀ kpos one_sub]
        rw [div_le_iff₀ (by positivity)] at lo
        nlinarith
      have hi' : x / (1 - x) ≤ 1 / k := by
        rw [div_le_div_iff₀ one_sub kr]
        rw [le_div_iff₀ kpos] at hi
        nlinarith
      rw [ih hk' lo' hi']
      field_simp
      push_cast
      ring

/-- On the closed interval from `1/2^k` to `2/2^k`, `k` tent steps give `2 - 2^k u`. -/
theorem tent_iterate {k : ℕ} (hk : 0 < k) {u : ℝ} (lo : 1 / 2 ^ k ≤ u) (hi : u ≤ 2 / 2 ^ k) :
    tent^[k] u = 2 - 2 ^ k * u := by
  induction k generalizing u with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk'
    · have half : 1 / 2 ≤ u := by norm_num at lo ⊢; linarith
      rw [Function.iterate_one]
      unfold tent
      rw [if_neg (not_lt.mpr half)]
      norm_num
    · have two : (0 : ℝ) < 2 ^ k := by positivity
      have big : (2 : ℝ) ≤ 2 ^ k := by
        calc (2 : ℝ) = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk'
      rw [pow_succ] at lo hi
      have ule : u ≤ 1 / 2 := by
        refine hi.trans ?_
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      rw [Function.iterate_succ_apply, tent_low ule]
      have lo' : 1 / 2 ^ k ≤ 2 * u := by
        rw [div_le_iff₀ (by positivity)] at lo
        rw [div_le_iff₀ two]
        nlinarith
      have hi' : 2 * u ≤ 2 / 2 ^ k := by
        rw [le_div_iff₀ (by positivity)] at hi
        rw [le_div_iff₀ two]
        nlinarith
      rw [ih hk' lo' hi', pow_succ]
      ring

/-- At a unit fraction both neighbouring counts apply. One stops at `1`, the next at `0`.
The two endpoint conventions for the accelerated map choose between them. -/
theorem unit_fraction_counts {k : ℕ} (hk : 2 ≤ k) :
    farey^[k - 1] (1 / (k : ℝ)) = 1 ∧ farey^[k] (1 / (k : ℝ)) = 0 := by
  have kr : (0 : ℝ) < k := by
    have : 0 < k := by omega
    exact_mod_cast this
  constructor
  · have h := farey_iterate (k := k - 1) (by omega) (x := 1 / (k : ℝ))
      (by
        have : ((k - 1 : ℕ) : ℝ) + 1 = k := by
          have : k - 1 + 1 = k := by omega
          exact_mod_cast this
        rw [this])
      (by
        have km : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by
          have : 0 < k - 1 := by omega
          exact_mod_cast this
        rw [div_le_div_iff₀ kr km]
        have : ((k - 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.sub_le k 1
        linarith)
    rw [h]
    have : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      have : 1 ≤ k := by omega
      push_cast [Nat.cast_sub this]
      ring
    rw [this]
    field_simp
    ring
  · have h := farey_iterate (k := k) (by omega) (x := 1 / (k : ℝ))
      (by
        rw [div_le_div_iff₀ (by positivity) kr]
        linarith)
      (le_refl _)
    rw [h]
    field_simp
    ring

/-! The two inverse branches of the Farey map act on cells. They give the reading's two
functional equations and its conjugacy with the tent map. One accelerated step is then
`k` elementary steps on both sides. -/

/-- The image of a cell under `x ↦ x/(1+x)`. -/
def Cell.shear (I : Cell) : Cell := ⟨I.a, I.a + I.b, I.c, I.c + I.d⟩

/-- The image of a cell under `x ↦ 1/(1+x)`, which exchanges the two ends. -/
def Cell.flip (I : Cell) : Cell := ⟨I.d, I.c + I.d, I.b, I.a + I.b⟩

theorem Cell.shear_child (I : Cell) (bit : Bool) : (I.child bit).shear = I.shear.child bit := by
  cases bit <;> simp only [Cell.child, Cell.shear, Cell.mk.injEq, true_and, and_true] <;> omega

/-- After the exchange the kept child is the other one. -/
theorem Cell.flip_child (I : Cell) (bit : Bool) : (I.child bit).flip = I.flip.child (!bit) := by
  cases bit <;>
    simp only [Cell.child, Cell.flip, Bool.not_false, Bool.not_true, Cell.mk.injEq, true_and,
      and_true] <;>
    omega

private theorem map_not_not (w : List Bool) : (w.map not).map not = w := by
  induction w with
  | nil => rfl
  | cons b w ih => rw [List.map_cons, List.map_cons, ih, Bool.not_not]

theorem Cell.shear_descend (I : Cell) (w : List Bool) :
    (I.descend w).shear = I.shear.descend w := by
  induction w generalizing I with
  | nil => rfl
  | cons bit w ih =>
    change ((I.child bit).descend w).shear = (I.shear.child bit).descend w
    rw [ih, Cell.shear_child]

theorem Cell.flip_descend (I : Cell) (w : List Bool) :
    (I.descend w).flip = I.flip.descend (w.map not) := by
  induction w generalizing I with
  | nil => rfl
  | cons bit w ih =>
    change ((I.child bit).descend w).flip = (I.flip.child (!bit)).descend (w.map not)
    rw [ih, Cell.flip_child]

/-- A first letter `false` is the branch `x ↦ x/(1+x)` applied to the rest of the word. -/
theorem cell_false (w : List Bool) : cell (false :: w) = (cell w).shear := by
  change (root.child false).descend w = (root.descend w).shear
  rw [Cell.shear_descend]
  rfl

/-- A first letter `true` is the branch `x ↦ 1/(1+x)` applied to the complemented rest.
The forward map therefore reads `v` after `false` and the complement of `v` after `true`. -/
theorem cell_true (w : List Bool) : cell (true :: w) = (cell (w.map not)).flip := by
  change (root.child true).descend w = (root.descend (w.map not)).flip
  rw [Cell.flip_descend, map_not_not]
  rfl

theorem Cell.shear_ends (I : Cell) (hb : 0 < I.b) (hd : 0 < I.d) :
    I.shear.left = I.left / (1 + I.left) ∧ I.shear.right = I.right / (1 + I.right) ∧
      I.shear.mediant = I.mediant / (1 + I.mediant) := by
  have hb' : (0 : ℝ) < I.b := Nat.cast_pos.mpr hb
  have hd' : (0 : ℝ) < I.d := Nat.cast_pos.mpr hd
  have ha : (0 : ℝ) ≤ I.a := Nat.cast_nonneg _
  have hc : (0 : ℝ) ≤ I.c := Nat.cast_nonneg _
  have hab : (I.a : ℝ) + I.b ≠ 0 := by positivity
  have hcd : (I.c : ℝ) + I.d ≠ 0 := by positivity
  have hbd : (I.b : ℝ) + I.d ≠ 0 := by positivity
  have hall : (I.a : ℝ) + I.b + (I.c + I.d) ≠ 0 := by positivity
  simp only [Cell.shear, Cell.left, Cell.right, Cell.mediant]
  push_cast
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

theorem Cell.flip_ends (I : Cell) (hb : 0 < I.b) (hd : 0 < I.d) :
    I.flip.left = 1 / (1 + I.right) ∧ I.flip.right = 1 / (1 + I.left) ∧
      I.flip.mediant = 1 / (1 + I.mediant) := by
  have hb' : (0 : ℝ) < I.b := Nat.cast_pos.mpr hb
  have hd' : (0 : ℝ) < I.d := Nat.cast_pos.mpr hd
  have ha : (0 : ℝ) ≤ I.a := Nat.cast_nonneg _
  have hc : (0 : ℝ) ≤ I.c := Nat.cast_nonneg _
  have hab : (I.a : ℝ) + I.b ≠ 0 := by positivity
  have hcd : (I.c : ℝ) + I.d ≠ 0 := by positivity
  have hbd : (I.b : ℝ) + I.d ≠ 0 := by positivity
  have hall : (I.c : ℝ) + I.d + (I.a + I.b) ≠ 0 := by positivity
  simp only [Cell.flip, Cell.left, Cell.right, Cell.mediant]
  push_cast
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

private theorem questionMark_half : questionMark (1 / 2) = 1 / 2 := by
  have h := questionMark_left [true]
  have e : (cell [true]).left = 1 / 2 := by
    norm_num [cell, Cell.descend, root, Cell.child, Cell.left]
  have v : value [true] = 1 / 2 := by norm_num [value, Reader.address]
  rwa [e, v] at h

private theorem half_mem : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩

/-- The reading halves under `x ↦ x/(1+x)`. -/
theorem questionMark_shear {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    questionMark (x / (1 + x)) = questionMark x / 2 := by
  have equal : EqualChildren (fun t => 2 * questionMark (t / (1 + t))) := by
    refine ⟨?_, ?_, fun w => ?_⟩
    · change 2 * questionMark (0 / (1 + 0)) = 0
      rw [zero_div, questionMark_equal_children.1, mul_zero]
    · change 2 * questionMark (1 / (1 + 1)) = 1
      rw [one_add_one_eq_two, questionMark_half]
      norm_num
    · have ends := (cell w).shear_ends (pos w).1 (pos w).2
      have mid := questionMark_equal_children.2.2 (false :: w)
      rw [cell_false, ends.1, ends.2.1, ends.2.2] at mid
      change 2 * questionMark ((cell w).mediant / (1 + (cell w).mediant)) =
        (2 * questionMark ((cell w).left / (1 + (cell w).left)) +
          2 * questionMark ((cell w).right / (1 + (cell w).right))) / 2
      rw [mid]
      ring
  have mono : MonotoneOn (fun t => 2 * questionMark (t / (1 + t))) (Set.Icc 0 1) := by
    intro s hs t ht le
    have sp : (0 : ℝ) < 1 + s := by linarith [hs.1]
    have tp : (0 : ℝ) < 1 + t := by linarith [ht.1]
    have h1 : s / (1 + s) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hs.1 sp.le, by rw [div_le_one sp]; linarith⟩
    have h2 : t / (1 + t) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg ht.1 tp.le, by rw [div_le_one tp]; linarith⟩
    have h3 : s / (1 + s) ≤ t / (1 + t) := by
      rw [div_le_div_iff₀ sp tp]
      nlinarith
    have := questionMark_monotone h1 h2 h3
    change 2 * questionMark (s / (1 + s)) ≤ 2 * questionMark (t / (1 + t))
    linarith
  have h := questionMark_unique equal mono hx
  change 2 * questionMark (x / (1 + x)) = questionMark x at h
  linarith

/-- The reading under `x ↦ 1/(1+x)`. -/
theorem questionMark_flip {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    questionMark (1 / (1 + x)) = 1 - questionMark x / 2 := by
  have equal : EqualChildren (fun t => 2 - 2 * questionMark (1 / (1 + t))) := by
    refine ⟨?_, ?_, fun w => ?_⟩
    · change 2 - 2 * questionMark (1 / (1 + 0)) = 0
      rw [add_zero, div_one, questionMark_equal_children.2.1]
      norm_num
    · change 2 - 2 * questionMark (1 / (1 + 1)) = 1
      rw [one_add_one_eq_two, questionMark_half]
      norm_num
    · have ends := (cell w).flip_ends (pos w).1 (pos w).2
      have mid := questionMark_equal_children.2.2 (true :: w.map not)
      rw [cell_true, map_not_not, ends.1, ends.2.1, ends.2.2] at mid
      change 2 - 2 * questionMark (1 / (1 + (cell w).mediant)) =
        ((2 - 2 * questionMark (1 / (1 + (cell w).left))) +
          (2 - 2 * questionMark (1 / (1 + (cell w).right)))) / 2
      rw [mid]
      ring
  have mono : MonotoneOn (fun t => 2 - 2 * questionMark (1 / (1 + t))) (Set.Icc 0 1) := by
    intro s hs t ht le
    have sp : (0 : ℝ) < 1 + s := by linarith [hs.1]
    have tp : (0 : ℝ) < 1 + t := by linarith [ht.1]
    have h1 : 1 / (1 + s) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, by rw [div_le_one sp]; linarith [hs.1]⟩
    have h2 : 1 / (1 + t) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, by rw [div_le_one tp]; linarith [ht.1]⟩
    have h3 : 1 / (1 + t) ≤ 1 / (1 + s) := by
      rw [div_le_div_iff₀ tp sp]
      linarith
    have := questionMark_monotone h2 h1 h3
    change 2 - 2 * questionMark (1 / (1 + s)) ≤ 2 - 2 * questionMark (1 / (1 + t))
    linarith
  have h := questionMark_unique equal mono hx
  change 2 - 2 * questionMark (1 / (1 + x)) = questionMark x at h
  linarith

theorem farey_mem {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : farey x ∈ Set.Icc (0 : ℝ) 1 := by
  unfold farey
  split_ifs with h
  · have one_sub : 0 < 1 - x := by linarith
    exact ⟨div_nonneg hx.1 one_sub.le, by rw [div_le_one one_sub]; linarith⟩
  · have xpos : 0 < x := by linarith [not_lt.mp h]
    exact ⟨div_nonneg (by linarith [hx.2]) xpos.le, by rw [div_le_one xpos]; linarith [not_lt.mp h]⟩

/-- The reading carries the Farey map to the tent map at every point of the unit interval,
the shared ends of cells included. -/
theorem questionMark_farey {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    questionMark (farey x) = tent (questionMark x) := by
  have mem := farey_mem hx
  by_cases h : x < 1 / 2
  · have one_sub : 0 < 1 - x := by linarith
    have fx : farey x = x / (1 - x) := by
      unfold farey
      rw [if_pos h]
    have back : farey x / (1 + farey x) = x := by
      rw [fx]
      field_simp
      ring
    have eq := questionMark_shear mem
    rw [back] at eq
    have le : questionMark x ≤ 1 / 2 := by
      have := questionMark_monotone hx half_mem h.le
      rwa [questionMark_half] at this
    rw [tent_low le]
    linarith
  · have half : 1 / 2 ≤ x := not_lt.mp h
    have xpos : 0 < x := by linarith
    have fx : farey x = (1 - x) / x := by
      unfold farey
      rw [if_neg h]
    have back : 1 / (1 + farey x) = x := by
      rw [fx]
      field_simp
      ring
    have eq := questionMark_flip mem
    rw [back] at eq
    have ge : 1 / 2 ≤ questionMark x := by
      have := questionMark_monotone half_mem hx half
      rwa [questionMark_half] at this
    unfold tent
    rw [if_neg (not_lt.mpr ge)]
    linarith

theorem questionMark_farey_iterate {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    farey^[k] x ∈ Set.Icc (0 : ℝ) 1 ∧
      questionMark (farey^[k] x) = tent^[k] (questionMark x) := by
  induction k with
  | zero => exact ⟨hx, rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact ⟨farey_mem ih.1, by rw [questionMark_farey ih.1, ih.2]⟩

/-- The reading at a unit fraction. -/
theorem questionMark_unit_fraction (n : ℕ) : questionMark (1 / ((n : ℝ) + 1)) = 1 / 2 ^ n := by
  have r := questionMark_right (List.replicate n false)
  have l := questionMark_left (List.replicate n false)
  rw [one_sided] at r l
  have e0 : (⟨0, 1, 1, n + 1⟩ : Cell).left = 0 := by simp [Cell.left]
  have e1 : (⟨0, 1, 1, n + 1⟩ : Cell).right = 1 / ((n : ℝ) + 1) := by simp [Cell.right]
  rw [e0, questionMark_equal_children.1] at l
  rw [e1, ← l, List.length_replicate, zero_add] at r
  exact r

/-- One accelerated step. On the closed interval from `1/(k+1)` to `1/k` the map
`x ↦ 1/x - k` is `k` Farey steps, and the reading carries it to `u ↦ 2 - 2^k u`, which
is `k` tent steps. Both ends of the interval are included, so both endpoint conventions
for the accelerated map are covered. -/
theorem questionMark_gauss {k : ℕ} (hk : 0 < k) {x : ℝ} (lo : 1 / ((k : ℝ) + 1) ≤ x)
    (hi : x ≤ 1 / k) :
    farey^[k] x = 1 / x - k ∧ tent^[k] (questionMark x) = 2 - 2 ^ k * questionMark x ∧
      questionMark (1 / x - k) = 2 - 2 ^ k * questionMark x := by
  have kr : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have one_le : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have low_mem : 1 / ((k : ℝ) + 1) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, by rw [div_le_one (by positivity)]; linarith⟩
  have high_mem : 1 / (k : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, by rw [div_le_one kr]; exact one_le⟩
  have hx : x ∈ Set.Icc (0 : ℝ) 1 := ⟨low_mem.1.trans lo, hi.trans high_mem.2⟩
  have steps := farey_iterate hk lo hi
  have below := questionMark_monotone low_mem hx lo
  have above := questionMark_monotone hx high_mem hi
  rw [questionMark_unit_fraction] at below
  have top : questionMark (1 / (k : ℝ)) = 2 / 2 ^ k := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [Nat.cast_succ, questionMark_unit_fraction, pow_succ]
    field_simp
  rw [top] at above
  have ticks := tent_iterate hk below above
  have conj := (questionMark_farey_iterate hx k).2
  rw [steps, ticks] at conj
  exact ⟨steps, ticks, conj⟩

/-! A reading with equal children against the carry clock. -/

/-- Moved to the binade, a reading with equal children advances by `1/2` at the first tick
of the walk by three halves and by `65/128` at the second. -/
theorem equal_children_fail_carry_clock {f : ℝ → ℝ} (hf : EqualChildren f) :
    CarryClock.stride (fun x => f (x - 1)) (3 / 2) (CarryClock.orbit (3 / 2) 0) = 1 / 2 ∧
      CarryClock.stride (fun x => f (x - 1)) (3 / 2) (CarryClock.orbit (3 / 2) 1) = 65 / 128 := by
  have strides := CarryClock.first_strides (fun x => f (x - 1))
  have half := (equal_children_force_dyadic hf [true]).1
  have eighth := (equal_children_force_dyadic hf (List.replicate 7 false)).2
  rw [one_sided] at eighth
  have h1 : (cell [true]).left = 1 / 2 := by
    norm_num [cell, Cell.descend, root, Cell.child, Cell.left]
  have h2 : (⟨0, 1, 1, 7 + 1⟩ : Cell).right = 1 / 8 := by
    norm_num [Cell.right]
  rw [h1] at half
  rw [h2] at eighth
  have a1 : Reader.address [true] = 1 := by decide
  have a2 : Reader.address (List.replicate 7 false) = 0 := by decide
  rw [a1] at half
  rw [a2] at eighth
  norm_num at half eighth
  have e1 : (3 / 2 : ℝ) - 1 = 1 / 2 := by norm_num
  have e2 : (9 / 8 : ℝ) - 1 = 1 / 8 := by norm_num
  have e3 : (1 : ℝ) - 1 = 0 := by norm_num
  rw [strides.1, strides.2]
  simp only [e1, e2, e3, half, eighth, hf.1]
  constructor <;> norm_num

/-- The reading built from the pairing therefore fails the carry clock at the second tick. -/
theorem questionMark_strides :
    CarryClock.stride (fun x => questionMark (x - 1)) (3 / 2) (CarryClock.orbit (3 / 2) 0) = 1 / 2 ∧
      CarryClock.stride (fun x => questionMark (x - 1)) (3 / 2) (CarryClock.orbit (3 / 2) 1) =
        65 / 128 :=
  equal_children_fail_carry_clock questionMark_equal_children

/-! The reciprocal coordinate. There the Farey map subtracts one above two, and on the
binade it subtracts one and takes the reciprocal. The logarithmic weight of an interval
is the sum of the weights of its two preimages. -/

/-- The Farey map in the coordinate `t = 1/x`, for `t > 1`. -/
noncomputable def reciprocalFarey (t : ℝ) : ℝ := if 2 < t then t - 1 else 1 / (t - 1)

theorem reciprocalFarey_eq {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    reciprocalFarey (1 / x) = 1 / farey x := by
  unfold reciprocalFarey farey
  by_cases h : x < 1 / 2
  · have big : 2 < 1 / x := by
      rw [lt_div_iff₀ h0]
      linarith
    rw [if_pos big, if_pos h]
    field_simp
  · have small : ¬ 2 < 1 / x := by
      rw [not_lt, div_le_iff₀ h0]
      linarith [not_lt.mp h]
    rw [if_neg small, if_neg h]
    have : 1 - x ≠ 0 := by linarith
    field_simp

/-- Each point above one has two preimages, one on each branch. -/
theorem two_branches {u : ℝ} (hu : 1 < u) :
    reciprocalFarey (u + 1) = u ∧ reciprocalFarey (1 + 1 / u) = u := by
  unfold reciprocalFarey
  constructor
  · rw [if_pos (by linarith)]
    ring
  · have : ¬ 2 < 1 + 1 / u := by
      rw [not_lt]
      have : 1 / u ≤ 1 := by
        rw [div_le_one (by linarith)]
        exact hu.le
      linarith
    rw [if_neg this]
    field_simp
    ring

/-- The logarithmic weight of `[s, t]` equals the sum of the weights of `[s+1, t+1]`
and `[1 + 1/t, 1 + 1/s]`. -/
theorem haar_preimages {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    L ((t + 1) / (s + 1)) + L ((1 + 1 / s) / (1 + 1 / t)) = L (t / s) := by
  have ht : 0 < t := hs.trans_le hst
  have a : (t + 1) / (s + 1) ≠ 0 := (div_pos (by linarith) (by linarith)).ne'
  have b : (1 + 1 / s) / (1 + 1 / t) ≠ 0 := (div_pos (by positivity) (by positivity)).ne'
  rw [← Real.logb_mul a b]
  congr 1
  field_simp

end Landfall.SternBrocot
