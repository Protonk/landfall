import Arithmetic.CarryRateDigits

/-! A completed positive CF digit acts on the evaluation of any remaining tail.
The same numerical endpoint can carry opposite actions. On a partially observed
rate address the change charges recover a distinguished end of the current cell. -/

noncomputable section

namespace Landfall.ChangeEvaluation

open SternBrocot

def weight (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n

private theorem weight_pos (n : ℕ) : 0 < weight n := pow_pos (by norm_num) _

private theorem weight_add (i j : ℕ) : weight (i + j) = weight i * weight j := pow_add _ _ _

private theorem weight_succ (n : ℕ) : weight (n + 1) = weight n / 2 := by
  rw [weight_add]; simp [weight, div_eq_mul_inv]

def sign (reversed : Bool) : ℝ := if reversed then -1 else 1

private theorem sign_xor (a b : Bool) : sign (a ^^ b) = sign a * sign b := by
  cases a <;> cases b <;> norm_num [sign]

@[ext] structure Action where
  origin : ℝ
  duration : ℕ
  reversed : Bool

def Action.apply (P : Action) (t : ℝ) : ℝ :=
  P.origin + sign P.reversed * weight P.duration * t

def Action.compose (outer inner : Action) : Action :=
  ⟨outer.apply inner.origin, outer.duration + inner.duration, outer.reversed ^^ inner.reversed⟩

def identity : Action := ⟨0, 0, false⟩

def digit (a : ℕ+) : Action := ⟨2 * weight a, a, true⟩

theorem apply_compose (P R : Action) (t : ℝ) :
    (P.compose R).apply t = P.apply (R.apply t) := by
  simp only [Action.apply, Action.compose, weight_add, sign_xor]
  ring

theorem compose_assoc (P R U : Action) : (P.compose R).compose U = P.compose (R.compose U) := by
  apply Action.ext
  · exact apply_compose P R U.origin
  · exact Nat.add_assoc ..
  · exact Bool.xor_assoc ..

private theorem id_compose (P : Action) : identity.compose P = P := by
  cases P
  simp [Action.compose, Action.apply, identity, weight, sign]

def ofDigits : List ℕ+ → Action
  | [] => identity
  | a :: ds => (digit a).compose (ofDigits ds)

theorem ofDigits_append (ds es : List ℕ+) :
    ofDigits (ds ++ es) = (ofDigits ds).compose (ofDigits es) := by
  induction ds with
  | nil => exact (id_compose _).symm
  | cons a ds ih => rw [List.cons_append, ofDigits, ih, ← compose_assoc]; rfl

/-- Two legitimate tail queries (the empty list and digit 2) identify the entire operation. -/
theorem two_tests (P R : Action) :
    P = R ↔ P.apply 0 = R.apply 0 ∧ P.apply (1/2) = R.apply (1/2) := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h0, h2⟩
    simp only [Action.apply, mul_zero, add_zero] at h0
    have scale : sign P.reversed * weight P.duration = sign R.reversed * weight R.duration := by
      simp only [Action.apply] at h2
      linarith
    have p := weight_pos P.duration
    have r := weight_pos R.duration
    have dir : P.reversed = R.reversed := by
      cases a : P.reversed <;> cases b : R.reversed <;> simp_all [sign] <;> linarith
    apply Action.ext h0 _ dir
    apply pow_right_injective₀ (by norm_num : 0 < (1/2 : ℝ)) (by norm_num)
    rw [dir] at scale
    exact mul_left_cancel₀ (by cases h : R.reversed <;> simp [sign]) scale

/-- The ordinary continued-fraction action with a free tail. -/
noncomputable def fraction : List ℕ+ → ℝ → ℝ
  | [], t => t
  | a :: ds, t => 1 / ((a : ℝ) + fraction ds t)

private theorem fraction_mem (ds : List ℕ+) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    fraction ds x ∈ Set.Icc 0 1 := by
  induction ds with
  | nil => exact hx
  | cons a ds ih =>
    have base : (1 : ℝ) ≤ a := by exact_mod_cast a.pos
    have den : 0 < (a : ℝ) + fraction ds x := by linarith [ih.1]
    exact ⟨(one_div_pos.mpr den).le, (div_le_one den).mpr (by linarith [ih.1])⟩

/-- Inversion of the existing closed accelerated branch, including both rational ends. -/
theorem inverse_branch (a : ℕ+) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    questionMark (1 / ((a : ℝ) + x)) = (digit a).apply (questionMark x) := by
  have base : (0 : ℝ) < a := by exact_mod_cast a.pos
  have den : 0 < (a : ℝ) + x := by linarith [hx.1]
  have branch := (questionMark_gauss a.pos
    (one_div_le_one_div_of_le den (by linarith [hx.2] : (a : ℝ) + x ≤ a + 1))
    (one_div_le_one_div_of_le base (by linarith [hx.1]))).2.2
  rw [one_div_one_div, add_sub_cancel_left] at branch
  simp only [Action.apply, digit, sign, if_true, weight, one_div_pow]
  field_simp
  linarith

theorem conjugate (ds : List ℕ+) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    questionMark (fraction ds x) = (ofDigits ds).apply (questionMark x) := by
  induction ds with
  | nil => simp [fraction, ofDigits, identity, Action.apply, weight, sign]
  | cons a ds ih => rw [fraction, inverse_branch a (fraction_mem ds hx), ih, ofDigits, apply_compose]

theorem terminal (ds : List ℕ+) : questionMark (fraction ds 0) = (ofDigits ds).origin := by
  rw [conjugate ds (by constructor <;> norm_num), questionMark_equal_children.1]
  simp [Action.apply]

/-- Binary address evaluated with a free suffix in its local unit interval. -/
def binary (w : List Bool) (t : ℝ) : ℝ := value w + weight w.length * t

private theorem binary_nil (t : ℝ) : binary [] t = t := by
  simp [binary, value, Reader.address, weight]

private theorem binary_cons (b : Bool) (w : List Bool) (t : ℝ) :
    binary (b :: w) t = (b.toNat + binary w t) / 2 := by
  simp only [binary, value_cons, List.length_cons, weight_succ]
  ring

private theorem binary_flip (w : List Bool) (t : ℝ) :
    binary (w.map not) t = 1 - binary w (1 - t) := by
  induction w with
  | nil => simp [binary_nil]
  | cons b w ih =>
    simp only [List.map_cons, binary_cons, ih]
    cases b <;> simp <;> ring

private theorem binary_zeroes (n : ℕ) (w : List Bool) (t : ℝ) :
    binary (List.replicate n false ++ w) t = weight n * binary w t := by
  induction n with
  | zero => simp [weight]
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, binary_cons, ih, weight_succ]
    simp; ring

/-- Each inverse digit prefixes a positive unary code and reverses the remaining address. -/
def prepend (a : ℕ+) (w : List Bool) : List Bool :=
  List.replicate ((a : ℕ) - 1) false ++ true :: w.map not

def encode : List ℕ+ → List Bool → List Bool
  | [], w => w
  | a :: ds, w => prepend a (encode ds w)

private theorem prepend_length (a : ℕ+) (w : List Bool) : (prepend a w).length = a + w.length := by
  simp only [prepend, List.length_append, List.length_replicate, List.length_cons, List.length_map]
  have := a.pos
  omega

theorem encode_length (ds : List ℕ+) (w : List Bool) :
    (encode ds w).length = (ofDigits ds).duration + w.length := by
  induction ds with
  | nil => simp [encode, ofDigits, identity]
  | cons a ds ih => rw [encode, prepend_length, ih]; exact (Nat.add_assoc ..).symm

private theorem binary_prepend (a : ℕ+) (w : List Bool) (t : ℝ) :
    binary (prepend a w) t = (digit a).apply (binary w (1 - t)) := by
  have h := weight_succ ((a : ℕ) - 1)
  rw [Nat.sub_add_cancel a.pos] at h
  simp only [prepend, binary_zeroes, binary_cons, Bool.toNat_true, Nat.cast_one, binary_flip,
    Action.apply, digit, sign, if_true]
  rw [h]
  ring

/-- Any tail address, including its entire cell, transforms by the digit action. -/
theorem address_action (ds : List ℕ+) (w : List Bool) (t : ℝ) :
    binary (encode ds w) t =
      (ofDigits ds).apply (binary w (if (ofDigits ds).reversed then 1 - t else t)) := by
  induction ds generalizing t with
  | nil => simp [encode, ofDigits, identity, Action.apply, sign, weight]
  | cons a ds ih =>
    rw [encode, binary_prepend, ih, ofDigits, apply_compose]
    cases h : (ofDigits ds).reversed <;> simp [Action.compose, digit, h]

private theorem qleft (w : List Bool) : questionMark (cell w).left = binary w 0 := by
  simp [binary, questionMark_left]

private theorem qright (w : List Bool) : questionMark (cell w).right = binary w 1 := by
  simp [binary, questionMark_right, weight]

/-- On ordinary Stern–Brocot endpoints the same prefix is fractional-linear.
Reversal exchanges which endpoint of the supplied tail maps to the left. -/
theorem fraction_cell (ds : List ℕ+) (w : List Bool) :
    let I := cell (encode ds w)
    let J := cell w
    I.left = fraction ds (if (ofDigits ds).reversed then J.right else J.left) ∧
    I.right = fraction ds (if (ofDigits ds).reversed then J.left else J.right) := by
  dsimp only
  have inj := CarryCells.questionMark_strict.injOn
  cases h : (ofDigits ds).reversed <;> constructor
  · apply inj (left_mem _) (fraction_mem ds (left_mem _))
    rw [qleft, conjugate ds (left_mem _), qleft, address_action, h]; rfl
  · apply inj (right_mem _) (fraction_mem ds (right_mem _))
    rw [qright, conjugate ds (right_mem _), qright, address_action, h]; rfl
  · apply inj (left_mem _) (fraction_mem ds (right_mem _))
    rw [qleft, conjugate ds (right_mem _), qright, address_action, h]; simp
  · apply inj (right_mem _) (fraction_mem ds (left_mem _))
    rw [qright, conjugate ds (left_mem _), qleft, address_action, h]; simp

/-- The exact dyadic cell of a completed list and h additional letters in the open run. -/
theorem open_cell (ds : List ℕ+) (h : ℕ) :
    let P := ofDigits ds
    let w := encode ds (List.replicate h false)
    let s : ℝ := P.reversed.toNat
    (questionMark (cell w).left, questionMark (cell w).right) =
      (P.origin - s * weight w.length, P.origin + (1-s) * weight w.length) := by
  have zeros (t : ℝ) : binary (List.replicate h false) t = weight h * t := by
    simpa only [List.append_nil, binary_nil] using binary_zeroes h [] t
  simp only [qleft, qright, address_action, zeros, encode_length, List.length_replicate,
    weight_add, Action.apply]
  cases side : (ofDigits ds).reversed <;> simp [sign]
  ring

theorem issue_digit (ds : List ℕ+) (a : ℕ+) :
    let P := ofDigits ds
    let R := ofDigits (ds ++ [a])
    R.origin = P.origin + sign P.reversed * (2 * weight (P.duration + a)) ∧
    R.duration = P.duration + a ∧ R.reversed = !P.reversed := by
  rw [ofDigits_append]
  dsimp [ofDigits, Action.compose, Action.apply, digit, identity, sign]
  rw [weight_add]
  cases (ofDigits ds).reversed <;> simp <;> ring

/-- A charge table for the resolved-rate layer and the preceding rate letter. -/
def changeCharge : Reader.Charge Bool := fun i s b =>
  ((b.toNat : ℝ) - s.toNat) * weight i

def remember (_ : ℕ) (_ b : Bool) : Bool := b

def total (w : List Bool) : ℝ := Reader.run remember changeCharge 0 false w

private theorem remembered (w : List Bool) (i : ℕ) (s : Bool) :
    Reader.stateAfter remember i s w = w.getLastD s := by
  induction w generalizing i s with
  | nil => rfl
  | cons b w ih => simpa only [Reader.stateAfter, remember, List.getLastD_cons] using ih (i + 1) b

theorem total_snoc (w : List Bool) (b : Bool) :
    total (w ++ [b]) = total w + changeCharge w.length (w.getLastD false) b := by
  simp [total, Reader.run_snoc, remembered]

theorem total_endpoint (w : List Bool) :
    total w = value w + ((w.getLastD false).toNat : ℝ) * weight w.length := by
  induction w using List.reverseRecOn with
  | nil => simp [total, Reader.run, value, Reader.address]
  | append_singleton w b ih =>
    rw [total_snoc, ih, value_snoc, List.getLastD_concat, List.length_append, List.length_singleton]
    simp only [changeCharge, weight_succ]
    rw [weight, one_div_pow, pow_succ]
    ring

private theorem last_zero_prefix (n : ℕ) (w : List Bool) :
    (List.replicate n false ++ w).getLastD false = w.getLastD false := by
  induction n with
  | zero => simp
  | succ n ih => simpa only [List.replicate_succ, List.cons_append, List.getLastD_cons] using ih

private theorem last_prepend (a : ℕ+) (w : List Bool) :
    (prepend a w).getLastD false = !(w.getLastD false) := by
  rw [prepend, last_zero_prefix, List.getLastD_cons]
  exact List.getLastD_map (f := not) (a := false)

private theorem open_side (ds : List ℕ+) (h : ℕ) :
    (encode ds (List.replicate h false)).getLastD false = (ofDigits ds).reversed := by
  induction ds with
  | nil => simpa [encode, ofDigits, identity] using last_zero_prefix h []
  | cons a ds ih => rw [encode, last_prepend, ih]; simp [ofDigits, Action.compose, digit]

/-- The table run agrees with the signed sum even after more letters in the open run. -/
theorem open_total (ds : List ℕ+) (h : ℕ) :
    total (encode ds (List.replicate h false)) = (ofDigits ds).origin := by
  let w := encode ds (List.replicate h false)
  have lo := congrArg Prod.fst (open_cell ds h)
  change questionMark (cell w).left = _ at lo
  rw [questionMark_left] at lo
  rw [total_endpoint, open_side]
  change value w + _ = _
  rw [lo]
  ring

/-- The numerical event at an actual physical arrival, specialized from the carry receiver. -/
theorem carry_update (bit : ℕ → Bool) (n : ℕ) :
    let w := CarryCells.read bit n
    total (CarryCells.read bit (n+1)) = total w +
      if n+1 = (cell w).b + (cell w).d then changeCharge w.length (w.getLastD false) (bit n)
      else 0 := by
  simp only [CarryCells.read, CarryCells.update]
  split <;> simp [total_snoc]

/-- The open enclosure is strict for the actual irrational carry rate. -/
theorem carry_enclosure {θ : ℝ} (unit : θ ∈ Set.Ico 0 1) (irr : Irrational θ)
    {bit : ℕ → Bool} (bits : CarryCells.Produces θ bit) (N : ℕ) :
    let w := CarryCells.read bit N
    let s : ℝ := (w.getLastD false).toNat
    questionMark θ ∈ Set.Ioo (total w - s * weight w.length)
      (total w + (1-s) * weight w.length) := by
  let w := CarryCells.read bit N
  have inside := CarryCells.interior unit irr bits N
  have closed : θ ∈ Set.Icc 0 1 := ⟨unit.1, unit.2.le⟩
  have l := CarryCells.questionMark_strict (left_mem w) closed inside.1
  have r := CarryCells.questionMark_strict closed (right_mem w) inside.2
  rw [qleft] at l
  rw [qright] at r
  simp only [binary, mul_zero, add_zero, mul_one] at l r
  change questionMark θ ∈ Set.Ioo (total w - _) (total w + _)
  rw [total_endpoint]
  constructor <;> linarith

private theorem unary_unique (n m : ℕ) (u v : List Bool)
    (eq : List.replicate n false ++ true :: u = List.replicate m false ++ true :: v) :
    n = m ∧ u = v := by
  induction n generalizing m with
  | zero => cases m <;> simp_all [List.replicate_succ]
  | succ n ih =>
    cases m with
    | zero => simp [List.replicate_succ] at eq
    | succ m =>
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at eq
      obtain ⟨rfl, rfl⟩ := ih m eq
      exact ⟨rfl, rfl⟩

private theorem encode_unique (ds es : List ℕ+) (eq : encode ds [] = encode es []) : ds = es := by
  induction ds generalizing es with
  | nil =>
    cases es with
    | nil => rfl
    | cons a es =>
      have h := congrArg List.length eq
      rw [encode, encode, prepend_length] at h
      have := a.pos
      simp at h
      omega
  | cons a ds ih =>
    cases es with
    | nil =>
      have h := congrArg List.length eq
      rw [encode, encode, prepend_length] at h
      have := a.pos
      simp at h
    | cons b es =>
      have ⟨len, tailEq⟩ := unary_unique ((a : ℕ) - 1) ((b : ℕ) - 1) _ _ eq
      have hab : a = b := by
        apply Subtype.ext
        change (a : ℕ) = (b : ℕ)
        have ha := a.pos
        have hb := b.pos
        omega
      have tails := congrArg (List.map not) tailEq
      simp [List.map_map, Function.comp_def] at tails
      rw [hab, ih es tails]

/-- Equality as continuation operations is faithful on finite positive digit lists. -/
theorem ofDigits_injective : Function.Injective ofDigits := by
  intro ds es eq
  have len : (encode ds []).length = (encode es []).length := by rw [encode_length, encode_length, eq]
  have coord : binary (encode ds []) 0 = binary (encode es []) 0 := by
    rw [address_action, address_action, eq]
  have pos : (2 : ℝ) ^ (encode es []).length ≠ 0 := by positivity
  simp only [binary, mul_zero, add_zero, value, len, div_left_inj' pos] at coord
  apply encode_unique
  exact Reader.address_injective_at_length len (by exact_mod_cast coord)

/-- Terminal normalization a+1 ↔ a,1 reflects the free tail through zero. -/
theorem split_terminal (a : ℕ+) (t : ℝ) :
    (ofDigits [a, 1]).apply t = (ofDigits [a+1]).apply (-t) := by
  simp [ofDigits, Action.apply, Action.compose, identity, digit, sign, weight, pow_succ]
  ring

/-- Two terminal names agree on the point and duration and separate on the same next digit. -/
theorem half_controls :
    fraction [2] 0 = 1/2 ∧ fraction [1,1] 0 = 1/2 ∧
    (ofDigits [2]).duration = 2 ∧ (ofDigits [1,1]).duration = 2 ∧
    (∀ t, (ofDigits [2]).apply t = 1/2 - t/4 ∧ (ofDigits [1,1]).apply t = 1/2 + t/4) ∧
    fraction [2,2] 0 = 2/5 ∧ fraction [1,1,2] 0 = 3/5 ∧
    (ofDigits [2,2]).origin = 3/8 ∧ (ofDigits [1,1,2]).origin = 5/8 := by
  norm_num [fraction, ofDigits, Action.compose, Action.apply, identity, digit, sign, weight]
  intro t
  constructor <;> ring

/-- A supplied tail in the unit interval can displace the signed sum by at most one cell width. -/
theorem truncation (ds : List ℕ+) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    |questionMark (fraction ds x) - (ofDigits ds).origin| ≤ weight (ofDigits ds).duration := by
  have hq : questionMark x ∈ Set.Icc 0 1 := by
    constructor
    · rw [← questionMark_equal_children.1]
      exact questionMark_monotone (by norm_num) hx hx.1
    · rw [← questionMark_equal_children.2.1]
      exact questionMark_monotone hx (by norm_num) hx.2
  rw [conjugate ds hx, Action.apply, add_sub_cancel_left, abs_mul, abs_mul, abs_of_pos (weight_pos _),
    abs_of_nonneg hq.1]
  cases h : (ofDigits ds).reversed <;> simp [sign] <;>
    exact mul_le_of_le_one_right (weight_pos _).le hq.2

private theorem encode_more (ds : List ℕ+) (w v : List Bool) :
    encode ds (w ++ v) = encode ds w ++ (if (ofDigits ds).reversed then v.map not else v) := by
  induction ds with
  | nil => rfl
  | cons a ds ih =>
    simp only [encode, ih, prepend, List.map_append, List.cons_append, List.append_assoc,
      ofDigits, Action.compose, digit]
    rcases Bool.dichotomy (ofDigits ds).reversed with side | side <;>
      simp [side, List.map_map, Function.comp_def]

/-- A complete report includes every closure through the indicated tick. Its unreported
part is a single open run, possibly with no additional resolved letters. -/
def CompleteAt (bit : ℕ → Bool) (N : ℕ) (ds : List ℕ+) : Prop :=
  ∃ h, CarryCells.read bit N = encode ds (List.replicate h false)

/-- Feed the open-run quotient using completed digits, base denominators and the physical
horizon. Natural subtraction truncates at zero before integer division. -/
theorem evaluate_report {θ : ℝ} (unit : θ ∈ Set.Ico 0 1) {bit : ℕ → Bool}
    (bits : CarryCells.Produces θ bit) {N : ℕ} {ds : List ℕ+} (report : CompleteAt bit N ds) :
    let P := ofDigits ds
    let I := cell (encode ds [])
    let s := if P.reversed then I.d else I.b
    let v := if P.reversed then I.b else I.d
    let w := CarryCells.read bit N
    total w = P.origin ∧ w.length = P.duration + (N - v) / s := by
  obtain ⟨h, word⟩ := report
  simp only [word, open_total, encode_length, List.length_replicate, true_and, Nat.add_right_inj]
  let P := ofDigits ds
  let I := cell (encode ds [])
  have same : encode ds (List.replicate h false) = encode ds [] ++ List.replicate h P.reversed := by
    have join := encode_more ds [] (List.replicate h false)
    cases side : P.reversed <;> simpa [P, side, List.map_replicate] using join
  obtain ⟨_, lo, hi, cut⟩ := CarryCells.read_cell unit bits N
  rw [word, same, CarryRateDigits.run_cell] at lo hi cut
  have positive : 0 < I.b ∧ 0 < I.d := pos _
  cases side : P.reversed
  · change h = (N - I.d) / I.b
    simp only [side, Bool.false_eq_true, if_false] at hi cut
    exact (CarryRateDigits.open_run_length positive.2 positive.1 hi (by
      change N < I.b + (I.d + h*I.b) at cut
      rw [Nat.succ_mul]; omega)).symm
  · change h = (N - I.b) / I.d
    simp only [side, if_true] at lo cut
    exact (CarryRateDigits.open_run_length positive.1 positive.2 lo (by
      change N < I.b + h*I.d + I.d at cut
      rw [Nat.succ_mul]; omega)).symm

private theorem stage_side {θ : ℝ} (unit : θ ∈ Set.Ioo 0 1) (irr : Irrational θ) (i : ℕ) :
    let S := CarryRateDigits.stage θ i
    S.word.getLastD false = !S.keepRight := by
  cases i with
  | zero =>
    simpa [CarryRateDigits.stage, CarryRateDigits.first] using last_zero_prefix (⌊θ⁻¹⌋₊ - 1) []
  | succ i =>
    let R := CarryRateDigits.stage θ i
    have ok : R.Valid θ := CarryRateDigits.stage_valid unit irr i
    have hn := (Nat.one_le_floor_iff R.tail).mpr ok.1.le
    change (R.word ++ List.replicate ⌊R.tail⌋₊ R.keepRight).getLastD false = !(!R.keepRight)
    generalize hd : ⌊R.tail⌋₊ = n at hn ⊢
    cases n with
    | zero => omega
    | succ k => simp [List.replicate_succ', ← List.append_assoc]

/-- The ordinary CF stage earns its signed charge exactly at its physical closure. -/
theorem earned_charge {θ : ℝ} (unit : θ ∈ Set.Ioo 0 1) (irr : Irrational θ) (i : ℕ)
    {bit : ℕ → Bool} (bits : CarryCells.Produces θ bit) :
    let S := CarryRateDigits.stage θ i
    let q := (cell S.word).b + (cell S.word).d
    total (CarryCells.read bit q) - total (CarryCells.read bit (q-1)) =
      (if S.keepRight then 1 else -1) * weight S.word.length := by
  let S := CarryRateDigits.stage θ i
  have ok : S.Valid θ := CarryRateDigits.stage_valid unit irr i
  obtain ⟨before, after⟩ := CarryRateDigits.digit_closure ok bits
  dsimp only
  rw [before, after, total_snoc, stage_side unit irr i]
  change _ + changeCharge S.word.length (!S.keepRight) S.keepRight - _ =
    (if S.keepRight then 1 else -1) * weight S.word.length
  cases S.keepRight <;> simp [changeCharge]

def weightedDigit (r : ℝ) (a : ℕ+) (t : ℝ) : ℝ := r ^ ((a : ℕ) - 1) - r ^ (a : ℕ) * t

/-- Under normalized geometric state weights, the two tested terminal names agree only
at dyadic scaling. This compares interpretations on the same symbol tape. -/
theorem alternate_weight (r : ℝ) :
    weightedDigit r 2 0 = weightedDigit r 1 (weightedDigit r 1 0) ↔ r = 1/2 := by
  norm_num [weightedDigit]
  constructor <;> intro h <;> linarith

theorem duration_sign (ds : List ℕ+) :
    (ofDigits ds).duration = (ds.map (fun a => (a : ℕ))).sum ∧
      sign (ofDigits ds).reversed = (-1 : ℝ) ^ ds.length := by
  induction ds with
  | nil => simp [ofDigits, identity, sign]
  | cons a ds ih =>
    simp only [ofDigits, Action.compose, digit, sign_xor, ih.1, ih.2,
      List.length_cons, pow_succ]
    simp [sign, mul_comm]

/-- In units of 2^(1-S) the signed sum is an odd integer for every nonempty list. -/
theorem origin_units (ds : List ℕ+) :
    ∃ z : ℤ, (2 : ℝ) ^ (ofDigits ds).duration * (ofDigits ds).origin = 2 * z ∧
      (ds ≠ [] → Odd z) := by
  induction ds using List.reverseRecOn with
  | nil => exact ⟨0, by simp [ofDigits, identity], by simp⟩
  | append_singleton ds a ih =>
    obtain ⟨z, scaled, _⟩ := ih
    let P := ofDigits ds
    let e : ℤ := if P.reversed then -1 else 1
    have cast : (e : ℝ) = sign P.reversed := by cases h : P.reversed <;> simp [e, sign, h]
    obtain ⟨add, span, _⟩ := issue_digit ds a
    refine ⟨z * 2 ^ (a : ℕ) + e, ?_, ?_⟩
    · rw [span, add]
      change (2 : ℝ) ^ (P.duration + a) * (P.origin + sign P.reversed * (2 * weight (P.duration + a))) = _
      push_cast
      rw [cast, weight, one_div_pow]
      have norm : (2 : ℝ) ^ (P.duration + a) ≠ 0 := by positivity
      field_simp
      rw [pow_add]
      linear_combination (2 : ℝ) ^ (a : ℕ) * scaled
    · intro _
      apply Even.add_odd ((even_two.pow_of_ne_zero a.pos.ne').mul_left z)
      cases h : P.reversed
      · exact ⟨0, by simp [e, h]⟩
      · exact ⟨-1, by simp [e, h]⟩

/-- On genuine digit lists the exact terminal value already determines the duration. -/
theorem duration_of_origin {ds es : List ℕ+} (same : (ofDigits ds).origin = (ofDigits es).origin) :
    (ofDigits ds).duration = (ofDigits es).duration := by
  suffices no : ∀ (u v : List ℕ+), (ofDigits u).origin = (ofDigits v).origin →
      ¬ (ofDigits u).duration < (ofDigits v).duration by
    exact le_antisymm (le_of_not_gt (no es ds same.symm)) (le_of_not_gt (no ds es same))
  intro u v equal lt
  obtain ⟨p, hp, _⟩ := origin_units u
  obtain ⟨q, hq, odd⟩ := origin_units v
  have nonempty : v ≠ [] := by rintro rfl; exact (Nat.not_lt_zero _ lt)
  let k := (ofDigits v).duration - (ofDigits u).duration
  have sum : (ofDigits u).duration + k = (ofDigits v).duration := Nat.add_sub_of_le lt.le
  have pos : 0 < k := Nat.sub_pos_of_lt lt
  rw [← sum, pow_add, ← equal] at hq
  have real_eq : (q : ℝ) = p * (2 : ℝ)^k := by
    linear_combination ((2 : ℝ)^k * hp - hq) / 2
  have integer_eq : q = p * (2 : ℤ)^k := by exact_mod_cast real_eq
  obtain ⟨j, hj⟩ := odd nonempty
  obtain ⟨i, hi⟩ := (show Even (p * (2 : ℤ)^k) from (even_two.pow_of_ne_zero pos.ne').mul_left p)
  omega

theorem same_action_iff {ds es : List ℕ+} :
    ofDigits ds = ofDigits es ↔ (ofDigits ds).origin = (ofDigits es).origin ∧
      (ofDigits ds).reversed = (ofDigits es).reversed := by
  constructor
  · intro h; rw [h]; exact ⟨rfl, rfl⟩
  · rintro ⟨origin, direction⟩
    exact Action.ext origin (duration_of_origin origin) direction

/-- Under the proposed observation floor(2*output), digits 3 and 4 agree on every tail.
One extra bit already distinguishes their terminal readings. -/
theorem fixed_precision_control :
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ⌊2 * (digit 3).apply t⌋ = 0 ∧ ⌊2 * (digit 4).apply t⌋ = 0) ∧
    ⌊4 * (digit 3).apply 0⌋ = 1 ∧ ⌊4 * (digit 4).apply 0⌋ = 0 := by
  constructor
  · intro t ht
    constructor <;> apply Int.floor_eq_iff.mpr <;>
      norm_num [digit, Action.apply, sign, weight] <;> constructor <;> linarith [ht.1, ht.2]
  · norm_num [digit, Action.apply, sign, weight]

/-- At a common physical tick, the exact action of all digits issued so far determines the
entire resolved rate address, including the unfinished run, across valid carry streams. -/
theorem same_complete_action {θ φ : ℝ} (unit : θ ∈ Set.Ico 0 1) (unit' : φ ∈ Set.Ico 0 1)
    {bit bit' : ℕ → Bool} (bits : CarryCells.Produces θ bit) (bits' : CarryCells.Produces φ bit')
    {N : ℕ} {ds es : List ℕ+} (left : CompleteAt bit N ds) (right : CompleteAt bit' N es)
    (same : ofDigits ds = ofDigits es) : CarryCells.read bit N = CarryCells.read bit' N := by
  obtain rfl := ofDigits_injective same
  have len := (evaluate_report unit bits left).2.trans (evaluate_report unit' bits' right).2.symm
  obtain ⟨h, hw⟩ := left
  obtain ⟨h', hw'⟩ := right
  rw [hw, hw'] at len ⊢
  simp only [encode_length, List.length_replicate, Nat.add_right_inj] at len
  rw [len]

end Landfall.ChangeEvaluation
