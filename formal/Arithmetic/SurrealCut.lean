import Arithmetic.SignName

/-! What all native comparisons identify in the sign tree and in ordered fields. -/

namespace Landfall.SurrealCut

open SignName
open scoped Ordinal
noncomputable section

/-- Turn right precisely when the dyadic midpoint's integer square is below the boundary. -/
def turn (m j : ℕ) : Bool := !SquareCarry.carry (m + 1) (2 ^ (m + 1) + (2 * j + 1))

def cell : ℕ → ℕ
  | 0 => 0
  | m + 1 => 2 * cell m + (turn m (cell m)).toNat

private theorem cell_bound (m : ℕ) : cell m < 2 ^ m := by
  induction m with
  | zero => decide
  | succ m ih =>
    simp only [cell, pow_succ]
    cases turn m (cell m) <;> simp [Bool.toNat] <;> omega

private theorem even_edge (m j : ℕ) : SquareCarry.edge (m + 1) (2 * j) = SquareCarry.edge m j := by
  simp [SquareCarry.edge, pow_succ]
  ring

/-- Each comparison uses an integer square. Its chosen open bracket contains the real root. -/
theorem square_walk_brackets (m : ℕ) :
    SquareCarry.edge m (cell m) < Real.sqrt 2 ∧ Real.sqrt 2 < SquareCarry.edge m (cell m + 1) := by
  induction m with
  | zero =>
    norm_num [cell, SquareCarry.edge]
    exact Real.lt_sqrt_of_sq_lt (by norm_num)
  | succ m ih =>
    have ne := SquareCarry.edge_ne_mark (m + 1) (2 * cell m + 1)
    have ht : turn m (cell m) = true ↔ SquareCarry.edge (m + 1) (2 * cell m + 1) < Real.sqrt 2 := by
      simp [turn, SquareCarry.carry_at_edge, SquareCarry.cutBit]
    cases h : turn m (cell m)
    · have side : Real.sqrt 2 < SquareCarry.edge (m + 1) (2 * cell m + 1) := lt_of_le_of_ne
        (by simpa [h] using ht) ne.symm
      simpa only [cell, h, Bool.toNat_false, Nat.add_zero, even_edge] using And.intro ih.1 side
    · have upper := even_edge m (cell m + 1)
      rw [show 2 * (cell m + 1) = 2 * cell m + 1 + 1 by omega] at upper
      simpa only [cell, h, Bool.toNat_true, upper] using And.intro (ht.mp h) ih.2

def stream : ℕ → Bool
  | 0 => true
  | 1 => true
  | 2 => false
  | n + 3 => turn n (cell n)

def root : Name := ⟨Ordinal.omega0, fun i => stream (natIndex i.val)⟩

/-- Exactly the same first ω signs, followed by a plus at position ω. -/
def plus : Name :=
  ⟨Ordinal.omega0 + 1, fun i => if i.val = Ordinal.omega0 then true else stream (natIndex i.val)⟩

private theorem root_at (n : ℕ) : digit root n = polarity (stream n) := by
  simp [digit, root, Ordinal.natCast_lt_omega0]

private theorem plus_at (n : ℕ) : digit plus n = polarity (stream n) := by
  have h := Ordinal.natCast_lt_omega0.{0} n
  simp [digit, plus, h.ne, h.le]

private theorem same_before_omega (i : Ordinal) (hi : i < Ordinal.omega0) :
    digit root i = digit plus i := by
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hi
  exact (root_at n).trans (plus_at n).symm

theorem plus_extends_root : Initial root plus ∧ root.length = Ordinal.omega0 ∧
    plus.length = Ordinal.omega0 + 1 ∧ digit plus Ordinal.omega0 = 1 := by
  refine ⟨⟨(Order.lt_succ _).le, same_before_omega⟩, rfl, rfl, ?_⟩
  simp [digit, plus, polarity]

theorem root_lt_plus : key root < key plus := by
  refine ⟨Ordinal.omega0, same_before_omega, ?_⟩
  change digit root Ordinal.omega0 < digit plus Ordinal.omega0
  simp [digit, root, plus, polarity]

/-- Even a strict comparison in either direction with any completed finite
name is decided before the extra sign. This includes dyadics outside the binade. -/
theorem finite_comparisons (w : List Bool) :
    (key (finite w) < key root ↔ key (finite w) < key plus) ∧
    (key root < key (finite w) ↔ key plus < key (finite w)) := by
  classical
  have diff : ∃ n : ℕ, digit (finite w) n ≠ digit root n := by
    refine ⟨w.length, ?_⟩
    rw [root_at]
    cases stream w.length <;> simp_all [digit, finite, polarity]
  let n := Nat.find diff
  have dn : digit (finite w) n ≠ digit root n := Nat.find_spec diff
  have agree := same_before_omega n (Ordinal.natCast_lt_omega0 n)
  have earlier (i : Ordinal) (hi : i < (n : Ordinal)) : digit (finite w) i = digit root i := by
    obtain ⟨k, rfl⟩ := Ordinal.eq_natCast_of_le_natCast hi.le
    exact not_ne_iff.mp (Nat.find_min diff (by exact_mod_cast hi))
  have earlier' (i : Ordinal) (hi : i < (n : Ordinal)) : digit (finite w) i = digit plus i :=
    (earlier i hi).trans (same_before_omega i (hi.trans (Ordinal.natCast_lt_omega0 n)))
  rcases lt_or_gt_of_ne dn with lt | gt
  · have left : key (finite w) < key root := ⟨n, earlier, lt⟩
    have right := left.trans root_lt_plus
    exact ⟨iff_of_true left right, iff_of_false (lt_asymm left) (lt_asymm right)⟩
  · have right : key plus < key (finite w) :=
      ⟨n, fun i hi => (earlier' i hi).symm, show digit plus n < digit (finite w) n by rwa [← agree]⟩
    have left := root_lt_plus.trans right
    exact ⟨iff_of_false (lt_asymm left) (lt_asymm right), iff_of_true left right⟩

private theorem stream_prefix (x : Name) (hx : ∀ n : ℕ, digit x n = polarity (stream n)) (m : ℕ) :
    Prefix (node m (cell m)) x := by
  induction m with
  | zero =>
    intro n hn
    change n < 3 at hn
    interval_cases n <;> exact hx _
  | succ m ih =>
    have len := node_length m (cell m)
    have last := hx (m + 3)
    change digit x (↑(m + 3) : Ordinal) = polarity (turn m (cell m)) at last
    rw [← len] at last
    cases h : turn m (cell m) <;> simp only [cell, h, Bool.toNat_false, Nat.add_zero,
      Bool.toNat_true, node_even, node_odd, prefix_snoc] <;> exact ⟨ih, h ▸ last⟩

private theorem vertex_rising (m : ℕ) {j k : ℕ} (jk : j < k) (hk : k ≤ 2 ^ m) :
    key (finite (vertex m j)) < key (finite (vertex m k)) := by
  induction k with
  | zero => omega
  | succ k ih =>
    have adjacent := (simplest_midpoint m k (by omega)).1
    have lt := adjacent.1.trans adjacent.2
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ jk) with rfl | h
    · exact lt
    · exact (ih h (by omega)).trans lt

private theorem vertex_mono (m : ℕ) {j k : ℕ} (jk : j ≤ k) (hk : k ≤ 2 ^ m) :
    key (finite (vertex m j)) ≤ key (finite (vertex m k)) := by
  rcases eq_or_lt_of_le jk with rfl | h
  · exact le_rfl
  · exact (vertex_rising m h hk).le

/-- The same tie-to-upper bit as the native squaring carry, queried on a sign name. -/
def Matches (x : Name) : Prop :=
  ∀ m (j : Fin (2 ^ m)), decide (key x ≤ key (finite (vertex m j))) = SquareCarry.carry m (2 ^ m + j.val)

private theorem matches_iff (x : Name) :
    Matches x ↔ ∀ m (j : Fin (2 ^ m)),
      key x ≤ key (finite (vertex m j)) ↔ Real.sqrt 2 ≤ SquareCarry.edge m j := by
  simp [Matches, SquareCarry.carry_at_edge, SquareCarry.cutBit]

private theorem matches_of_walk {x : Name} (hx : ∀ m, Prefix (node m (cell m)) x) : Matches x := by
  apply (matches_iff _).mpr
  intro m j
  have bracket := (bracket_iff _ _ (cell_bound m) x).mpr (hx m)
  have real := square_walk_brackets m
  by_cases h : j.val ≤ cell m
  · have low := (vertex_mono m h (cell_bound m).le).trans_lt bracket.1
    have lowR := ((SquareCarry.edge_strict m).monotone h).trans_lt real.1
    exact ⟨fun bad => (low.not_ge bad).elim, fun bad => (lowR.not_ge bad).elim⟩
  · have h' : cell m + 1 ≤ j.val := by omega
    have hi := bracket.2.le.trans (vertex_mono m h' j.isLt.le)
    have hiR := real.2.le.trans ((SquareCarry.edge_strict m).monotone h')
    exact iff_of_true hi hiR

theorem root_matches : Matches root := matches_of_walk (stream_prefix root root_at)
theorem plus_matches : Matches plus := matches_of_walk (stream_prefix plus plus_at)

private theorem refine_vertex (m j d : ℕ) : vertex (m + d) (j * 2 ^ d) = vertex m j := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, ← Nat.mul_assoc, Nat.mul_comm _ 2]
    exact (vertex_even _ _).trans ih

private theorem refine_edge (m j d : ℕ) : SquareCarry.edge (m + d) (j * 2 ^ d) = SquareCarry.edge m j := by
  simp [SquareCarry.edge, pow_add, mul_div_mul_right _ _ (by positivity : (2 : ℝ) ^ d ≠ 0)]

/-- A comparison between two finite dyadic names agrees with arithmetic across grid depths. -/
theorem vertices_order {m n j k : ℕ} (hk : k ≤ 2 ^ n)
    (h : SquareCarry.edge m j < SquareCarry.edge n k) :
    key (finite (vertex m j)) < key (finite (vertex n k)) := by
  rw [← refine_edge m j n, ← refine_edge n k m, Nat.add_comm n m] at h
  have jk := (SquareCarry.edge_strict (m + n)).lt_iff_lt.mp h
  rw [← refine_vertex m j n, ← refine_vertex n k m, Nat.add_comm n m]
  apply vertex_rising _ jk
  rw [Nat.add_comm, pow_add]
  exact Nat.mul_le_mul_right _ hk

/-- Binary order answers already force every finite sign of the square-generated path.
A separate native probe strictly inside the upper endpoint resolves a possible tie. -/
theorem root_simplest {x : Name} (hx : Matches x) : Initial root x := by
  have same := (matches_iff _).mp hx
  have path (m : ℕ) : Prefix (node m (cell m)) x := by
    apply (bracket_iff _ _ (cell_bound m) _).mp
    obtain ⟨lo, hi⟩ := square_walk_brackets m
    let j : Fin (2 ^ m) := ⟨_, cell_bound m⟩
    have lower : key (finite (vertex m (cell m))) < key x :=
      lt_of_not_ge (fun h => lo.not_ge ((same m j).mp h))
    have ceiling : SquareCarry.edge m (cell m + 1) ≤ 2 := calc
      _ ≤ SquareCarry.edge m (2 ^ m) := (SquareCarry.edge_strict m).monotone (cell_bound m)
      _ = 2 := by simp [SquareCarry.edge]; norm_num
    have one : (1 : ℝ) ≤ Real.sqrt 2 := by norm_num
    obtain ⟨d, i, rlt, ilt⟩ := SquareCarry.native_between one hi ceiling
    exact ⟨lower, ((same d i).mpr rlt.le).trans_lt (vertices_order (cell_bound m) ilt)⟩
  have extend (m : ℕ) := initial_of_prefix (path m)
  constructor
  · change Ordinal.omega0 ≤ x.length
    apply Ordinal.omega0_le.mpr
    intro n
    have h := (extend n).1
    change ((node n (cell n)).length : Ordinal) ≤ x.length at h
    rw [node_length] at h
    apply le_trans _ h
    exact_mod_cast (show n ≤ n + 3 by omega)
  · intro i hi
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hi
    have len : n < (node n (cell n)).length := by rw [node_length]; omega
    exact ((stream_prefix root root_at n) n len).trans ((path n) n len).symm

theorem unique_at_omega {x : Name} (hx : Matches x) :
    x.length ≤ Ordinal.omega0 ↔ x = root := by
  exact ⟨fun le => (eq_of_initial (root_simplest hx) le).symm, fun eq => eq ▸ le_rfl⟩

/-- One fixed strictly larger sign name passes every finite native probe, while the real
root's name is an initial segment of every name passing those probes. -/
theorem fixed_wrong_sign_name : key root < key plus ∧ Matches root ∧ Matches plus ∧
    ∀ x, Matches x → Initial root x := ⟨root_lt_plus, root_matches, plus_matches, fun _ => root_simplest⟩

section FieldExtension

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Separate arithmetic experiment in an ordered extension of the reals. -/
theorem infinitesimal_square (ι : ℝ →+* K) (order : StrictMono ι) (η : K)
    (pos : 0 < η) (small : ∀ t : ℝ, 0 < t → η < ι t) :
    (∀ m (j : Fin (2 ^ m)), (ι (Real.sqrt 2) + η ≤ ι (SquareCarry.edge m j) ↔ Real.sqrt 2 ≤ SquareCarry.edge m j)) ∧
    2 < (ι (Real.sqrt 2) + η) ^ 2 := by
  constructor
  · intro m j
    constructor
    · intro h
      exact order.le_iff_le.mp ((le_add_of_nonneg_right pos.le).trans h)
    · intro h
      have hl := lt_of_le_of_ne h (SquareCarry.edge_ne_mark m j).symm
      have step := small _ (sub_pos.mpr hl)
      rw [map_sub] at step
      exact (lt_sub_iff_add_lt'.mp step).le
  · have rpos : 0 < ι (Real.sqrt 2) := by simpa using order (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))
    have sq : (ι (Real.sqrt 2)) ^ 2 = 2 := by
      rw [← map_pow, Real.sq_sqrt (by norm_num), map_ofNat]
    rw [← sq]
    exact pow_lt_pow_left₀ (lt_add_of_pos_right _ pos) rpos.le (by decide)

end FieldExtension
end
end Landfall.SurrealCut
