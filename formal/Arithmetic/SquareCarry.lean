import Arithmetic.SixBitProbes

namespace Landfall.SquareCarry

/-- The numerator includes the leading 1 of the significand. -/
def carry (m a : ℕ) : Bool := decide (2 ^ (2 * m + 1) ≤ a ^ 2)

noncomputable def cutBit (s x : ℝ) : Bool := decide (s ≤ x)

noncomputable def point (m a : ℕ) : ℝ := (a : ℝ) / 2 ^ m

theorem carry_eq_cutBit (m a : ℕ) : carry m a = cutBit (Real.sqrt 2) (point m a) := by
  unfold carry cutBit point
  apply decide_eq_decide.mpr
  have hd : (0 : ℝ) < 2 ^ m := by positivity
  rw [Real.sqrt_le_left (by positivity)]
  rw [div_pow, le_div_iff₀ (sq_pos_of_pos hd)]
  have scale : (2 : ℝ) ^ (2 * m + 1) = 2 * ((2 : ℝ) ^ m) ^ 2 := by
    rw [Nat.mul_comm 2 m, pow_succ, pow_mul]; ring
  rw [← scale]
  exact_mod_cast Iff.rfl

theorem carry_iff_square (m a : ℕ) : carry m a = true ↔ 2 ≤ (point m a) ^ 2 := by
  rw [carry_eq_cutBit]
  simp only [cutBit, decide_eq_true_eq]
  exact Real.sqrt_le_left (by unfold point; positivity)

/-- Left endpoint for the integer encoded by a depth-m mantissa prefix. -/
noncomputable def edge (m j : ℕ) : ℝ := 1 + (j : ℝ) / 2 ^ m

def cylinder (m j : ℕ) : Set ℝ := Set.Ico (edge m j) (edge m (j + 1))

theorem point_edge (m j : ℕ) : point m (2 ^ m + j) = edge m j := by
  simp [point, edge, add_div]

theorem carry_at_edge (m j : ℕ) : carry m (2 ^ m + j) = cutBit (Real.sqrt 2) (edge m j) := by
  rw [carry_eq_cutBit, point_edge]

private theorem fold_address (bits : List Bool) (a : ℕ) :
    bits.foldl (fun n b => 2 * n + b.toNat) a = a * 2 ^ bits.length + Reader.address bits := by
  induction bits generalizing a with
  | nil => simp [Reader.address]
  | cons b bs ih =>
    change bs.foldl _ (2 * a + b.toNat) =
      a * 2 ^ (bs.length + 1) + bs.foldl _ (2 * 0 + b.toNat)
    rw [ih, ih, pow_succ]
    ring

theorem address_lt (bits : List Bool) : Reader.address bits < 2 ^ bits.length := by
  induction bits with
  | nil => decide
  | cons b bs ih =>
    change bs.foldl _ (2 * 0 + b.toNat) < 2 ^ (bs.length + 1)
    rw [fold_address, pow_succ]
    cases b <;> simp [Bool.toNat] <;> omega

/-- Every finite suffix, of any length, stays in its prefix's half-open cylinder. -/
theorem append_mem (pre rest : List Bool) :
    edge (pre ++ rest).length (Reader.address (pre ++ rest)) ∈
      cylinder pre.length (Reader.address pre) := by
  have ha : Reader.address (pre ++ rest) =
      Reader.address pre * 2 ^ rest.length + Reader.address rest := by
    simp only [Reader.address, List.foldl_append]
    exact fold_address _ _
  have hrest : (Reader.address rest : ℝ) < 2 ^ rest.length := by exact_mod_cast address_lt rest
  simp only [cylinder, Set.mem_Ico, edge, ha, List.length_append, pow_add, Nat.cast_add,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, add_le_add_iff_left,
    add_lt_add_iff_left]
  constructor
  · apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (Reader.address rest))
      (show (0 : ℝ) ≤ 2 ^ pre.length by positivity)]
  · apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    linarith only [mul_lt_mul_of_pos_right hrest (show (0 : ℝ) < 2 ^ pre.length by positivity)]

def wordCarry (u v : Bool) : Bool := carry 6 (64 + Reader.address (Reader.word u v))

theorem wordCarry_eq (u v : Bool) : wordCarry u v = u := by cases u <;> cases v <;> decide

/-- A certificate for *all* completions, independent of which suffix is tested. -/
theorem prefix_certificate (u : Bool) {x : ℝ}
    (hx : x ∈ cylinder 2 (Reader.address [u, u])) :
    (if u then 7 / 4 ≤ x else x < 5 / 4) ∧ cutBit (Real.sqrt 2) x = u := by
  have lo : (5 / 4 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hi : Real.sqrt 2 ≤ (7 / 4 : ℝ) := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  cases u <;> norm_num [cylinder, edge, Reader.address, Bool.toNat, List.foldl] at hx ⊢
  · exact ⟨hx.2, by simp [cutBit, not_le.mpr (hx.2.trans lo)]⟩
  · exact ⟨hx.1, by simp [cutBit, hi.trans hx.1]⟩

theorem all_suffixes (u : Bool) (suffix : List Bool) :
    let bits := [u, u] ++ suffix
    carry bits.length (2 ^ bits.length + Reader.address bits) = u ∧
      cutBit (3 / 2) (edge bits.length (Reader.address bits)) = u := by
  let bits := [u, u] ++ suffix
  have hx := append_mem [u, u] suffix
  obtain ⟨margin, cert⟩ := prefix_certificate u hx
  change carry bits.length _ = u ∧ cutBit (3 / 2) _ = u
  rw [carry_at_edge]
  refine ⟨cert, ?_⟩
  cases u
  · apply decide_eq_false
    exact not_le.mpr (lt_trans margin (by norm_num : (5 / 4 : ℝ) < 3 / 2))
  · apply decide_eq_true
    exact le_trans (by norm_num : (3 / 2 : ℝ) ≤ 7 / 4) margin

/-- Only the charge on layer 2 reads the supplied carry bit. State evolution is still mod-three. -/
structure EarlyCharges (R : Type) where
  ordinary : ℕ → Fin 3 → Bool → R
  delivered : Fin 3 → Bool → Bool → R

def earlyScore {R : Type} [AddZeroClass R] (w : EarlyCharges R) (supplied : Bool → Bool → Bool)
    (u v : Bool) : R :=
  Reader.run Reader.modThree (fun layer state bit =>
    if layer = 2 then w.delivered state (supplied u v) bit else w.ordinary layer state bit)
    0 0 (Reader.word u v)

def lookup {R : Type} [Zero R] (t : Bool → Bool → R) : EarlyCharges R :=
  ⟨fun _ _ _ => 0, fun _ supplied bit => t supplied bit⟩

theorem lookup_score {R : Type} [AddZeroClass R] (t : Bool → Bool → R) (supplied) (u v : Bool) :
    earlyScore (lookup t) supplied u v = t (supplied u v) v := by
  simp [earlyScore, lookup, Reader.run, Reader.word]

theorem early_exact (t : Table) : ∃ w, earlyScore w wordCarry = t := by
  exact ⟨lookup t, by funext u v; rw [lookup_score, wordCarry_eq]⟩

/-- The residue update is independent of layer, so folding it follows all six transitions. -/
def terminal (u v : Bool) : Fin 3 := (Reader.word u v).foldl (Reader.modThree 0) 0

theorem terminal_zero (u v : Bool) : terminal u v = 0 := by cases u <;> cases v <;> decide

/-- The final charge reads exactly the terminal state and the carry bit after all six emissions. -/
def lateScore (w : Reader.Charge (Fin 3)) (finalCharge : Fin 3 → Bool → ℝ) : Table :=
  fun u v => Reader.score w u v + finalCharge (terminal u v) (wordCarry u v)

theorem late_iff (t : Table) (τ : ℝ) :
    (∃ w h, Fits t (lateScore w h) τ) ↔ ∃ w, Fits t (Reader.score w) τ := by
  constructor
  · rintro ⟨w, h, fit⟩
    apply (Reader.canFit_sixBits_iff t τ).mpr
    let c : Charges := ⟨fun u => w 0 0 u + w 1 (Reader.modThree 0 0 u) u + h 0 u,
      fun v => Reader.run Reader.modThree w 2 0 [v, v, v, v]⟩
    refine ⟨c, fun u v => ?_⟩
    have eq : lateScore w h u v = c.score u v := by
      rw [lateScore, terminal_zero, wordCarry_eq, Reader.score_split]
      dsimp [Charges.score, c]; ring
    rw [← eq]
    exact fit u v
  · rintro ⟨w, hw⟩
    exact ⟨w, fun _ _ => 0, by simpa [Fits, lateScore] using hw⟩

theorem late_optimum (τ : ℝ) :
    (∃ w h, Fits sixTarget (lateScore w h) τ) ↔ Real.logb 2 (553 / 508) / 4 ≤ τ :=
  (late_iff _ _).trans (sixBit_optimum _)

/-- Control for the late interface: explicitly replay the last input bit at the final emission. -/
theorem late_with_last_bit (t : Table) :
    ∃ (w : Reader.Charge (Fin 3)) (finalCharge : Fin 3 → Bool → Bool → ℝ), ∀ u v,
      Reader.score w u v + finalCharge (terminal u v) (wordCarry u v)
        ((Reader.word u v).getLastD false) = t u v := by
  refine ⟨fun _ _ _ => 0, fun _ supplied lastBit => t supplied lastBit, ?_⟩
  intro u v
  simp [Reader.score, Reader.run, Reader.word, wordCarry_eq]

noncomputable def wordCut (s : ℝ) (u v : Bool) : Bool :=
  cutBit s (edge 6 (Reader.address (Reader.word u v)))

theorem midpoint_wordCut (u v : Bool) : wordCut (3 / 2) u v = u := by
  cases u <;> cases v <;>
    norm_num [wordCut, cutBit, edge, Reader.address, Reader.word, List.foldl, Bool.toNat]

theorem midpoint_exact (t : Table) : ∃ w, earlyScore w (wordCut (3 / 2)) = t := by
  exact ⟨lookup t, by funext u v; rw [lookup_score, midpoint_wordCut]⟩

theorem probe91 : carry 6 91 = true ∧ cutBit (3 / 2) (point 6 91) = false := by
  constructor
  · decide
  · norm_num [cutBit, point]

theorem rational_cut_six (j : Fin 64) :
    cutBit (181 / 128) (edge 6 j) = carry 6 (64 + j.val) := by
  change _ = carry 6 (2 ^ 6 + j.val)
  rw [carry_at_edge]
  unfold cutBit
  apply decide_eq_decide.mpr
  simpa [edge, show (2 : ℝ) ^ 6 = 64 by norm_num] using (not_congr (sixBit_same_cutBit.2 j)).symm

theorem probe181 : 181 ^ 2 < (2 ^ 15 : ℕ) ∧ carry 7 181 = false ∧
    cutBit (181 / 128) (point 7 181) = true := by
  exact ⟨by decide, by decide, by norm_num [cutBit, point]⟩

end Landfall.SquareCarry
