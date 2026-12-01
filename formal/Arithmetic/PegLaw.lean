import Arithmetic.Registered
import Arithmetic.Suffix

/-! Depth is e+1. The N = 2^e cells of a ticket are counted forward on the 2N-cell circle. -/
namespace Landfall.PegLaw

abbrev Cell (e : ℕ) := Fin (2^(e+1))

def half (e : ℕ) : Cell e := ⟨2^e, by
  have : 0 < 2^e := by positivity
  rw [pow_succ]
  omega⟩

def challenge {e : ℕ} (j : Cell e) : Cell e := half e - j

theorem challenge_involutive (e : ℕ) : Function.Involutive (challenge (e := e)) := by
  intro j
  simp [challenge]

def window {e : ℕ} (j k : Cell e) : Bool := decide ((k - j).val < 2^e)

noncomputable def phaseCell (e : ℕ) (z : ℝ) : Cell e :=
  ⟨Reader.address (Pulse.receive (e+1) z), by
    simpa [Pulse.receive, Pulse.word_length] using Eve.address_lt (Pulse.receive (e+1) z)⟩

theorem phase_cell_iff {e : ℕ} (z : ℝ) (k : Cell e) :
    phaseCell e z = k ↔ Int.fract z ∈ Set.Ico (k.val / (2 : ℝ)^(e+1))
      ((k.val + 1) / (2 : ℝ)^(e+1)) := by
  have pos : 0 < (2 : ℝ)^(e+1) := by positivity
  rw [Fin.ext_iff]
  simp only [phaseCell, Pulse.receive, (Pulse.word_floor ⟨Int.fract_nonneg z, Int.fract_lt_one z⟩ _).2,
    Nat.floor_eq_iff (mul_nonneg pos.le (Int.fract_nonneg z)), Set.mem_Ico,
    div_le_iff₀ pos, lt_div_iff₀ pos, mul_comm (Int.fract z)]

theorem cell_at_peg {e : ℕ} (k : Cell e) : phaseCell e (Registered.peg (e+1) k) = k := by
  apply (phase_cell_iff ..).mpr
  have pos : 0 < (2 : ℝ)^(e+1) := by positivity
  have bound : (k.val : ℝ) < (2 : ℝ)^(e+1) := by exact_mod_cast k.isLt
  unfold Registered.peg
  rw [Int.fract_eq_self.mpr ⟨by positivity, (div_lt_one pos).mpr bound⟩]
  exact ⟨le_rfl, div_lt_div_of_pos_right (by linarith) pos⟩

private theorem upper_after_half {e : ℕ} (k : Cell e) :
    2^e ≤ (k + half e).val ↔ k.val < 2^e := by
  have bound : k.val < 2^e * 2 := lt_of_lt_of_eq k.isLt (pow_succ ..)
  rw [Fin.val_add_eq_ite]
  change 2^e ≤ (if 2^(e+1) ≤ k.val + 2^e then _ else _) ↔ _
  simp only [half, pow_succ]
  split <;> omega

theorem read_window {e : ℕ} (j : Cell e) (z : ℝ) :
    Registered.read 1 (e+1) (challenge j) z = [window j (phaseCell e z)] := by
  rw [Registered.read_from_word]
  change [decide (2^e ≤ (phaseCell e z + (half e - j)).val)] = _
  simp only [show phaseCell e z + (half e - j) = (phaseCell e z - j) + half e by abel,
    upper_after_half, window]

open Fin.NatCast in
theorem read_yes_iff {e : ℕ} (j : Cell e) (z : ℝ) :
    Registered.read 1 (e+1) (challenge j) z = [true] ↔
      ∃ t : Fin (2^e), phaseCell e z = j + (t.val : Cell e) := by
  simp only [read_window, List.cons.injEq, and_true, window, decide_eq_true_eq]
  constructor
  · intro h
    exact ⟨⟨_, h⟩, by simp⟩
  · rintro ⟨t, eq⟩
    have bound : t.val < 2^(e+1) := t.isLt.trans (half e).isLt
    simp [eq, Nat.mod_eq_of_lt bound]

noncomputable def answer {e : ℕ} (peg : Cell e) (z : ℝ) :=
  (Registered.read 1 (e+1) peg z).headD false

@[simp] theorem answer_window {e : ℕ} (j : Cell e) (z : ℝ) :
    answer (challenge j) z = window j (phaseCell e z) := by simp [answer, read_window]

theorem vector_iff {e : ℕ} (x y : ℝ) :
    (∀ j : Cell e, answer (challenge j) x = answer (challenge j) y) ↔ phaseCell e x = phaseCell e y := by
  constructor
  · intro h
    have reads (peg : Cell e) : Registered.read 1 (e+1) peg x = Registered.read 1 (e+1) peg y := by
      obtain ⟨j, rfl⟩ := (challenge_involutive e).surjective peg
      rw [read_window, read_window]
      exact congrArg (fun b : Bool => [b]) (by simpa only [answer_window] using h j)
    have eq := (Registered.registered_iff x y 1 (e+1) (by decide)).mp reads
    rw [max_eq_right (by omega : 1 ≤ e+1)] at eq
    exact Fin.ext (congrArg Reader.address eq)
  · intro eq j
    simp only [answer_window, eq]

private theorem neg_half (e : ℕ) : -half e = half e := by
  apply neg_eq_of_add_eq_zero_left
  apply Fin.ext
  rw [Fin.val_add]
  simp [half, pow_succ, Nat.mul_two]

theorem opposite_window {e : ℕ} (j k : Cell e) :
    window (j + half e) k = !window j k := by
  unfold window
  rw [show k - (j + half e) = (k - j) + half e by
    rw [sub_add_eq_sub_sub, sub_eq_add_neg (k - j), neg_half]]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
  have := upper_after_half (k-j)
  omega

private theorem crosses_start {e : ℕ} (r : Cell e) :
    (decide ((r+1).val < 2^e) && !decide (r.val < 2^e)) = decide ((r+1).val = 0) := by
  have h : 0 < 2^e := by positivity
  have bound : r.val < 2^e * 2 := lt_of_lt_of_eq r.isLt (pow_succ ..)
  have size : 1 < 2^(e+1) := by rw [pow_succ]; omega
  rw [Fin.val_add_eq_ite, Fin.val_one', Nat.mod_eq_of_lt size]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, pow_succ]
  split <;> omega

theorem leaves_window {e : ℕ} (j k : Cell e) :
    (window j k && !window (j+1) k) = decide (k = j) := by
  have shift : k - j = (k - (j+1)) + 1 := by abel
  unfold window
  rw [shift, crosses_start, ← shift]
  simp only [Fin.val_eq_zero_iff, sub_eq_zero]

/-- The first one-pulse answer is retained while the same phase is registered at the second peg. -/
noncomputable def atPegs {e : ℕ} (first second : Cell e) (z : ℝ) : Bool :=
  answer first z && !answer second z

noncomputable def compound {e : ℕ} (j : Cell e) := atPegs (challenge j) (challenge (j+1))

theorem compound_cell {e : ℕ} (j : Cell e) (z : ℝ) :
    compound j z = decide (phaseCell e z = j) := by simp [compound, atPegs, leaves_window]

def wordTicket {e : ℕ} (first second : Cell e) (bits : List Bool) : Bool :=
  Registered.wordAnswer e first bits && !Registered.wordAnswer e second bits

theorem settle_from_word {e : ℕ} (first second : Cell e) (z : ℝ) :
    wordTicket first second (Pulse.receive (e+1) z) = atPegs first second z := by
  simp [wordTicket, atPegs, answer, Registered.read_from_word]

/-- A unit ticket on a finite weighted population. Probability weights are nonnegative
    and have total one. Several outcomes may deliver the same phase or cell. -/
noncomputable def price {ι : Type*} [Fintype ι] (w : ι → ℝ) (hit : ι → Bool) : ℝ :=
  ∑ i, if hit i then w i else 0

noncomputable def windowPrice {e : ℕ} (μ : Cell e → ℝ) (j : Cell e) := price μ (window j)

private theorem indicator_step {e : ℕ} (j k : Cell e) (v : ℝ) :
    (if window j k then v else 0) - (if window (j+1) k then v else 0) =
      (if k = j then v else 0) - (if k = j + half e then v else 0) := by
  have leave := leaves_window j k
  have enter := leaves_window (j + half e) k
  rw [show j + half e + 1 = (j+1) + half e by abel, opposite_window, opposite_window] at enter
  cases a : window j k <;> cases b : window (j+1) k <;> simp_all

theorem adjacent_price {e : ℕ} (μ : Cell e → ℝ) (j : Cell e) :
    windowPrice μ j - windowPrice μ (j+1) = μ j - μ (j + half e) := by
  simp only [windowPrice, price, ← Finset.sum_sub_distrib]
  simp_rw [indicator_step]
  simp [Finset.sum_sub_distrib]

theorem opposite_prices {e : ℕ} (μ : Cell e → ℝ) (j : Cell e) :
    windowPrice μ j + windowPrice μ (j + half e) = ∑ k, μ k := by
  simp only [windowPrice, price, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [opposite_window]
  cases window j k <;> simp

open Fin.NatCast in
private theorem constant_of_step {e : ℕ} (f : Cell e → ℝ) (step : ∀ j, f j = f (j+1)) (j : Cell e) :
    f j = f 0 := by
  have nat (n : ℕ) : f (n : Cell e) = f 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, ← step, ih]
  simpa using nat j.val

/-- Equal total mass fixes the common constant in the adjacent-price equations. -/
theorem single_prices_iff {e : ℕ} (μ ν : Cell e → ℝ) (total : ∑ k, μ k = ∑ k, ν k) :
    (∀ j, windowPrice μ j = windowPrice ν j) ↔
      ∀ j, μ j - ν j = μ (j + half e) - ν (j + half e) := by
  constructor
  · intro same j
    have adj := adjacent_price μ j
    rw [same, same, adjacent_price] at adj
    linarith
  · intro symmetry
    let diff (j : Cell e) := windowPrice μ j - windowPrice ν j
    have step (j : Cell e) : diff j = diff (j+1) := by
      dsimp only [diff]
      linarith only [adjacent_price μ j, adjacent_price ν j, symmetry j]
    intro j
    have const := (constant_of_step diff step j).trans (constant_of_step diff step (j + half e)).symm
    dsimp only [diff] at const
    linarith only [const, opposite_prices μ j, opposite_prices ν j, total]

noncomputable def cellMass {ι : Type*} [Fintype ι] (e : ℕ) (w : ι → ℝ) (phase : ι → ℝ) (k : Cell e) :=
  Suffix.finiteLaw w (fun i => phaseCell e (phase i)) {k}

private theorem group_price {ι X : Type*} [Fintype ι] [Fintype X] (w : ι → ℝ) (x : ι → X) (hit : X → Bool) :
    price w (fun i => hit (x i)) = price (fun k => Suffix.finiteLaw w x {k}) hit := by
  classical
  unfold price
  calc
    _ = ∑ i, ∑ k, if x i = k then (if hit k then w i else 0) else 0 := by simp
    _ = ∑ k, ∑ i, if x i = k then (if hit k then w i else 0) else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      cases hit k <;> simp [Suffix.finiteLaw]

theorem total_cell_mass {ι : Type*} [Fintype ι] (e : ℕ) (w : ι → ℝ) (phase : ι → ℝ) :
    ∑ k, cellMass e w phase k = ∑ i, w i := by
  simpa [price, cellMass] using (group_price w (fun i => phaseCell e (phase i)) (fun _ => true)).symm

theorem registered_price {ι : Type*} [Fintype ι] {e : ℕ} (w : ι → ℝ) (phase : ι → ℝ) (j : Cell e) :
    price w (fun i => answer (challenge j) (phase i)) = windowPrice (cellMass e w phase) j := by
  simp only [answer_window]
  exact group_price ..

theorem source_single_iff {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ℕ)
    (w : ι → ℝ) (x : ι → ℝ) (v : κ → ℝ) (y : κ → ℝ) (wx : ∑ i, w i = 1) (vy : ∑ i, v i = 1) :
    (∀ peg : Cell e, price w (fun i => answer peg (x i)) = price v (fun i => answer peg (y i))) ↔
      ∀ j, cellMass e w x j - cellMass e v y j = cellMass e w x (j + half e) - cellMass e v y (j + half e) := by
  rw [← single_prices_iff _ _ (by rw [total_cell_mass, total_cell_mass, wx, vy])]
  constructor
  · intro h j
    simpa only [registered_price] using h (challenge j)
  · intro h peg
    obtain ⟨j, rfl⟩ := (challenge_involutive e).surjective peg
    simpa only [registered_price] using h j

theorem compound_price {ι : Type*} [Fintype ι] {e : ℕ} (w : ι → ℝ) (phase : ι → ℝ) (j : Cell e) :
    price w (fun i => compound j (phase i)) = cellMass e w phase j := by
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : phaseCell e (phase i) = j <;> simp [compound_cell, h]

theorem compound_prices_iff {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ℕ)
    (w : ι → ℝ) (x : ι → ℝ) (v : κ → ℝ) (y : κ → ℝ) :
    (∀ j : Cell e, price w (fun i => compound j (x i)) = price v (fun i => compound j (y i))) ↔
      cellMass e w x = cellMass e v y := by
  simp only [compound_price, funext_iff]

private theorem mass_as_price {ι X : Type*} [Fintype ι] [Fintype X]
    (w : ι → ℝ) (x : ι → X) (A : Set X) [DecidablePred (· ∈ A)] :
    Suffix.finiteLaw w x A = price (fun k => Suffix.finiteLaw w x {k}) (fun k => decide (k ∈ A)) := by
  rw [← group_price]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : x i ∈ A <;> simp [h]

theorem compound_law_iff {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ℕ)
    (w : ι → ℝ) (x : ι → ℝ) (v : κ → ℝ) (y : κ → ℝ) :
    (∀ j : Cell e, price w (fun i => compound j (x i)) = price v (fun i => compound j (y i))) ↔
      Suffix.finiteLaw w (fun i => phaseCell e (x i)) = Suffix.finiteLaw v (fun i => phaseCell e (y i)) := by
  rw [compound_prices_iff]
  constructor
  · intro same
    funext A
    classical
    rw [mass_as_price w, mass_as_price v]
    exact congrArg (fun μ => price μ (fun k => decide (k ∈ A))) same
  · intro same
    exact funext fun k => congrFun same {k}

end Landfall.PegLaw
