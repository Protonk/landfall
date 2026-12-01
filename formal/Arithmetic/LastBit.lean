import Arithmetic.Division

namespace Landfall.LastBit

noncomputable def residual (bits : List Bool) : ℝ :=
  correction (SquareCarry.edge bits.length (Reader.address bits))

noncomputable def spacing (m : ℕ) : ℝ := 1 / 2 ^ (m + 1)

noncomputable def increment (m j : ℕ) : ℝ :=
  Real.logb 2 (1 + spacing m / SquareCarry.edge m j) - spacing m

theorem edge_snoc (pre : List Bool) (b : Bool) :
    SquareCarry.edge (pre ++ [b]).length (Reader.address (pre ++ [b])) =
      SquareCarry.edge pre.length (Reader.address pre) + b.toNat * spacing pre.length := by
  rw [Reader.address_snoc]
  simp [SquareCarry.edge, spacing, pow_succ]
  ring

theorem residual_increment (pre : List Bool) :
    residual (pre ++ [true]) - residual (pre ++ [false]) =
      increment pre.length (Reader.address pre) := by
  let x := SquareCarry.edge pre.length (Reader.address pre)
  let h := spacing pre.length
  have hx : 0 < x := by dsimp [x, SquareCarry.edge]; positivity
  have hh : 0 < h := by dsimp [h, spacing]; positivity
  have ratio : (x + h) / x = 1 + h / x := by field_simp
  have logs := Real.logb_div (b := 2) (add_pos hx hh).ne' hx.ne'
  rw [ratio] at logs
  simp only [residual, edge_snoc, Bool.toNat_true, Bool.toNat_false, Nat.cast_one, Nat.cast_zero,
    one_mul, zero_mul, add_zero, correction, increment]
  change (Real.logb 2 (x + h) - (x + h - 1)) - (Real.logb 2 x - (x - 1)) = _
  linarith only [logs]

theorem increment_strictAnti (m : ℕ) : StrictAnti (increment m) := by
  intro j k hjk
  have pos (n : ℕ) : 0 < SquareCarry.edge m n := by unfold SquareCarry.edge; positivity
  have hh : 0 < spacing m := by unfold spacing; positivity
  have hx : SquareCarry.edge m j < SquareCarry.edge m k := by unfold SquareCarry.edge; gcongr
  unfold increment
  apply sub_lt_sub_right
  apply Real.strictMonoOn_logb (by norm_num : (1 : ℝ) < 2)
    (add_pos zero_lt_one (div_pos hh (pos k))) (add_pos zero_lt_one (div_pos hh (pos j)))
  exact add_lt_add_right (div_lt_div_of_pos_left hh (pos j) hx) 1

section Reader

variable {σ : Type} (step : ℕ → σ → Bool → σ) (w : Reader.Charge σ) (start : σ)

/-- The tolerance covers every word with one bit to read after the depth-m cut. -/
def Accurate (m : ℕ) (τ : ℝ) : Prop :=
  ∀ bits : List Bool, bits.length = m + 1 →
    |residual bits - Reader.run step w 0 start bits| ≤ τ

def FitsAfter (pre : List Bool) (τ : ℝ) : Prop :=
  ∀ b, |residual (pre ++ [b]) - Reader.run step w 0 start (pre ++ [b])| ≤ τ

theorem score_increment (pre : List Bool) :
    Reader.run step w 0 start (pre ++ [true]) - Reader.run step w 0 start (pre ++ [false]) =
      w pre.length (Reader.stateAfter step 0 start pre) true -
      w pre.length (Reader.stateAfter step 0 start pre) false := by simp [Reader.run_snoc]

/-- The four tested continuations alone bound the cost of identifying these two prefixes. -/
theorem merged_increment_bound {m : ℕ} {τ : ℝ} {p q : List Bool}
    (hp : p.length = m) (hq : q.length = m)
    (merge : Reader.stateAfter step 0 start p = Reader.stateAfter step 0 start q)
    (fp : FitsAfter step w start p τ) (fq : FitsAfter step w start q τ) :
    |increment m (Reader.address p) - increment m (Reader.address q)| ≤ 4 * τ := by
  have row (pre : List Bool) (len : pre.length = m) (fit : FitsAfter step w start pre τ) :
      |increment m (Reader.address pre) - (w m (Reader.stateAfter step 0 start pre) true -
        w m (Reader.stateAfter step 0 start pre) false)| ≤ 2 * τ := by
    rw [← len, ← residual_increment, ← score_increment]
    obtain ⟨lo₀, hi₀⟩ := abs_le.mp (fit false)
    obtain ⟨lo₁, hi₁⟩ := abs_le.mp (fit true)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have pr := abs_le.mp (row p hp fp)
  have qr := abs_le.mp (row q hq fq)
  rw [merge] at pr
  exact abs_le.mpr ⟨by linarith [pr.1, qr.2], by linarith [pr.2, qr.1]⟩

/-- All fixed-length words, including those with leading zeros, must reach different states. -/
theorem exact_states_injective {m : ℕ} (fit : Accurate step w start m 0) :
    Function.Injective (fun p : Fin m → Bool => Reader.stateAfter step 0 start (List.ofFn p)) := by
  intro p q merge
  have fits (v : Fin m → Bool) : FitsAfter step w start (List.ofFn v) 0 := fun b => fit _ (by simp)
  have h := merged_increment_bound step w start List.length_ofFn List.length_ofFn merge
    (fits p) (fits q)
  rw [mul_zero, abs_nonpos_iff, sub_eq_zero] at h
  apply List.ofFn_injective
  exact Reader.address_injective_at_length (by simp) ((increment_strictAnti m).injective h)

theorem exact_state_count [Fintype σ] {m : ℕ} (fit : Accurate step w start m 0) :
    2 ^ m ≤ Fintype.card σ := by
  simpa using Fintype.card_le_of_injective _ (exact_states_injective step w start fit)

/-- Whatever the encoding, an exact reader's state determines the integer Q_m. -/
theorem exact_recovers_quotient {m : ℕ} (fit : Accurate step w start m 0) :
    ∃ decode : σ → ℕ, ∀ p : Fin m → Bool,
      decode (Reader.stateAfter step 0 start (List.ofFn p)) =
        Reader.address (Division.transcript 0 (List.ofFn p)).1 := by
  obtain ⟨recover, left⟩ := (exact_states_injective step w start fit).hasLeftInverse
  refine ⟨fun s => Reader.address (Division.transcript 0 (List.ofFn (recover s))).1, fun p => ?_⟩
  exact congrArg (fun bits => Reader.address (Division.transcript 0 (List.ofFn bits)).1) (left p)

end Reader

/-! The four six-bit inputs inside the certified lower cylinder. -/

def cutPrefix (u : Bool) : List Bool := [false, false, u, u, false]

def word (u v : Bool) : List Bool := cutPrefix u ++ [v]

theorem word_address (u v : Bool) : Reader.address (word u v) = 12 * u.toNat + v.toNat := by
  cases u <;> cases v <;> decide

theorem lower_on_continuations (u : Bool) (rest : List Bool) :
    let bits := cutPrefix u ++ rest
    SquareCarry.carry bits.length (2 ^ bits.length + Reader.address bits) = false :=
  (SquareCarry.all_suffixes false ([u, u, false] ++ rest)).1

def savedAfter : List Bool → Division.DigitState :=
  Reader.stateAfter (fun _ s b => Division.step s.residue b) 0 Division.initial

theorem overwrite_trace (u : Bool) :
    savedAfter [false, false, u, u] = ⟨0, u⟩ ∧ savedAfter (cutPrefix u) = ⟨0, false⟩ := by
  cases u <;> decide

def overwriteScore (w : Division.WireCharge) : Table := fun u v =>
  Division.delayedRun w 0 Division.initial (word u v)

theorem overwrite_split (w : Division.WireCharge) (u v : Bool) :
    overwriteScore w u v = Division.delayedRun w 0 Division.initial (cutPrefix u) +
      w 5 0 v false := by
  unfold overwriteScore word Division.delayedRun
  rw [Reader.run_snoc]
  change _ + w 5 (savedAfter (cutPrefix u)).residue v (savedAfter (cutPrefix u)).quotient = _
  rw [(overwrite_trace u).2]

theorem overwrite_tables (t : Table) :
    (∃ w, overwriteScore w = t) ↔ ∃ c : Charges, c.score = t := by
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨⟨fun u => Division.delayedRun w 0 Division.initial (cutPrefix u),
      fun v => w 5 0 v false⟩, ?_⟩
    funext u v
    exact (overwrite_split w u v).symm
  · rintro ⟨c, rfl⟩
    refine ⟨fun i _ b _ => if i = 2 then c.row b else if i = 5 then c.col b else 0, ?_⟩
    funext u v
    simp [overwriteScore, word, cutPrefix, Division.delayedRun, Reader.run, Charges.score]

noncomputable def target : Table := fun u v => residual (word u v)

theorem target_discrepancy : discrepancy target = increment 5 0 - increment 5 6 := by
  have first := residual_increment (cutPrefix false)
  have second := residual_increment (cutPrefix true)
  change target false true - target false false = increment 5 0 at first
  change target true true - target true false = increment 5 6 at second
  unfold discrepancy
  linarith only [first, second]

theorem increment_gap : increment 5 0 - increment 5 6 = Real.logb 2 (1235 / 1232) := by
  have logs := Real.logb_div (b := 2) (by norm_num : (65 / 64 : ℝ) ≠ 0)
    (by norm_num : (77 / 76 : ℝ) ≠ 0)
  norm_num at logs
  norm_num [increment, spacing, SquareCarry.edge]
  linarith only [logs]

theorem overwrite_optimum (τ : ℝ) :
    (∃ w, Fits target (overwriteScore w) τ) ↔ Real.logb 2 (1235 / 1232) / 4 ≤ τ := by
  have additive : (∃ w, Fits target (overwriteScore w) τ) ↔ CanFit target τ := by
    constructor
    · rintro ⟨w, fit⟩
      obtain ⟨c, same⟩ := (overwrite_tables _).mp ⟨w, rfl⟩
      exact ⟨c, same.symm ▸ fit⟩
    · rintro ⟨c, fit⟩
      obtain ⟨w, same⟩ := (overwrite_tables _).mpr ⟨c, rfl⟩
      exact ⟨w, same.symm ▸ fit⟩
  rw [additive, canFit_iff, target_discrepancy, increment_gap,
    abs_of_nonneg (Real.logb_nonneg (by norm_num) (by norm_num))]

theorem overwrite_not_exact : ¬ ∃ w, Fits target (overwriteScore w) 0 := by
  rw [overwrite_optimum, not_le]
  exact div_pos (Real.logb_pos (by norm_num) (by norm_num)) (by norm_num)

/-- On tick five, update the residue and leave the one-bit register alone. -/
def holdStep (i : ℕ) (s : Division.DigitState) (b : Bool) : Division.DigitState :=
  let d := Division.step s.residue b
  if i = 4 then { d with quotient := s.quotient } else d

theorem held_at_cut (u : Bool) :
    Reader.stateAfter holdStep 0 Division.initial (cutPrefix u) = ⟨0, u⟩ := by
  cases u <;> decide

theorem hold_exact (t : Table) : ∃ w : Division.WireCharge, ∀ u v,
    Reader.run holdStep (fun i s b => w i s.residue b s.quotient) 0 Division.initial (word u v) =
      t u v := by
  refine ⟨fun i _ b old => if i = 5 then t old b else 0, fun u v => ?_⟩
  rw [word, Reader.run_snoc, held_at_cut]
  simp [cutPrefix, Reader.run]

/-! Two observers on all thirty-two five-bit prefixes. -/

def fiveObservation (p : Fin 5 → Bool) : Fin 3 × Option Bool :=
  let bits := List.ofFn p
  (Reader.stateAfter Reader.modThree 0 0 bits, SquareCarry.signal 5 ⟨Reader.address bits, by
    simpa [bits] using SquareCarry.address_lt bits⟩)

theorem five_signal : ∀ j : Fin (2 ^ 5), SquareCarry.signal 5 j =
    (if j.val < 13 then some false else if j.val = 13 then none else some true) := by decide

theorem five_certificate_image :
    Finset.univ.image fiveObservation =
      Finset.univ.product {some false, some true} ∪ {(1, none)} := by decide

theorem seven_certificate_states : (Finset.univ.image fiveObservation).card = 7 := by
  rw [five_certificate_image]
  decide

theorem seven_states_suffice :
    ∃ (encode : (Fin 5 → Bool) → Fin 7) (decode : Fin 7 → Fin 3 × Option Bool),
      ∀ p, decode (encode p) = fiveObservation p := by
  let seen := Finset.univ.image fiveObservation
  have card : Fintype.card ↥seen = 7 := (Fintype.card_coe seen).trans seven_certificate_states
  let label := Fintype.equivFinOfCardEq card
  let observe (p : Fin 5 → Bool) : ↥seen :=
    ⟨fiveObservation p, Finset.mem_image_of_mem _ (Finset.mem_univ p)⟩
  exact ⟨fun p => label (observe p), fun i => (label.symm i).val,
    fun p => congrArg Subtype.val (label.symm_apply_apply (observe p))⟩

theorem seven_states_required {σ : Type} [Fintype σ] (encode : (Fin 5 → Bool) → σ)
    (decode : σ → Fin 3 × Option Bool) (recovers : ∀ p, decode (encode p) = fiveObservation p) :
    7 ≤ Fintype.card σ := by
  classical
  have sub : Finset.univ.image fiveObservation ⊆ Finset.univ.image decode := by
    intro s hs
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hs
    exact Finset.mem_image.mpr ⟨encode p, Finset.mem_univ _, recovers p⟩
  calc
    7 = (Finset.univ.image fiveObservation).card := seven_certificate_states.symm
    _ ≤ (Finset.univ.image decode).card := Finset.card_le_card sub
    _ ≤ Fintype.card σ := Finset.card_image_le

theorem exact_five_needs_32 {σ : Type} [Fintype σ] (step : ℕ → σ → Bool → σ)
    (w : Reader.Charge σ) (start : σ) (fit : Accurate step w start 5 0) : 32 ≤ Fintype.card σ :=
  exact_state_count step w start fit

end Landfall.LastBit
