import Arithmetic.Stopping

namespace Landfall.Division

/-- The two outputs of a native division step. This is also the delayed reader's control state. -/
structure DigitState where
  residue : Fin 3
  quotient : Bool
  deriving DecidableEq, Repr

def step (r : Fin 3) (b : Bool) : DigitState :=
  let z := 2 * r.val + b.toNat
  ⟨⟨z % 3, Nat.mod_lt _ (by decide)⟩, decide (z / 3 = 1)⟩

theorem step_spec (r : Fin 3) (b : Bool) :
    let z := 2 * r.val + b.toNat
    z / 3 < 2 ∧ (step r b).quotient.toNat = z / 3 ∧
      z = 3 * (step r b).quotient.toNat + (step r b).residue.val := by
  let z := 2 * r.val + b.toNat
  have small : z / 3 < 2 := by
    have := r.isLt
    have := b.toNat_le
    dsimp [z]
    omega
  have digit : (decide (z / 3 = 1)).toNat = z / 3 := by
    by_cases h : z / 3 = 1
    · simp [h]
    · have zero : z / 3 = 0 := by omega
      simp [zero]
  refine ⟨small, digit, ?_⟩
  change z = 3 * (decide (z / 3 = 1)).toNat + z % 3
  rw [digit]
  exact (Nat.div_add_mod z 3).symm

theorem step_residue (layer : ℕ) (r : Fin 3) (b : Bool) :
    (step r b).residue = Reader.modThree layer r b := rfl

/-- Arguments in order: layer, incoming residue, native bit, readable quotient bit. -/
abbrev WireCharge := ℕ → Fin 3 → Bool → Bool → ℝ

def currentRun (w : WireCharge) (layer : ℕ) (r : Fin 3) (bits : List Bool) : ℝ :=
  Reader.run (fun _ s b => (step s b).residue)
    (fun i s b => w i s b (step s b).quotient) layer r bits

/-- A single ordinary weighting simulates the wired one on every word and starting state. -/
theorem current_absorbed (w : WireCharge) :
    ∃ ordinary : Reader.Charge (Fin 3), ∀ i r bits,
      currentRun w i r bits = Reader.run Reader.modThree ordinary i r bits :=
  ⟨fun i r b => w i r b (step r b).quotient, fun _ _ _ => rfl⟩

theorem current_ignores_wire (ordinary : Reader.Charge (Fin 3)) :
    ∃ w : WireCharge, ∀ i r bits,
      currentRun w i r bits = Reader.run Reader.modThree ordinary i r bits :=
  ⟨fun i r b _ => ordinary i r b, fun _ _ _ => rfl⟩

theorem current_optimum (τ : ℝ) :
    (∃ w, Fits sixTarget (fun u v => currentRun w 0 0 (Reader.word u v)) τ) ↔
      Real.logb 2 (553 / 508) / 4 ≤ τ := by
  rw [← sixBit_optimum]
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨ordinary, he⟩ := current_absorbed w
    exact ⟨ordinary, fun u v => by simpa only [Reader.score, ← he] using hw u v⟩
  · rintro ⟨ordinary, hw⟩
    obtain ⟨w, he⟩ := current_ignores_wire ordinary
    exact ⟨w, fun u v => by simpa only [he, Reader.score] using hw u v⟩

def initial : DigitState := ⟨0, false⟩

def delayedRun (w : WireCharge) (layer : ℕ) (saved : DigitState) (bits : List Bool) : ℝ :=
  Reader.run (fun _ s b => step s.residue b)
    (fun i s b => w i s.residue b s.quotient) layer saved bits

/-- Charge against the incoming register, then overwrite it with the current division result. -/
theorem read_before_overwrite (w : WireCharge) (i : ℕ) (saved : DigitState)
    (b : Bool) (rest : List Bool) :
    delayedRun w i saved (b :: rest) = w i saved.residue b saved.quotient +
      delayedRun w (i + 1) (step saved.residue b) rest := rfl

abbrev TwoBits := Bool × Bool

def afterTwo (p : TwoBits) : DigitState := step (step initial.residue p.1).residue p.2

theorem repeated_timing (u v : Bool) :
    (afterTwo (u, u)).residue = 0 ∧ (afterTwo (u, u)).quotient = u ∧
    (afterTwo (u, u)).quotient = Eve.wordCarry u v ∧
    (step (afterTwo (u, u)).residue v).quotient = false := by
  cases u <;> cases v <;> decide

theorem delayed_exact (t : Table) :
    ∃ w : WireCharge, ∀ u v, delayedRun w 0 initial (Reader.word u v) = t u v := by
  refine ⟨fun i _ b old => if i = 2 then t old b else 0, ?_⟩
  intro u v
  simp [delayedRun, Reader.run, Reader.word]
  change t (afterTwo (u, u)).quotient v = t u v
  rw [(repeated_timing u v).2.1]

def prefixIndex (p : TwoBits) : Fin (2 ^ 2) :=
  ⟨Reader.address [p.1, p.2], Eve.address_lt [p.1, p.2]⟩

def certificate (p : TwoBits) : Option Bool := Eve.signal 2 (prefixIndex p)

def row (p : TwoBits) : Bool × Fin 3 × Option Bool :=
  ((afterTwo p).quotient, (afterTwo p).residue, certificate p)

theorem prefix_rows :
    row (false, false) = (false, 0, some false) ∧
    row (false, true)  = (false, 1, none) ∧
    row (true, false)  = (false, 2, some true) ∧
    row (true, true)   = (true,  0, some true) := by decide

/-- The quotient is constant on each closed-left two-bit prefix cylinder. -/
theorem quotient_routes (p : TwoBits) {x : ℝ} (hx : x ∈ Eve.cylinder 2 (prefixIndex p)) :
    (afterTwo p).quotient = Eve.route (7 / 4) x := by
  obtain ⟨a, b⟩ := p
  cases a <;> cases b <;>
    norm_num [prefixIndex, Reader.address, List.foldl, Eve.cylinder, Eve.edge, Eve.route,
      afterTwo, initial, step, Bool.toNat] at hx ⊢ <;> linarith [hx.1, hx.2]

/-- This includes the upper part of 01 and all of 10; at 7/4 the two upper branches agree. -/
theorem wrong_iff (p : TwoBits) {x : ℝ} (hx : x ∈ Eve.cylinder 2 (prefixIndex p)) :
    (afterTwo p).quotient ≠ Eve.route (Real.sqrt 2) x ↔ x ∈ Set.Ico (Real.sqrt 2) (7 / 4) := by
  have h : Real.sqrt 2 < (7 / 4 : ℝ) := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  rw [quotient_routes p hx]
  simp only [Eve.route, ne_eq, decide_eq_decide, Set.mem_Ico]
  grind

theorem correct_on_repeated (u : Bool) (rest : List Bool) :
    let bits := [u, u] ++ rest
    (afterTwo (u, u)).quotient = Eve.carry bits.length (2 ^ bits.length + Reader.address bits) :=
  (repeated_timing u false).2.1.trans (Eve.all_suffixes u rest).1.symm

theorem wrong_on_ten {x : ℝ} (hx : x ∈ Eve.cylinder 2 (prefixIndex (true, false))) :
    (afterTwo (true, false)).quotient = false ∧ Eve.route (Real.sqrt 2) x = true := by
  have cert : certificate (true, false) = some true := by decide
  exact ⟨by decide, (Eve.signal_iff_all _ _ true).mp cert x hx⟩

theorem wrong_at_midpoint :
    (afterTwo (true, false)).quotient = false ∧ Eve.route (Real.sqrt 2) (3 / 2) = true := by
  apply wrong_on_ten
  norm_num [prefixIndex, Reader.address, List.foldl, Bool.toNat, Eve.cylinder, Eve.edge]

/-- A decoder for both observations has to distinguish every pair of prefixes. -/
theorem encoding_injective {σ : Type*} (encode : TwoBits → σ)
    (decode : σ → Fin 3 × Option Bool)
    (recovers : ∀ p, decode (encode p) = ((afterTwo p).residue, certificate p)) :
    Function.Injective encode := by
  have distinguish : Function.Injective (fun p : TwoBits => ((afterTwo p).residue, certificate p)) :=
    by decide
  intro a b hab
  apply distinguish
  exact (recovers a).symm.trans ((congrArg decode hab).trans (recovers b))

theorem four_states_required {σ : Type*} [Fintype σ] (encode : TwoBits → σ)
    (decode : σ → Fin 3 × Option Bool)
    (recovers : ∀ p, decode (encode p) = ((afterTwo p).residue, certificate p)) :
    4 ≤ Fintype.card σ := by
  simpa [TwoBits] using Fintype.card_le_of_injective _ (encoding_injective encode decode recovers)

def decodeTwo (s : DigitState) : Fin 3 × Option Bool :=
  (s.residue, if s.residue = 0 then some s.quotient else if s.residue = 1 then none else some true)

theorem four_reachable_suffice :
    (Finset.univ.image afterTwo).card = 4 ∧
    ∀ p, decodeTwo (afterTwo p) = ((afterTwo p).residue, certificate p) := by decide

/-- Proof-side transcript in input order. It retains the leading zeros in the quotient word.
The delayed scorer reads only its residue, one saved bit, the layer and the native bit. -/
def transcript (r : Fin 3) : List Bool → List Bool × Fin 3
  | [] => ([], r)
  | b :: rest =>
    let d := step r b
    let tail := transcript d.residue rest
    (d.quotient :: tail.1, tail.2)

theorem quotient_length (r : Fin 3) (bits : List Bool) :
    (transcript r bits).1.length = bits.length := by
  induction bits generalizing r with
  | nil => rfl
  | cons b rest ih => simp [transcript, ih]

theorem final_residue (r : Fin 3) (bits : List Bool) :
    (transcript r bits).2 = bits.foldl (Reader.modThree 0) r := by
  induction bits generalizing r with
  | nil => rfl
  | cons b rest ih => exact ih (step r b).residue

/-- Both address accumulators shift on each input. The quotient accumulator appends q_i. -/
private theorem reassemble_from (bits : List Bool) (Q : ℕ) (r : Fin 3) :
    bits.foldl (fun n b => 2 * n + b.toNat) (3 * Q + r.val) =
      3 * (transcript r bits).1.foldl (fun n b => 2 * n + b.toNat) Q +
        (transcript r bits).2.val := by
  induction bits generalizing Q r with
  | nil => rfl
  | cons b rest ih =>
    let d := step r b
    have update : 2 * (3 * Q + r.val) + b.toNat =
        3 * (2 * Q + d.quotient.toNat) + d.residue.val := by
      have split : 2 * r.val + b.toNat = 3 * d.quotient.toNat + d.residue.val :=
        (step_spec r b).2.2
      omega
    change rest.foldl _ (2 * (3 * Q + r.val) + b.toNat) = _
    rw [update]
    exact ih (2 * Q + d.quotient.toNat) d.residue

theorem reassembly (bits : List Bool) :
    Reader.address bits = 3 * Reader.address (transcript 0 bits).1 + (transcript 0 bits).2.val :=
  reassemble_from bits 0 0

theorem quotient_and_remainder (bits : List Bool) :
    Reader.address (transcript 0 bits).1 = Reader.address bits / 3 ∧
    (transcript 0 bits).2.val = Reader.address bits % 3 := by
  have := reassembly bits
  have := (transcript 0 bits).2.isLt
  omega

private theorem address_injective_at_length {xs ys : List Bool}
    (hlen : xs.length = ys.length) (haddr : Reader.address xs = Reader.address ys) : xs = ys := by
  induction xs using List.reverseRecOn generalizing ys with
  | nil => cases ys <;> simp_all
  | append_singleton xs x ih =>
    obtain rfl | ⟨ys, y, rfl⟩ := List.eq_nil_or_concat' ys
    · simp at hlen
    · have same_length : xs.length = ys.length := by simpa using hlen
      have snoc (l : List Bool) (b : Bool) :
          Reader.address (l ++ [b]) = 2 * Reader.address l + b.toNat := by
        simp [Reader.address, List.foldl_append]
      rw [snoc, snoc] at haddr
      have same_last : x = y := by
        cases x <;> cases y <;> simp_all [Bool.toNat] <;> omega
      subst y
      exact congrArg (· ++ [x]) (ih same_length (by omega))

theorem transcript_injective : Function.Injective (transcript 0) := by
  intro xs ys h
  apply address_injective_at_length
  · rw [← quotient_length 0 xs, ← quotient_length 0 ys, h]
  · rw [reassembly xs, reassembly ys, h]

end Landfall.Division
