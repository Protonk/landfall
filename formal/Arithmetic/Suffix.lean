import Arithmetic.Departure
import Arithmetic.PulseHorizon

/-! The two marks have known depths 1 and m+1. The suffix has m bits. -/
namespace Landfall.Suffix

open Departure (translatedMark coordinate chart_coordinate)
open TurnedMarks (turn)

abbrev Tail (m : ℕ) := Fin (2 ^ m)
abbrev Address (m : ℕ) := Fin (2 ^ (m + 1))
abbrev Marks := ℂ × ℂ

def pack {m : ℕ} (b : Bool) (s : Tail m) : Address m :=
  ⟨(if b then 2 ^ m else 0) + s.val, by
    have := s.isLt
    rw [pow_succ]
    cases b <;> simp <;> omega⟩

/-- The most significant address bit, the child taken at the departure parent. -/
def leadingBit {m : ℕ} (j : Address m) := decide (2 ^ m ≤ j.val)

@[simp] theorem leadingBit_pack {m : ℕ} (b : Bool) (s : Tail m) : leadingBit (pack b s) = b := by
  cases b <;> simp [leadingBit, pack, s.isLt]

theorem address_cases {m : ℕ} (j : Address m) : ∃ b s, j = pack b s := by
  by_cases lo : j.val < 2 ^ m
  · exact ⟨false, ⟨j.val, lo⟩, Fin.ext (by simp [pack])⟩
  · have hj : j.val < 2 ^ m * 2 := lt_of_lt_of_eq j.isLt (pow_succ ..)
    exact ⟨true, ⟨j.val - 2 ^ m, by omega⟩, Fin.ext (by simp [pack]; omega)⟩

/-- Turn the initial endpoints of the two visited cells in depth order. -/
noncomputable def observe {m : ℕ} (a : ℝ) (j : Address m) : Marks :=
  (turn (translatedMark a 1 (leadingBit j).toNat), turn (translatedMark a (m + 1) j.val))

theorem observe_word {m : ℕ} (a : ℝ) (b : Bool) (tail : Fin m → Bool) :
    let w := b :: List.ofFn tail
    observe a (pack b (PulseHorizon.index tail)) =
      (turn (translatedMark a 1 (Reader.address (w.take 1))),
       turn (translatedMark a (m + 1) (Reader.address w))) := by
  simp only [observe, leadingBit_pack, Pulse.address_cons]
  cases b <;> simp [pack, PulseHorizon.index, Reader.address, Bool.toNat]

theorem realized_word {m : ℕ} (a : ℝ) (j : Address m) :
    ∃ w : List Bool, w.length = m + 1 ∧ Reader.address w = j.val ∧ observe a j =
      (turn (translatedMark a 1 (Reader.address (w.take 1))),
       turn (translatedMark a (m + 1) (Reader.address w))) := by
  obtain ⟨b, s, rfl⟩ := address_cases j
  obtain ⟨tail, rfl⟩ := (PulseHorizon.index_bijective m).surjective s
  refine ⟨b :: List.ofFn tail, by simp, ?_, observe_word a b tail⟩
  cases b <;> simp [Pulse.address_cons, pack, PulseHorizon.index]

theorem observe_six (a : ℝ) (j : SixBit.Address) :
    observe (m := 5) a j = Departure.observe a j := by
  have one : ∀ i : Address 5, (leadingBit i).toNat = Departure.prefixIndex i 1 := by decide
  change (_, turn (translatedMark a 6 j.val)) =
    (turn (translatedMark a 1 (Departure.prefixIndex j 1)), turn (translatedMark a 6 _))
  rw [← one j, show Departure.prefixIndex j 6 = j.val from SixBit.bits_address j]

theorem coordinates {m : ℕ} (a : ℝ) (j : Address m) :
    coordinate (observe a j).1 = 2 * a + (leadingBit j).toNat ∧
    coordinate (observe a j).2 = 2 ^ (m + 1) * a + j.val := by
  simp [observe, chart_coordinate]

theorem suffix_coordinate {m : ℕ} (a : ℝ) (b : Bool) (s : Tail m) :
    let z := observe a (pack b s)
    coordinate z.2 - 2 ^ m * coordinate z.1 = s.val := by
  simp only [(coordinates a (pack b s)).1, (coordinates a (pack b s)).2, leadingBit_pack]
  cases b <;> simp [pack, pow_succ] <;> ring

noncomputable def decodeSuffix (m : ℕ) (z : Marks) : Tail m :=
  Fin.ofNat _ ⌊coordinate z.2 - 2 ^ m * coordinate z.1⌋.toNat

@[simp] theorem reads_suffix {m : ℕ} (a : ℝ) (b : Bool) (s : Tail m) :
    decodeSuffix m (observe a (pack b s)) = s := by
  apply Fin.ext
  simp [decodeSuffix, suffix_coordinate]

/-- These are equalities of the two complex points themselves, before any readout. -/
theorem collision {m : ℕ} (a : ℝ) (s : Tail m) :
    observe a (pack true s) = observe (a + 1/2) (pack false s) := by
  simp only [observe, leadingBit_pack]
  apply Prod.ext <;> apply congrArg turn <;> apply Complex.ext <;>
    simp [pack, translatedMark, TurnedMarks.mark, pow_succ]
  field_simp
  ring

/-- Every realized pair has a representative with first bit zero by the collision.
    This gives its complete fiber, including both possible departure offsets. -/
theorem mark_fiber {m : ℕ} (a c : ℝ) (s : Tail m) (j : Address m) :
    observe c j = observe a (pack false s) ↔
      (c = a ∧ j = pack false s) ∨ (c = a - 1/2 ∧ j = pack true s) := by
  constructor
  · obtain ⟨b, t, rfl⟩ := address_cases j
    intro eq
    have same := congrArg (decodeSuffix m) eq
    simp only [reads_suffix] at same
    subst t
    have p := congrArg (fun z : Marks => coordinate z.1) eq
    simp only [(coordinates ..).1, leadingBit_pack] at p
    cases b
    · exact Or.inl ⟨by linarith, rfl⟩
    · exact Or.inr ⟨by norm_num at p; linarith, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · rw [collision, sub_add_cancel]

/-- One rule decides the address event from the two marks at every departure offset. -/
def DecidedByMarks {m : ℕ} (T : Address m → Bool) : Prop :=
  ∃ read : Marks → Bool, ∀ a j, read (observe a j) = T j

theorem decidedByMarks_iff {m : ℕ} (T : Address m → Bool) :
    DecidedByMarks T ↔ ∀ s, T (pack false s) = T (pack true s) := by
  constructor
  · rintro ⟨read, correct⟩ s
    rw [← correct (0 + 1/2) (pack false s), ← collision, correct]
  · intro invariant
    refine ⟨fun z => T (pack false (decodeSuffix m z)), ?_⟩
    intro a j
    obtain ⟨b, s, rfl⟩ := address_cases j
    simp only [reads_suffix]
    cases b
    · rfl
    · exact invariant s

def secondSixth (j : SixBit.Address) := j.val.testBit 4 == TwoOrders.sixthBit j

theorem six_bit_events :
    DecidedByMarks (m := 5) secondSixth ∧ ¬ DecidedByMarks (m := 5) TwoOrders.event := by
  refine ⟨(decidedByMarks_iff _).mpr (by decide), fun h => ?_⟩
  have eq := (decidedByMarks_iff _).mp h 0
  exact (by decide : TwoOrders.event 0 ≠ TwoOrders.event 32) eq

/-- The pushforward of a finite weighted sample, evaluated on every set of observations.
    Probability laws use nonnegative weights of sum one. -/
noncomputable def finiteLaw {ι X : Type*} [Fintype ι] (weight : ι → ℝ) (sample : ι → X)
    (A : Set X) : ℝ := by
  classical exact ∑ i, if sample i ∈ A then weight i else 0

noncomputable def eventMass {ι : Type*} [Fintype ι] {m : ℕ} (weight : ι → ℝ)
    (address : ι → Address m) (T : Address m → Bool) :=
  finiteLaw weight address {j | T j = true}

private theorem eventMass_of_read {ι X : Type*} [Fintype ι] {m : ℕ}
    (weight : ι → ℝ) (sample : ι → X) (addr : ι → Address m) (read : X → Bool)
    (T : Address m → Bool) (correct : ∀ i, read (sample i) = T (addr i)) :
    finiteLaw weight sample {x | read x = true} = eventMass weight addr T := by
  apply Finset.sum_congr rfl
  intro i _
  by_cases hit : T (addr i) = true <;> simp [correct, hit]

private theorem eventMass_of_readout {ι κ X : Type*} [Fintype ι] [Fintype κ] {m : ℕ}
    {w : ι → ℝ} {v : κ → ℝ} {x : ι → X} {y : κ → X}
    {j : ι → Address m} {k : κ → Address m} (T : Address m → Bool) (read : X → Bool)
    (left : ∀ i, read (x i) = T (j i)) (right : ∀ i, read (y i) = T (k i))
    (same : finiteLaw w x = finiteLaw v y) : eventMass w j T = eventMass v k T := by
  rw [← eventMass_of_read w x j read T left, same, eventMass_of_read v y k read T right]

theorem eventMass_of_mark_law {ι κ : Type*} [Fintype ι] [Fintype κ] {m : ℕ}
    (w : ι → ℝ) (v : κ → ℝ) (a : ι → ℝ) (c : κ → ℝ) (j : ι → Address m) (k : κ → Address m)
    (T : Address m → Bool) (survives : ∀ s, T (pack false s) = T (pack true s))
    (same : finiteLaw w (fun i => observe (a i) (j i)) = finiteLaw v (fun i => observe (c i) (k i))) :
    eventMass w j T = eventMass v k T := by
  obtain ⟨read, correct⟩ := (decidedByMarks_iff T).mpr survives
  exact eventMass_of_readout T read (fun i => correct (a i) (j i)) (fun i => correct (c i) (k i)) same

theorem point_mass_counterexample {m : ℕ} (T : Address m → Bool)
    (fails : ¬ ∀ s, T (pack false s) = T (pack true s)) (a : ℝ) :
    ∃ s : Tail m, let high := pack true s; let low := pack false s
      finiteLaw (fun _ : Unit => 1) (fun _ => observe a high) =
        finiteLaw (fun _ : Unit => 1) (fun _ => observe (a + 1/2) low) ∧
      eventMass (fun _ : Unit => 1) (fun _ => high) T ≠
        eventMass (fun _ : Unit => 1) (fun _ => low) T := by
  obtain ⟨s, diff⟩ := Classical.not_forall.mp fails
  refine ⟨s, by simp only [collision], ?_⟩
  cases lo : T (pack false s) <;> cases hi : T (pack true s) <;>
    simp_all [eventMass, finiteLaw]

/-- At depth zero the physical input is g(a+i). -/
noncomputable def endpoint (a : ℝ) := turn (translatedMark a 0 0)

theorem endpoint_coordinate (a : ℝ) : coordinate (endpoint a) = a := by
  simp [endpoint, chart_coordinate]

def parity (k : ℤ) : Bool := decide (k % 2 = 1)

noncomputable def keep (w : ℂ) := parity ⌊2 * coordinate w⌋

theorem departure_parity (a : ℝ) : keep (endpoint a) = parity ⌊2 * a⌋ := by
  rw [keep, endpoint_coordinate]

private theorem parity_succ (k : ℤ) : parity (k + 1) = !parity k := by
  by_cases h : k % 2 = 1
  · simp [parity, h, show (k + 1) % 2 ≠ 1 by omega]
  · simp [parity, h, show (k + 1) % 2 = 1 by omega]

theorem opposite_departure_parity (a : ℝ) : keep (endpoint (a + 1/2)) = !keep (endpoint a) := by
  rw [departure_parity, departure_parity, show 2 * (a + 1/2) = 2*a + 1 by ring,
    Int.floor_add_one, parity_succ]

theorem first_floor {m : ℕ} (a : ℝ) (j : Address m) :
    ⌊coordinate (observe a j).1⌋ = ⌊2 * a⌋ + (leadingBit j).toNat := by
  rw [(coordinates a j).1, Int.floor_add_natCast]

noncomputable def readAddress (m : ℕ) (saved : Bool) (z : Marks) : Address m :=
  pack (parity ⌊coordinate z.1⌋ != saved) (decodeSuffix m z)

@[simp] theorem recovers_address {m : ℕ} (a : ℝ) (j : Address m) :
    readAddress m (keep (endpoint a)) (observe a j) = j := by
  obtain ⟨b, s, rfl⟩ := address_cases j
  simp only [readAddress, reads_suffix, first_floor, leadingBit_pack, departure_parity]
  cases b <;> simp [parity_succ]

theorem record_necessary {σ : Type*} (m : ℕ) (record : ℝ → σ) (read : σ → Marks → Address m)
    (correct : ∀ a j, read (record a) (observe a j) = j) (a : ℝ) : record a ≠ record (a + 1/2) := by
  intro h
  have left := correct a (pack true (0 : Tail m))
  rw [collision, h, correct] at left
  exact Bool.noConfusion (show false = true by simpa only [leadingBit_pack] using congrArg leadingBit left)

theorem eventMass_with_parity {ι κ : Type*} [Fintype ι] [Fintype κ] {m : ℕ}
    (w : ι → ℝ) (v : κ → ℝ) (a : ι → ℝ) (c : κ → ℝ) (j : ι → Address m) (k : κ → Address m)
    (T : Address m → Bool)
    (same : finiteLaw w (fun i => (keep (endpoint (a i)), observe (a i) (j i))) =
      finiteLaw v (fun i => (keep (endpoint (c i)), observe (c i) (k i)))) :
    eventMass w j T = eventMass v k T := by
  apply eventMass_of_readout T (fun z : Bool × Marks => T (readAddress m z.1 z.2)) _ _ same <;>
    intro i <;> simp

end Landfall.Suffix
