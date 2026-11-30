import Arithmetic.CarryStop

/-! Finite waiting probabilities for the same two-wire reader. A sample is a
whole word of extra pulses, following any fixed initial pair of words. -/
namespace Landfall.WaitingLaw

abbrev Bits (t : ℕ) := Fin t → Bool
abbrev Wires (t : ℕ) := Bits t × Bits t

def ticks {t : ℕ} (p : Wires t) : List CarryStop.Tick := List.ofFn fun i => (p.1 i,p.2 i)
abbrev Waiting {t : ℕ} (p : Wires t) := CarryStop.scan (ticks p) = none

def flip {t : ℕ} (w : Bits t) : Bits t := fun i => !(w i)
def coupled {t : ℕ} (w : Bits t) : Wires t := (w, flip w)

private theorem flip_twice {t : ℕ} (w : Bits t) : flip (flip w) = w := by funext i; simp [flip]

theorem waiting_iff_complement {t : ℕ} (p : Wires t) : Waiting p ↔ p.2 = flip p.1 := by
  unfold Waiting ticks
  rw [CarryStop.waiting_iff, List.forall_mem_ofFn_iff]
  constructor
  · intro h
    funext i
    specialize h i
    change p.1 i ≠ p.2 i at h
    change p.2 i = !(p.1 i)
    cases a : p.1 i <;> cases b : p.2 i <;> simp_all
  · intro h i
    change p.1 i ≠ p.2 i
    rw [h]; cases a : p.1 i <;> simp [flip, a]

private def waitingEquiv (t : ℕ) : {p : Wires t // Waiting p} ≃ Bits t where
  toFun p := p.val.1
  invFun w := ⟨coupled w, (waiting_iff_complement _).mpr rfl⟩
  left_inv p := Subtype.ext (Prod.ext rfl ((waiting_iff_complement _).mp p.property).symm)
  right_inv _ := rfl

private theorem card_bits (t : ℕ) : Fintype.card (Bits t) = 2^t := by simp [Bits]

/-- Each first word has exactly one partner which keeps the reader waiting.
Independent words range over the full product. -/
theorem independent_counts (t : ℕ) :
    Fintype.card {p : Wires t // Waiting p} = 2^t ∧ Fintype.card (Wires t) = 4^t := by
  refine ⟨(Fintype.card_congr (waitingEquiv t)).trans (card_bits t), ?_⟩
  rw [Fintype.card_prod, card_bits, ← mul_pow]; rfl

/-- The proportion uses the uniform law on the indicated finite sample space. -/
def fraction {α : Type*} [Fintype α] (event : α → Prop) [DecidablePred event] : ℚ :=
  Fintype.card {a // event a} / (Fintype.card α : ℚ)

theorem coupled_waits {t : ℕ} (w : Bits t) : Waiting (coupled w) := (waiting_iff_complement _).mpr rfl

theorem waiting_fractions (t : ℕ) :
    fraction (Waiting (t := t)) = 1/(2:ℚ)^t ∧
    fraction (fun w : Bits t => Waiting (coupled w)) = 1 := by
  unfold fraction
  rw [(independent_counts t).1, (independent_counts t).2,
    Fintype.card_congr (Equiv.subtypeUnivEquiv (coupled_waits (t := t))), card_bits]
  push_cast
  constructor
  · rw [show (4:ℚ) = 2*2 by norm_num, mul_pow]
    field_simp
  · exact div_self (by positivity)

def wire {t : ℕ} (right : Bool) (p : Wires t) : Bits t := if right then p.2 else p.1

/-- Fix either wire in the independent experiment. The other is a free word. -/
private def freeWire {t : ℕ} (right : Bool) (w : Bits t) :
    {p : Wires t // wire right p = w} ≃ Bits t where
  toFun p := wire (!right) p.val
  invFun v := ⟨if right then (v,w) else (w,v), by cases right <;> rfl⟩
  left_inv := by
    rintro ⟨⟨u,v⟩,h⟩
    apply Subtype.ext
    cases right
    · exact Prod.ext h.symm rfl
    · exact Prod.ext rfl h.symm
  right_inv v := by cases right <;> rfl

private theorem coupled_fiber {t : ℕ} (right : Bool) (w : Bits t) :
    Fintype.card {v : Bits t // wire right (coupled v) = w} = 1 := by
  cases right with
  | false => exact @Fintype.card_subtype_eq (Bits t) w (Subtype.fintype _)
  | true =>
    have same (v : Bits t) : wire true (coupled v) = w ↔ v = flip w := by
      change flip v = w ↔ _
      exact ⟨fun h => (flip_twice v).symm.trans (congrArg flip h), fun h => h ▸ flip_twice w⟩
    exact (Fintype.card_congr (Equiv.subtypeEquivRight same)).trans (Fintype.card_subtype_eq _)

/-- The probability of each entire word on either wire is identical in the two
experiments, even though their joint waiting probabilities differ for t > 0. -/
theorem wire_marginals {t : ℕ} (right : Bool) (w : Bits t) :
    fraction (fun p : Wires t => wire right p = w) = 1/(2:ℚ)^t ∧
    fraction (fun v : Bits t => wire right (coupled v) = w) = 1/(2:ℚ)^t := by
  unfold fraction
  rw [Fintype.card_congr (freeWire right w), (independent_counts t).2, coupled_fiber, card_bits]
  push_cast
  refine ⟨?_, rfl⟩
  rw [show (4:ℚ) = 2*2 by norm_num, mul_pow]
  field_simp

end Landfall.WaitingLaw
