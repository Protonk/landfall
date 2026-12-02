import Arithmetic.DepartureMass

namespace Landfall.CoordinateReading

open Pulse (state logEstimate)
open ReadingPair (mark)

variable {σ : Type} (M : SixBit.Machine σ) (w : Reader.Charge σ)

/-- An installation chosen before the run, keeping the charges on incoming ones. -/
def zeroFalse (w : Reader.Charge σ) : Reader.Charge σ :=
  fun i s b => if b then w i s true else 0

theorem same_releases (g : Release.Gate σ) (xs : List Bool) :
    Release.run M g (zeroFalse w) xs = Release.run M g w xs := by
  simp [Release.run_eq_scan, zeroFalse]

theorem same_soundness (g : Release.Gate σ) (source : List Bool → Prop) :
    Release.Sound M g source (zeroFalse w) ↔ Release.Sound M g source w := by
  simp only [Release.Sound, Release.SoundAt, Pulse.Agrees, Pulse.segment_charge, zeroFalse, if_true]

theorem zero_step (p : List Bool) :
    logEstimate M w (p ++ [false]) = logEstimate M w p + w p.length (state M p) false := by
  simp only [logEstimate, ReadingPair.mark_zero, Reader.run_snoc, Nat.zero_add, state]
  ring

theorem zero_padding (p : List Bool) :
    logEstimate M (zeroFalse w) (p ++ [false]) = logEstimate M (zeroFalse w) p := by
  simp [zero_step, zeroFalse]

/-- Constancy along the fibers of the exact native coordinate. -/
def Consistent {α : Type*} (f : List Bool → α) := ∀ p q, mark p = mark q → f p = f q

private theorem append_zeros {α : Type*} {f : List Bool → α}
    (h : ∀ p, f (p ++ [false]) = f p) (p : List Bool) (n : ℕ) :
    f (p ++ List.replicate n false) = f p := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ', ← List.append_assoc, h, ih]

theorem same_mark_iff_padding {p q : List Bool} (len : p.length ≤ q.length) :
    mark p = mark q ↔ p ++ List.replicate (q.length-p.length) false = q := by
  let r := p ++ List.replicate (q.length-p.length) false
  have hr : mark r = mark p := append_zeros ReadingPair.mark_zero _ _
  have eq : r.length = q.length := by simp [r, Nat.add_sub_of_le len]
  constructor
  · intro h
    apply Reader.address_injective_at_length eq
    have atDepth := hr.trans h
    simpa [mark, SquareCarry.edge, eq] using atDepth
  · intro h
    exact hr.symm.trans (congrArg mark h)

theorem consistent_iff_padding {α : Type*} (f : List Bool → α) :
    Consistent f ↔ ∀ p, f (p ++ [false]) = f p := by
  constructor
  · exact fun h p => h _ _ (ReadingPair.mark_zero p)
  · intro pad p q same
    have ordered {a b : List Bool} (len : a.length ≤ b.length) (eq : mark a = mark b) : f a = f b :=
      (append_zeros pad a _).symm.trans (congrArg f ((same_mark_iff_padding len).1 eq))
    rcases le_total p.length q.length with hp | hq
    · exact ordered hp same
    · exact (ordered hq same.symm).symm

theorem lifted_iff : Consistent (logEstimate M w) ↔ ∀ p, w p.length (state M p) false = 0 := by
  simp [consistent_iff_padding, zero_step]

theorem phase_iff : Consistent (fun p => Int.fract (logEstimate M w p)) ↔
    ∀ p, ∃ z : ℤ, w p.length (state M p) false = z := by
  simp [consistent_iff_padding, Int.fract_eq_fract, zero_step]

theorem consistent_installation : Consistent (logEstimate M (zeroFalse w)) :=
  (consistent_iff_padding _).2 (zero_padding M w)

/-- A mathematical evaluation on the range of finite native marks. Any naming word
    yields the same result. Choosing a word from an exact real is a separate operation. -/
noncomputable def onDyadic (x : Set.range mark) : ℝ :=
  logEstimate M (zeroFalse w) x.property.choose

theorem evaluate_dyadic (p : List Bool) : onDyadic M w ⟨mark p,p,rfl⟩ = logEstimate M (zeroFalse w) p :=
  consistent_installation M w _ p (Exists.choose_spec (show mark p ∈ Set.range mark from ⟨p,rfl⟩))

theorem finite_mark_range (p : List Bool) : mark p ∈ Set.Ico 1 2 := by
  have bound : (Reader.address p : ℝ) < (2:ℝ)^p.length := by exact_mod_cast SquareCarry.address_lt p
  constructor
  · exact le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _) (by positivity))
  · change 1+Reader.address p/(2:ℝ)^p.length < 2
    linarith only [(div_lt_one (by positivity : 0<(2:ℝ)^p.length)).2 bound]

/-- An alternative consistent table moves the first right reading by a prescribed amount. -/
noncomputable def moveFirst (w : Reader.Charge σ) (c : ℝ) : Reader.Charge σ :=
  fun i s b => if b then w i s true + (if i = 0 then c else 0) else 0

theorem moveFirst_consistent (c : ℝ) : Consistent (logEstimate M (moveFirst w c)) :=
  (lifted_iff ..).2 (by simp [moveFirst])

private theorem scanned_armed (g : Release.Gate σ) (i s) (xs : List Bool) {e}
    (he : Release.scan M g i s xs = some e) : g e.depth e.incoming = some e.horizon := by
  induction xs generalizing i s with
  | nil => simp [Release.scan] at he
  | cons b xs ih =>
    cases b <;> simp only [Release.scan, Bool.false_eq_true, if_false, if_true] at he
    · exact ih _ _ he
    · cases hg : g i s with
      | none => rw [hg] at he; exact ih _ _ he
      | some k => rw [hg] at he; cases he; exact hg

theorem unarmed_initial (g : Release.Gate σ) (off : ∀ s, g 0 s = none) (c : ℝ) (xs : List Bool) :
    Release.run M g (moveFirst w c) xs = Release.run M g (zeroFalse w) xs := by
  simp only [Release.run_eq_scan]
  cases h : Release.scan M g 0 M.start xs with
  | none => rfl
  | some e =>
    have armed := scanned_armed M g _ _ _ h
    have ne : e.depth ≠ 0 := by intro hz; simp [hz, off] at armed
    simp [moveFirst, zeroFalse, ne]

theorem moved_tie (c : ℝ) :
    let M := DepartureMass.latest
    let w := DepartureMass.charge
    Release.endpoints M DepartureMass.gate (moveFirst w c) 0 M.start 0 [true,true] =
      some ⟨1/2+c, 5/8+c, 2⟩ := by
  dsimp only
  have live : Release.Live DepartureMass.latest DepartureMass.gate [true] := Release.live_at_layer DepartureMass.latest (fun _ => 2) [true] 1 (by simp)
  rw [show [true,true] = [true] ++ [true] by rfl, Release.armed_endpoints (moveFirst DepartureMass.charge c) live (k := 2) (by rfl)]
  simp [logEstimate, moveFirst, mark, Reader.run, DepartureMass.charge, DepartureMass.latest,
    SquareCarry.edge, Reader.address, List.foldl, Bool.toNat]
  ring_nf

end Landfall.CoordinateReading
