import Arithmetic.CoordinateReading
import Arithmetic.FittedMarks
import Arithmetic.Join

/-! Scratch experiment on the native cell [1, 3/2]. -/
namespace Landfall.BenfordExtract

open Pulse

/-- An additive midpoint table with one reading at the shared middle coordinate. -/
theorem midpoint_balance (a b : ℝ) (c : Charges)
    (same : FittedMarks.reading FittedMarks.midpoint a b c false true =
      FittedMarks.reading FittedMarks.midpoint a b c true false) :
    let A := FittedMarks.reading FittedMarks.midpoint a b c
    A true true - A false false = 2 * (A false true - A false false) := by
  dsimp [FittedMarks.reading, FittedMarks.midpoint, Probes.sample, Charges.score] at *
  linarith

private theorem native_words :
    reference 4 [false] = [false,true,false,true] ∧
    reference 4 [] = [true,false,false,true] := by
  norm_num [reference, nativeRatio, Reader.address, word, squareStep]

private theorem chord_words :
    phaseWord 3 (Real.logb 2 (3/2) / 2) = reference 3 [false] ∧
    phaseWord 3 (Real.logb 2 (3/2)) = reference 3 [] := by
  have lo := (powers_le_iff 3 2 8 4 (by decide) (by decide)).1 (by decide)
  have hi := not_le.mp (fun h => (by decide : ¬ 2^5*2^8 ≤ (3:ℕ)^8)
    ((powers_le_iff 3 2 8 5 (by decide) (by decide)).2 h))
  norm_num at lo hi
  norm_num [reference, nativeRatio, Reader.address, word, squareStep]
  constructor
  · apply phaseWord_of_interval (z := Real.logb 2 (3/2)/2) (by constructor <;> linarith)
      3 [false,true,false] rfl
    norm_num [Reader.address, Bool.toNat]
    constructor <;> linarith
  · apply phaseWord_of_interval (z := Real.logb 2 (3/2)) (by constructor <;> linarith)
      3 [true,false,false] rfl
    norm_num [Reader.address, Bool.toNat]
    exact ⟨lo,hi⟩

/-- Every sharp local fit passes both three-pulse tests when measured from its actual
    00 reading. This statement concerns the fit, before specifying a streaming machine. -/
theorem sharp_three_pulses (c : Charges)
    (fit : Fits (FittedMarks.midpoint.target 1 (3/2)) c.score
      (FittedMarks.midpoint.loss (3/2-1))) :
    let A := FittedMarks.reading FittedMarks.midpoint 1 (3/2) c
    phaseWord 3 (A false true - A false false) = reference 3 [false] ∧
    phaseWord 3 (A true true - A false false) = reference 3 [] := by
  let A := FittedMarks.reading FittedMarks.midpoint 1 (3/2) c
  let τ := FittedMarks.midpoint.loss (3/2-1)
  have err (u v) : A u v - Real.logb 2 (FittedMarks.midpoint.sample 1 (3/2) u v) =
      if u = v then τ else -τ := by
    simpa only [A, τ, div_one] using FittedMarks.cell_errors FittedMarks.midpoint
      (a := 1) (b := 3/2) (by norm_num) (by norm_num) c (by simpa only [div_one] using fit) u v
  have left := err false false
  have right := err true true
  have mid₁ := err false true
  have mid₂ := err true false
  norm_num [FittedMarks.midpoint, Probes.sample] at left right mid₁ mid₂
  have balance := midpoint_balance 1 (3/2) c (by change A false true = A true false; linarith)
  change A true true - A false false = 2*(A false true - A false false) at balance
  have full : A true true - A false false = Real.logb 2 (3/2) := by linarith
  have half : A false true - A false false = Real.logb 2 (3/2)/2 := by linarith
  change phaseWord 3 (A false true - A false false) = _ ∧ phaseWord 3 (A true true - A false false) = _
  rw [full, half]
  exact chord_words

/-- Even arbitrary integer windings of the measured lengths cannot make both words fit
    a doubled midpoint displacement. -/
theorem four_pulses_conflict (m : ℝ)
    (mid : phaseWord 4 m = reference 4 [false])
    (right : phaseWord 4 (2*m) = reference 4 []) : False := by
  have hm := (Join.phaseWord_iff_cell [false,true,false,true] m).1 (mid.trans native_words.1)
  have hr := (Join.phaseWord_iff_cell [true,false,false,true] (2*m)).1 (right.trans native_words.2)
  norm_num [Join.cell, Join.lower, Join.upper, Reader.address, Bool.toNat, Set.mem_Ico] at hm hr
  have range : 2 * Int.fract m ∈ Set.Ico 0 1 := by constructor <;> linarith [hm.1, hm.2]
  have split : 2*m = 2*Int.fract m + ((2*⌊m⌋ : ℤ) : ℝ) := by
    push_cast
    linarith only [Int.fract_add_floor m]
  rw [split, Int.fract_add_intCast, Int.fract_eq_self.mpr range] at hr
  linarith [hm.1, hr.2]

/-- Probe labels index coordinates. The native input bits spell those coordinates. -/
def nativeName : Bool → Bool → List Bool
  | false, false => []
  | true, true => [true]
  | _, _ => [false,true]

def firstTwo {σ} (h : ℕ) : Release.Gate σ := fun i _ => if i < 2 then some h else none

theorem firstTwo_sound_iff {σ} (M : SixBit.Machine σ) (w : Reader.Charge σ) (h : ℕ) :
    Release.Sound M (firstTwo h) (fun _ => True) w ↔
      Agrees M w [] h ∧ Agrees M w [false] h := by
  constructor
  · intro sound
    exact ⟨sound 0 (state M []) h rfl [] ⟨rfl,rfl,rfl,trivial⟩,
      sound 1 (state M [false]) h rfl [false] ⟨rfl,rfl,rfl,trivial⟩⟩
  · rintro ⟨right,mid⟩ n s k arm p ⟨len,_,live,_⟩
    unfold firstTwo at arm
    split at arm
    · have eq := Option.some.inj arm
      subst k
      cases p with
      | nil => exact right
      | cons b rest =>
        cases rest with
        | nil =>
          cases b
          · exact mid
          · simp [Release.Live, Release.scan, firstTwo] at live
        | cons b' tail => simp at len; omega
    · contradiction

def SameReadings {σ} (M : SixBit.Machine σ) (w : Reader.Charge σ) (c : Charges) (origin : ℝ) :=
  ∀ u v, FittedMarks.reading FittedMarks.midpoint 1 (3/2) c u v =
    logEstimate M w (nativeName u v) + origin

theorem three_pulse_installation {σ} (M : SixBit.Machine σ) (w : Reader.Charge σ)
    (consistent : CoordinateReading.Consistent (logEstimate M w))
    (c : Charges) (origin : ℝ) (placed : SameReadings M w c origin)
    (fit : Fits (FittedMarks.midpoint.target 1 (3/2)) c.score (FittedMarks.midpoint.loss (3/2-1))) :
    Release.Sound M (firstTwo 3) (fun _ => True) w := by
  have root : logEstimate M w [false] = logEstimate M w [] :=
    consistent _ _ (ReadingPair.mark_zero [])
  obtain ⟨mid,right⟩ := sharp_three_pulses c fit
  unfold SameReadings at placed
  simp only [placed, nativeName, add_sub_add_right_eq_sub] at mid right
  apply (firstTwo_sound_iff M w 3).2
  simpa only [Agrees, segment, root, List.nil_append, List.cons_append] using And.intro right mid

/-- The same installed readings serve as the four probes up to one common origin.
    The gate offers four pulses before either of the first two bits. -/
theorem no_four_pulse_installation {σ} (M : SixBit.Machine σ) (w : Reader.Charge σ)
    (consistent : CoordinateReading.Consistent (logEstimate M w))
    (c : Charges) (origin : ℝ) (placed : SameReadings M w c origin) :
    ¬ Release.Sound M (firstTwo 4) (fun _ => True) w := by
  intro sound
  obtain ⟨right,mid⟩ := (firstTwo_sound_iff M w 4).1 sound
  unfold SameReadings at placed
  have root : logEstimate M w [false] = logEstimate M w [] :=
    consistent _ _ (ReadingPair.mark_zero [])
  have balance := midpoint_balance 1 (3/2) c ((placed false true).trans (placed true false).symm)
  dsimp only at balance
  simp only [placed, nativeName] at balance
  have twice : segment M w [] = 2 * segment M w [false] := by
    simp only [segment, List.nil_append, List.cons_append, root]
    linarith only [balance]
  apply four_pulses_conflict (segment M w [false]) mid
  rwa [← twice]

end Landfall.BenfordExtract
