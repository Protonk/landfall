import Arithmetic.OuterCylinder
import Arithmetic.ReleaseRegister
import Arithmetic.Registered

/-! A held-quotient release calibrates a receiver on one run. On later runs
the receiver can retain an outer-cylinder segment and add it to another. -/

namespace Landfall.Splice

open Pulse
open LastBit (cutPrefix)
open NamedRuns (heldWeights eight)

/-- False selects run A, true selects B. In both cases the final input is an actual 1. -/
noncomputable def heldRelease (u : Bool) : Option (ℝ × ℕ) :=
  Release.run (SixBit.register false true) ReleaseRegister.namedHeldGate heldWeights (cutPrefix u ++ [true])

noncomputable abbrev heldLength (u : Bool) :=
  segment (SixBit.register false true) heldWeights (cutPrefix u)

theorem held_release (u : Bool) :
    let k := if u then 9 else 10
    heldRelease u = some (heldLength u, k) ∧ phaseWord k (heldLength u) = reference k (cutPrefix u) := by
  let M := SixBit.register false true
  let g := ReleaseRegister.namedHeldGate
  let p := cutPrefix u
  let k := if u then 9 else 10
  have live : Release.Live M g p := Release.live_at_layer M _ p 5 (by rfl)
  have arm : g p.length (state M p) = some k := by
    change ReleaseRegister.namedHeldGate (cutPrefix u).length (state (SixBit.register false true) (cutPrefix u)) =
      some (if u then 9 else 10)
    cases u <;> decide
  exact ⟨(Release.armed_release heldWeights live arm).1,
    ReleaseRegister.named_held_sound _ _ _ arm p ⟨rfl, rfl, live, ⟨u,rfl⟩⟩⟩

theorem held_release_value (u : Bool) :
    heldRelease u = some ((if u then 9/512 else 11/512), (if u then 9 else 10)) := by
  rw [(held_release u).1, heldLength, NamedRuns.held_segments]

/-- The same executable rule for either calibration word, with subtraction on the 256-cell circle. -/
def countBack (bits : List Bool) : Fin (2^8) := 128 - Fin.ofNat _ (Reader.address bits)

/-- The receiver reads eight pulses when the released horizon allows it and retains only a shift index. -/
noncomputable def calibrate (release : Option (ℝ × ℕ)) : Option (Fin (2^8)) := do
  let (length, horizon) ← release
  if 8 ≤ horizon then return countBack (phaseWord 8 length) else none

/-- A later run supplies the new length. The calibration was already made. -/
noncomputable def registeredPulse (shift : Option (Fin (2^8))) (length : ℝ) : Option (List Bool) :=
  shift.map fun j => Registered.read 1 8 j length

theorem calibration_run (u : Bool) :
    phaseWord 8 (heldLength u) = eight u ∧ Reader.address (phaseWord 8 (heldLength u)) = (if u then 4 else 5) ∧
    calibrate (heldRelease u) = some (if u then 124 else 123) := by
  have trace := (NamedRuns.held_eight u).trans (NamedRuns.native_eight u)
  refine ⟨trace, by rw [trace]; cases u <;> decide, ?_⟩
  rw [(held_release u).1]
  change (if 8 ≤ (if u then 9 else 10) then some (countBack (phaseWord 8 (heldLength u))) else none) = _
  rw [if_pos (by cases u <;> decide), trace]
  cases u <;> decide

theorem calibrated_phase (u : Bool) :
    (calibrate (heldRelease u)).map (Registered.gridPhase 8) = some (if u then 124/256 else 123/256) := by
  rw [(calibration_run u).2.2]
  cases u <;> norm_num [Registered.gridPhase]

theorem calibration_ceiling (s : Division.DigitState) :
    ¬∃ w, Release.SoundAt (SixBit.register false true) ReleaseRegister.namedHeldGate (fun _ => True) w 5 s 8 :=
  fun h => (by decide : ¬8 ≤ 5) ((ReleaseRegister.full_population_bound true _ s 8).mp h)

/-- A calibration gives A/B = 1/0. Repeating the identical rule on B gives 1/1.
Both readings on a later run agree with the native ones at the retained shift. -/
theorem calibration_control (fromB u : Bool) :
    let shift := calibrate (heldRelease fromB)
    registeredPulse shift (heldLength u) = some [fromB || !u] ∧
    registeredPulse shift (Registered.nativeLength u) = some [fromB || !u] := by
  simp only [registeredPulse, (calibration_run fromB).2.2, Option.map_some]
  let j : Fin (2^8) := if fromB then 124 else 123
  have delivered : Registered.read 1 8 j (heldLength u) = [fromB || !u] := by
    rw [Registered.read, heldLength, NamedRuns.held_segments]
    apply phaseWord_of_interval
    all_goals cases fromB <;> cases u <;> norm_num [j, Registered.gridPhase, Reader.address]
  exact ⟨congrArg some delivered, congrArg some ((Registered.held_all_eight_shifts u j).symm.trans delivered)⟩

abbrev cPrefix := OuterCylinder.waiting false 8

noncomputable def cRelease := Release.run OuterCylinder.machine OuterCylinder.gate OuterCylinder.weights (OuterCylinder.completed false 8)
noncomputable abbrev cLength := OuterCylinder.releasedLength false cPrefix.length

noncomputable def ratio (p : List Bool) := nativeRatio (2^p.length + Reader.address p)

theorem c_input : OuterCylinder.completed false 8 = List.replicate 10 false ++ [true] ∧
    ratio cPrefix = 2049/2048 :=
  ⟨rfl, by change nativeRatio 1024 = _; norm_num [nativeRatio]⟩

theorem c_length : cLength = 1/2048 := by
  norm_num [cLength, cPrefix, OuterCylinder.releasedLength, LastBit.spacing]

theorem outer_piece : cRelease = some (cLength, 11) ∧ phaseWord 11 cLength = reference 11 cPrefix :=
  OuterCylinder.outer_release false 8

/-- The receiver retains the first delivered length and adds the second. A horizon
for the sum would need its own evidence. -/
noncomputable def splice (first second : Option (ℝ × ℕ)) : Option ℝ := do
  let (x, _) ← first
  let (y, _) ← second
  return x + y

noncomputable def joinedLength (u : Bool) := cLength + heldLength u
noncomputable def productRatio (u : Bool) := ratio (cutPrefix u) * ratio cPrefix
noncomputable def joinedPhase (u : Bool) := Real.logb 2 (productRatio u)

theorem splice_lengths (u : Bool) :
    splice cRelease (heldRelease u) = some (joinedLength u) ∧
    joinedLength u = (if u then 37/2048 else 45/2048) := by
  rw [outer_piece.1, (held_release u).1]
  refine ⟨rfl, ?_⟩
  rw [joinedLength, c_length, heldLength, NamedRuns.held_segments]
  cases u <;> norm_num

private theorem named_ratio (u : Bool) : ratio (cutPrefix u) = if u then 77/76 else 65/64 := by
  cases u
  · exact NamedRuns.named_ratios.1
  · exact NamedRuns.named_ratios.2

theorem product_phase (u : Bool) : joinedPhase u = Registered.nativeLength u + Real.logb 2 (ratio cPrefix) := by
  have pos : ratio (cutPrefix u) ≠ 0 := by rw [named_ratio]; cases u <;> norm_num
  rw [joinedPhase, productRatio, Real.logb_mul pos (by rw [c_input.2]; norm_num)]
  rfl

private theorem product_normalized (u : Bool) : productRatio u ∈ Set.Ico 1 2 := by
  rw [productRatio, named_ratio, c_input.2]
  cases u <;> norm_num

theorem product_phaseWord (u : Bool) (k : ℕ) : phaseWord k (joinedPhase u) = word squareStep k (productRatio u) := by
  rw [square_word_eq_double (product_normalized u), joinedPhase, phaseWord_normalized (log_normalized (product_normalized u))]

/-- Both native products land in cell five. Each certificate squares the rational
product itself, by cross-multiplied integer bounds on its 256th power. -/
theorem product_eight (u : Bool) : word squareStep 8 (productRatio u) = eight false := by
  rw [productRatio, named_ratio, c_input.2]
  cases u
  · rw [if_neg (by decide : ¬false = true)]
    rw [show (65/64:ℝ)*(2049/2048) = ((65*2049:ℕ):ℝ)/(64*2048:ℕ) by norm_num]
    exact square_word_of_powers (65*2049) (64*2048) (by decide) (by decide) (by decide) _ _ rfl
      (by decide +kernel) (by decide +kernel)
  · rw [if_pos rfl]
    rw [show (77/76:ℝ)*(2049/2048) = ((77*2049:ℕ):ℝ)/(76*2048:ℕ) by norm_num]
    exact square_word_of_powers (77*2049) (76*2048) (by decide) (by decide) (by decide) _ _ rfl
      (by decide +kernel) (by decide +kernel)

theorem delivered_eight (u : Bool) : phaseWord 8 (joinedLength u) = eight u := by
  rw [(splice_lengths u).2]
  cases u
  · exact phaseWord_of_interval (by norm_num) _ _ rfl (by change (5:ℝ) ≤ _ ∧ _ < 5+1; norm_num)
  · exact phaseWord_of_interval (by norm_num) _ _ rfl (by change (4:ℝ) ≤ _ ∧ _ < 4+1; norm_num)

/-- The table of individual depth-eight addresses, native then delivered. -/
theorem component_addresses (u : Bool) :
    let j := if u then 4 else 5
    (Reader.address (reference 8 (cutPrefix u)), Reader.address (phaseWord 8 (heldLength u))) = (j,j) ∧
    (Reader.address (reference 8 cPrefix), Reader.address (phaseWord 8 cLength)) = (0,0) := by
  have shorter := congrArg (List.take 8) outer_piece.2
  simp only [phaseWord, reference, take_word _ (by decide : 8 ≤ 11)] at shorter
  change phaseWord 8 cLength = reference 8 cPrefix at shorter
  rw [shorter, Rising.waiting_zeros cPrefix (by decide), Rising.zero_address, NamedRuns.native_eight,
    (calibration_run u).2.1]
  cases u <;> decide

theorem joined_addresses (u : Bool) :
    (Reader.address (word squareStep 8 (productRatio u)), Reader.address (phaseWord 8 (joinedLength u))) =
      (5, if u then 4 else 5) := by
  rw [product_eight, delivered_eight]; cases u <;> rfl

private theorem shift_of_eight {x y : ℝ} (h : phaseWord 8 x = phaseWord 8 y) (j : Fin (2^8)) :
    Registered.read 1 8 j x = Registered.read 1 8 j y := (Registered.registered_iff x y 1 8 (by decide)).mpr h j

theorem splice_geometry :
    (∀ j : Fin (2^8), Registered.read 1 8 j (joinedPhase false) = Registered.read 1 8 j (joinedPhase true)) ∧
    ¬(∀ j : Fin (2^8), Registered.read 1 8 j (joinedLength false) = Registered.read 1 8 j (joinedLength true)) := by
  refine ⟨shift_of_eight (by rw [product_phaseWord, product_phaseWord, product_eight, product_eight]), ?_⟩
  intro identical
  have eq := (Registered.registered_iff _ _ 1 8 (by decide)).mp identical
  change phaseWord 8 _ = phaseWord 8 _ at eq
  rw [delivered_eight, delivered_eight] at eq
  exact (by decide : eight false ≠ eight true) eq

/-- At the calibrated shift both native products emit 1. The delivered A+C emits 1
and the delivered B+C emits 0. -/
theorem registered_splices (u : Bool) :
    registeredPulse (calibrate (heldRelease false)) (joinedPhase u) = some [true] ∧
    registeredPulse (calibrate (heldRelease false)) (joinedLength u) = some [!u] := by
  have same {x y : ℝ} (h : phaseWord 8 x = phaseWord 8 y) :
      registeredPulse (calibrate (heldRelease false)) x = registeredPulse (calibrate (heldRelease false)) y := by
    rw [registeredPulse, registeredPulse, (calibration_run false).2.2]
    exact congrArg some (shift_of_eight h 123)
  constructor
  · apply (same (y := heldLength false) ?_).trans (calibration_control false false).1
    rw [product_phaseWord, product_eight, (calibration_run false).1]
  · apply (same (y := heldLength u) ?_).trans (calibration_control false u).1
    rw [delivered_eight, (calibration_run u).1]

/-- The component horizons hold on B and C. On B+C the very first registered
pulse differs at the shift retained from the separate A calibration. -/
theorem certified_splice_fails :
    phaseWord 9 (heldLength true) = reference 9 (cutPrefix true) ∧
    phaseWord 11 cLength = reference 11 cPrefix ∧
    registeredPulse (calibrate (heldRelease false)) (joinedPhase true) = some [true] ∧
    registeredPulse (calibrate (heldRelease false)) (joinedLength true) = some [false] :=
  ⟨(held_release true).2, outer_piece.2, registered_splices true⟩

end Landfall.Splice
