import Arithmetic.ReleaseReuse

/-! What a receiver can recover after reading the promised word and discarding the length. -/
namespace Landfall.SourceCatalogue

open Pulse (phaseWord reference)
open DepartureMass (latest gate)

/-- Read exactly the offered horizon. Only the finite word survives this projection. -/
noncomputable def keepWord (piece : Option (ℝ × ℕ)) : Option (List Bool) :=
  piece.map fun (length, horizon) => phaseWord horizon length

theorem word_of_sound {σ} {M : SixBit.Machine σ} {g : Release.Gate σ} {source w p k}
    (sound : Release.Sound M g source w) (live : Release.Live M g p) (permitted : source p)
    (arm : g p.length (Pulse.state M p) = some k) :
    keepWord (Release.run M g w (p ++ [true])) = some (reference k p) := by
  obtain ⟨length, delivered, agrees⟩ := Release.sound_release sound live permitted arm
  simp [keepWord, delivered, agrees]

/-- Index the native ratio by the input bit preceding the releasing 1. -/
def singletonRatio (b : Bool) : ℚ := if b then 7/6 else 5/4

/-- The installed singleton catalogue rejects every word outside its two entries. -/
def lookupRatio : List Bool → Option ℚ
  | [false, false] => some (singletonRatio true)
  | [false, true]  => some (singletonRatio false)
  | _ => none

theorem singleton_entry (b : Bool) :
    lookupRatio (reference 2 [b]) = some (singletonRatio b) ∧
    (singletonRatio b : ℝ) = Splice.ratio [b] := by
  rw [DepartureMass.reference_two]
  cases b <;> norm_num [lookupRatio, singletonRatio, Splice.ratio, Pulse.nativeRatio, Reader.address]

theorem singleton_word {w} (sound : Release.Sound latest gate (fun _ => True) w) (b : Bool) :
    keepWord (Release.run latest gate w [b,true]) = some [false, !b] := by
  have live : Release.Live latest gate [b] := Release.live_at_layer latest _ _ 1 (by simp)
  simpa only [List.cons_append, List.nil_append, DepartureMass.reference_two] using
    (word_of_sound sound live trivial (k := 2) rfl)

theorem lookup_release {w} (sound : Release.Sound latest gate (fun _ => True) w) (b : Bool) :
    (keepWord (Release.run latest gate w [b,true])).bind lookupRatio = some (singletonRatio b) := by
  rw [singleton_word sound, Option.bind_some]
  simpa only [DepartureMass.reference_two] using (singleton_entry b).1

theorem installed_lookups (b : Bool) :
    let recover := fun w => (keepWord (Release.run latest gate w [b,true])).bind lookupRatio
    [recover DepartureMass.charge, recover (ReleaseReuse.install (3/16) (5/16)),
      recover (ReleaseReuse.install (7/32) (10/32))] = List.replicate 3 (some (singletonRatio b)) := by
  dsimp only
  rw [lookup_release DepartureMass.gate_sound, lookup_release ReleaseReuse.pair_installation.1,
    lookup_release ReleaseReuse.triple_installation.1]
  rfl

/-- The executable receiver gets the two observed words and has the rational catalogue installed. -/
def readPair (k : ℕ) (first second : Option (List Bool)) : Option (List Bool) := do
  let r ← first.bind lookupRatio
  let s ← second.bind lookupRatio
  return RatioRecord.readProduct k r s

theorem read_pair {w} (sound : Release.Sound latest gate (fun _ => True) w) (b c : Bool) (k : ℕ) :
    let observed := fun bit => keepWord (Release.run latest gate w [bit,true])
    readPair k (observed b) (observed c) =
      some (phaseWord k (Real.logb 2 (Splice.ratio [b]) + Real.logb 2 (Splice.ratio [c]))) := by
  dsimp only
  have range (bit : Bool) : singletonRatio bit ∈ Set.Ico 1 2 := by cases bit <;> decide +kernel
  unfold readPair
  rw [lookup_release sound b, lookup_release sound c]
  change some (RatioRecord.readProduct k (singletonRatio b) (singletonRatio c)) = _
  rw [RatioRecord.product_pulses _ _ _ (range b) (range c), (singleton_entry b).2, (singleton_entry c).2]

theorem original_two_01 :
    let piece := Release.run latest gate DepartureMass.charge [false,true]
    Splice.splice piece piece = some (3/4) ∧ phaseWord 2 (3/4) = [true,true] ∧
    readPair 2 (keepWord piece) (keepWord piece) = some [true,false] := by
  refine ⟨ReleaseReuse.original_splice.1, ReleaseReuse.original_splice.2.1, ?_⟩
  rw [singleton_word DepartureMass.gate_sound]
  decide +kernel

/-- Remove whole turns from a positive rational product before reading its pulses.
    A product of n catalogue entries is below 2^(n+1), so n halvings suffice. -/
private def readWithHalvings (k : ℕ) : ℕ → ℚ → List Bool
  | 0, r => Pulse.word Pulse.squareStep k r
  | n+1, r => if 2 ≤ r then readWithHalvings k n (r/2) else Pulse.word Pulse.squareStep k r

private theorem halvings_correct (k n : ℕ) (r : ℚ) (lo : 1 ≤ r) (hi : r < 2^(n+1)) :
    readWithHalvings k n r = phaseWord k (Real.logb 2 r) := by
  induction n generalizing r with
  | zero => exact RatioRecord.read_ratio k r ⟨lo, by simpa using hi⟩
  | succ n ih =>
    rw [readWithHalvings]
    split
    next h =>
      have smaller : r/2 < 2^(n+1) := by rw [pow_succ (2:ℚ) (n+1)] at hi; linarith
      have pos : (0:ℝ) < r := by exact_mod_cast zero_lt_one.trans_le lo
      rw [ih _ (by linarith) smaller, Rat.cast_div, Rat.cast_ofNat, Real.logb_div pos.ne' (by norm_num),
        Real.logb_self_eq_one (by norm_num)]
      simp [phaseWord]
    next h => exact RatioRecord.read_ratio k r ⟨lo, lt_of_not_ge h⟩

/-- The receiver counts 00 and 01 and uses unbounded natural and rational arithmetic. -/
def readCounts (k m n : ℕ) : List Bool :=
  readWithHalvings k (m+n) (singletonRatio true ^ m * singletonRatio false ^ n)

theorem counted_pulses (k m n : ℕ) :
    readCounts k m n = phaseWord k (m*ReleaseReuse.x + n*ReleaseReuse.y) := by
  rw [ReleaseReuse.native_sum]
  apply halvings_correct
  · apply one_le_mul_of_one_le_of_one_le <;> apply one_le_pow₀ <;> decide +kernel
  · calc
      (7/6:ℚ)^m * (5/4)^n ≤ (2:ℚ)^m * 2^n :=
        mul_le_mul (pow_le_pow_left₀ (by norm_num) (by norm_num) m)
          (pow_le_pow_left₀ (by norm_num) (by norm_num) n) (by positivity) (by positivity)
      _ = 2^(m+n) := (pow_add ..).symm
      _ < 2^(m+n+1) := by rw [pow_succ]; linarith [pow_pos (by norm_num : (0:ℚ) < 2) (m+n)]

theorem counted_releases {w} (sound : Release.Sound latest gate (fun _ => True) w)
    (k : ℕ) (inputs : List Bool) :
    let words := inputs.map fun b => keepWord (Release.run latest gate w [b,true])
    readCounts k (words.count (some [false,false])) (words.count (some [false,true])) =
      phaseWord k (inputs.count true * ReleaseReuse.x + inputs.count false * ReleaseReuse.y) := by
  have counts (bits : List Bool) :
      let words := bits.map fun b => keepWord (Release.run latest gate w [b,true])
      words.count (some [false,false]) = bits.count true ∧ words.count (some [false,true]) = bits.count false := by
    induction bits with
    | nil => simp
    | cons b bs ih => cases b <;> simp_all [singleton_word sound]
  dsimp only
  rw [(counts inputs).1, (counts inputs).2, counted_pulses]

/-- The second catalogue consists of the prefixes 00 and 01, before the releasing 1. -/
def deepSource (p : List Bool) : Prop := ∃ b : Bool, p = [false,b]

def deepRatio (b : Bool) : ℚ := if b then 11/10 else 9/8

theorem deep_entry (b : Bool) : Splice.ratio [false,b] = (deepRatio b : ℝ) := by
  cases b <;> norm_num [Splice.ratio, Pulse.nativeRatio, Reader.address, deepRatio]

theorem deep_power_tests :
    9^4 < 2*8^4 ∧ 11^4 < 2*10^4 ∧ 2*8^6 < 9^6 ∧ 11^6 < 2*10^6 ∧
    9^3 < 2*8^3 ∧ 11^3 < 2*10^3 := by decide +kernel

theorem deep_words (b : Bool) :
    reference 2 [false,b] = [false,false] ∧
    phaseWord 2 (Real.logb 2 (Splice.ratio [false,b])) = [false,false] := by
  have range : deepRatio b ∈ Set.Ico 1 2 := by cases b <;> decide +kernel
  have h : phaseWord 2 (Real.logb 2 (Splice.ratio [false,b])) = [false,false] := by
    rw [deep_entry, ← RatioRecord.read_ratio _ _ range]
    cases b <;> decide +kernel
  refine ⟨?_, h⟩
  rw [Pulse.reference_log, Pulse.ratio_at_marks]
  exact h

theorem deep_triple (b : Bool) :
    phaseWord 1 (3 * Real.logb 2 (Splice.ratio [false,b])) = [!b] := by
  have range : (deepRatio b)^3 ∈ Set.Ico 1 2 := by cases b <;> decide +kernel
  have cube : Real.logb 2 (((deepRatio b)^3 : ℚ) : ℝ) = 3 * Real.logb 2 (deepRatio b) := by
    rw [Rat.cast_pow, Real.logb_pow]
    norm_num
  rw [deep_entry, ← cube, ← RatioRecord.read_ratio _ _ range]
  cases b <;> decide +kernel

def deepGate : Release.Gate Bool := Release.atLayer 2 fun _ => 2

/-- Only prefix 00 receives a charge among the two catalogue entries at the releasing tick. -/
noncomputable def deepCharge : Reader.Charge Bool := fun layer saved incoming =>
  if layer = 2 ∧ saved = false ∧ incoming then 1/16 else 0

private theorem deep_segment (b : Bool) :
    Pulse.segment latest deepCharge [false,b] = if b then 1/8 else 3/16 := by
  rw [Pulse.segment_charge]
  cases b <;> norm_num [deepCharge, LastBit.spacing, Pulse.state, latest, Reader.stateAfter]

theorem deep_sound : Release.Sound latest deepGate deepSource deepCharge := by
  intro m s k arm p eligible
  obtain ⟨b, rfl⟩ := eligible.2.2.2
  have hm : m = 2 := eligible.1.symm
  subst m
  have hk : 2 = k := by simpa [deepGate, Release.atLayer] using arm
  subst k
  rw [Pulse.Agrees, deep_segment, (deep_words b).1]
  cases b <;> norm_num [phaseWord, Int.fract, Pulse.word, Pulse.doubleStep]

theorem deep_release (b : Bool) :
    Release.run latest deepGate deepCharge [false,b,true] = some ((if b then 1/8 else 3/16), 2) := by
  have live : Release.Live latest deepGate [false,b] := Release.live_at_layer latest _ _ 2 (by simp)
  simpa only [List.cons_append, List.nil_append, deep_segment] using
    (Release.armed_release deepCharge live (k := 2) rfl).1

theorem deep_word {w} (sound : Release.Sound latest deepGate deepSource w) (b : Bool) :
    keepWord (Release.run latest deepGate w [false,b,true]) = some [false,false] := by
  have live : Release.Live latest deepGate [false,b] := Release.live_at_layer latest _ _ 2 (by simp)
  simpa only [List.cons_append, List.nil_append, (deep_words b).1] using
    (word_of_sound sound live (show deepSource [false,b] from ⟨b,rfl⟩) (k := 2) rfl)

/-- The three words are observations of three runs, all from a single unknown catalogue entry. -/
theorem no_deep_word_decoder {w} (sound : Release.Sound latest deepGate deepSource w) :
    ¬ ∃ decode : List (Option (List Bool)) → List Bool, ∀ b : Bool,
      decode (List.replicate 3 (keepWord (Release.run latest deepGate w [false,b,true]))) =
        phaseWord 1 (3 * Real.logb 2 (Splice.ratio [false,b])) := by
  rintro ⟨decode, correct⟩
  have first := correct false
  have second := correct true
  rw [deep_word sound, deep_triple] at first second
  exact (by decide : [!false] ≠ [!true]) (first.symm.trans second)

theorem retained_triple (b : Bool) :
    let piece := Release.run latest deepGate deepCharge [false,b,true]
    (ReleaseReuse.sumReleases (List.replicate 3 piece)).map (phaseWord 1) =
      some (phaseWord 1 (3 * Real.logb 2 (Splice.ratio [false,b]))) := by
  dsimp only
  rw [deep_release, deep_triple]
  cases b <;> norm_num [List.replicate_succ, ReleaseReuse.sumReleases,
    phaseWord, Int.fract, Pulse.word, Pulse.doubleStep]

end Landfall.SourceCatalogue
