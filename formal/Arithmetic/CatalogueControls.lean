import Arithmetic.SourceCatalogue

/-! Release controls from Fable’s loopback audit, promoted from its pinned checks,
and a replacement installation for arbitrary mixtures on the same two-entry source. -/
namespace Landfall.CatalogueControls

open SourceCatalogue
open Pulse (phaseWord reference)
open DepartureMass (latest)

theorem deep_segment_any (a b : Bool) :
    Pulse.segment latest deepCharge [a,b] = if b then 1/8 else 3/16 := by
  rw [Pulse.segment_charge]
  cases a <;> cases b <;>
    norm_num [deepCharge, LastBit.spacing, Pulse.state, latest, Reader.stateAfter]

def layerTwoRatio (a b : Bool) : ℚ :=
  match a, b with
  | false, false => 9/8
  | false, true => 11/10
  | true, false => 13/12
  | true, true => 15/14

theorem layer_two_entry (a b : Bool) : Splice.ratio [a,b] = (layerTwoRatio a b : ℝ) := by
  cases a <;> cases b <;>
    norm_num [Splice.ratio, Pulse.nativeRatio, Reader.address, layerTwoRatio]

/-- All four layer-two prefixes have native two-pulse word 00. -/
theorem layer_two_words (a b : Bool) : reference 2 [a,b] = [false,false] := by
  have range : layerTwoRatio a b ∈ Set.Ico 1 2 := by cases a <;> cases b <;> decide +kernel
  rw [Pulse.reference_log, Pulse.ratio_at_marks]
  change phaseWord 2 (Real.logb 2 (Splice.ratio [a,b])) = _
  rw [layer_two_entry, ← RatioRecord.read_ratio _ _ range]
  cases a <;> cases b <;> decide +kernel

/-- `deepCharge` keeps its two-pulse promise on every layer-two prefix, not only on
    `deepSource`. -/
theorem deep_sound_unrestricted : Release.Sound latest deepGate (fun _ => True) deepCharge := by
  intro m s k arm p eligible
  by_cases hm : m = 2
  · subst hm
    have hk : 2 = k := by simpa [deepGate, Release.atLayer] using arm
    subst hk
    obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp eligible.1
    rw [Pulse.Agrees, deep_segment_any, layer_two_words]
    cases b <;> norm_num [phaseWord, Int.fract, Pulse.word, Pulse.doubleStep]
  · simp [deepGate, Release.atLayer, hm] at arm

/-- First native pulse of three copies, for each of the four layer-two prefixes. -/
theorem layer_two_triple (a b : Bool) :
    phaseWord 1 (3 * Real.logb 2 (Splice.ratio [a,b])) = [!a && !b] := by
  have range : (layerTwoRatio a b)^3 ∈ Set.Ico 1 2 := by cases a <;> cases b <;> decide +kernel
  have cube : Real.logb 2 (((layerTwoRatio a b)^3 : ℚ) : ℝ) = 3 * Real.logb 2 (layerTwoRatio a b) := by
    rw [Rat.cast_pow, Real.logb_pow]
    norm_num
  rw [layer_two_entry, ← cube, ← RatioRecord.read_ratio _ _ range]
  cases a <;> cases b <;> decide +kernel

/-- The same installed table, the same gate, input 101: a valid two-pulse release of 3/16
    whose three copies give first pulse 1 where the native sum gives 0. -/
theorem retained_triple_fails_on_10 :
    let piece := Release.run latest deepGate deepCharge [true,false,true]
    piece = some (3/16, 2) ∧
    phaseWord 2 (3/16) = reference 2 [true,false] ∧
    (ReleaseReuse.sumReleases (List.replicate 3 piece)).map (phaseWord 1) = some [true] ∧
    phaseWord 1 (3 * Real.logb 2 (Splice.ratio [true,false])) = [false] := by
  have live : Release.Live latest deepGate [true,false] :=
    Release.live_at_layer latest _ _ 2 (by simp)
  have rel : Release.run latest deepGate deepCharge [true,false,true] = some (3/16, 2) := by
    have h := (Release.armed_release deepCharge live (k := 2) rfl).1
    rw [deep_segment_any] at h
    simpa using h
  dsimp only
  refine ⟨rel, ?_, ?_, ?_⟩
  · rw [layer_two_words]
    norm_num [phaseWord, Int.fract, Pulse.word, Pulse.doubleStep]
  · rw [rel]
    norm_num [List.replicate_succ, ReleaseReuse.sumReleases, phaseWord, Int.fract, Pulse.word,
      Pulse.doubleStep]
  · simpa using layer_two_triple true false

/-- No charge table on `latest` passes the three-copy first-pulse test on both 00 and 10:
    the two prefixes reach the same state at the same layer. -/
theorem no_table_retains_on_latest (w : Reader.Charge Bool) :
    ¬ ∀ a : Bool, phaseWord 1 (3 * Pulse.segment latest w [a,false]) =
        phaseWord 1 (3 * Real.logb 2 (Splice.ratio [a,false])) := by
  intro h
  have same : Pulse.segment latest w [false,false] = Pulse.segment latest w [true,false] :=
    Pulse.merged_segment w rfl rfl
  have h0 := h false
  have h1 := h true
  rw [same, layer_two_triple] at h0
  rw [layer_two_triple] at h1
  simp [h0] at h1

/-! ### A second sound table and its homogeneous failure -/

theorem zero_deep_sound : Release.Sound latest deepGate deepSource (fun _ _ _ => 0) := by
  intro m s k arm p eligible
  obtain ⟨b, rfl⟩ := eligible.2.2.2
  have hm : m = 2 := eligible.1.symm
  subst hm
  have hk : 2 = k := by simpa [deepGate, Release.atLayer] using arm
  subst hk
  rw [Pulse.Agrees, Pulse.segment_charge, (deep_words b).1]
  norm_num [LastBit.spacing, phaseWord, Int.fract, Pulse.word, Pulse.doubleStep]

theorem zero_deep_triple_fails :
    let piece := Release.run latest deepGate (fun _ _ _ => 0) [false,false,true]
    (ReleaseReuse.sumReleases (List.replicate 3 piece)).map (phaseWord 1) = some [false] ∧
    phaseWord 1 (3 * Real.logb 2 (Splice.ratio [false,false])) = [true] := by
  have live : Release.Live latest deepGate [false,false] :=
    Release.live_at_layer latest _ _ 2 (by simp)
  have rel : Release.run latest deepGate (fun _ _ _ => 0) [false,false,true] = some (1/8, 2) := by
    have h := (Release.armed_release (fun _ _ _ => (0:ℝ)) live (k := 2) rfl).1
    rw [Pulse.segment_charge] at h
    change Release.run latest deepGate (fun _ _ _ => 0) [false,false,true] = _ at h
    rw [h]
    norm_num [LastBit.spacing]
  dsimp only
  refine ⟨?_, by simpa using deep_triple false⟩
  rw [rel]
  norm_num [List.replicate_succ, ReleaseReuse.sumReleases, phaseWord, Int.fract, Pulse.word,
    Pulse.doubleStep]

/-! ### One pulse at layer one -/

def gateOne : Release.Gate Bool := Release.atLayer 1 fun _ => 1

theorem reference_one (b : Bool) : reference 1 [b] = [false] := by
  cases b <;> norm_num [reference, Pulse.word, Pulse.squareStep, Pulse.nativeRatio, Reader.address]

theorem gate_one_sound : Release.Sound latest gateOne (fun _ => True) (fun _ _ _ => 0) := by
  intro m s k arm p eligible
  by_cases hm : m = 1
  · subst hm
    have hk : 1 = k := by simpa [gateOne, Release.atLayer] using arm
    subst hk
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp eligible.1
    exact DepartureMass.zero_charge_one latest b
  · simp [gateOne, Release.atLayer, hm] at arm

theorem one_pulse_word {w} (sound : Release.Sound latest gateOne (fun _ => True) w) (b : Bool) :
    keepWord (Release.run latest gateOne w [b,true]) = some [false] := by
  have live : Release.Live latest gateOne [b] := Release.live_at_layer latest _ _ 1 (by simp)
  simpa only [List.cons_append, List.nil_append, reference_one] using
    (word_of_sound sound live trivial (k := 1) rfl)

theorem pair_first_pulse (b : Bool) :
    phaseWord 1 (2 * Real.logb 2 (Splice.ratio [b])) = [!b] := by
  have entry := (singleton_entry b).2
  have range : (singletonRatio b)^2 ∈ Set.Ico 1 2 := by cases b <;> decide +kernel
  have sq : Real.logb 2 (((singletonRatio b)^2 : ℚ) : ℝ) = 2 * Real.logb 2 (singletonRatio b) := by
    rw [Rat.cast_pow, Real.logb_pow]
    norm_num
  rw [← entry, ← sq, ← RatioRecord.read_ratio _ _ range]
  cases b <;> decide +kernel

/-- With one promised pulse at layer one, two words cannot give the first native pulse of
    two copies from one common entry. Same shape as `no_deep_word_decoder`. -/
theorem no_one_pulse_decoder {w} (sound : Release.Sound latest gateOne (fun _ => True) w) :
    ¬ ∃ decode : List (Option (List Bool)) → List Bool, ∀ b : Bool,
      decode (List.replicate 2 (keepWord (Release.run latest gateOne w [b,true]))) =
        phaseWord 1 (2 * Real.logb 2 (Splice.ratio [b])) := by
  rintro ⟨decode, correct⟩
  have first := correct false
  have second := correct true
  rw [one_pulse_word sound, pair_first_pulse] at first second
  exact (by decide : [!false] ≠ [!true]) (first.symm.trans second)

/-! ### Five pulses on the two-entry layer-two source -/

def gateFive : Release.Gate Bool := Release.atLayer 2 fun _ => 5

noncomputable def chargeFive : Reader.Charge Bool := fun layer saved incoming =>
  if layer = 2 ∧ saved = false ∧ incoming then 3/64 else 0

theorem five_segment (b : Bool) :
    Pulse.segment latest chargeFive [false,b] = if b then 1/8 else 11/64 := by
  rw [Pulse.segment_charge]
  cases b <;> norm_num [chargeFive, LastBit.spacing, Pulse.state, latest, Reader.stateAfter]

theorem five_reference (b : Bool) :
    reference 5 [false,b] = [false,false,true,false,!b] := by
  have range : deepRatio b ∈ Set.Ico 1 2 := by cases b <;> decide +kernel
  rw [Pulse.reference_log, Pulse.ratio_at_marks]
  change phaseWord 5 (Real.logb 2 (Splice.ratio [false,b])) = _
  rw [deep_entry, ← RatioRecord.read_ratio _ _ range]
  cases b <;> decide +kernel

theorem five_sound : Release.Sound latest gateFive deepSource chargeFive := by
  intro m s k arm p eligible
  obtain ⟨b, rfl⟩ := eligible.2.2.2
  have hm : m = 2 := eligible.1.symm
  subst hm
  have hk : 5 = k := by simpa [gateFive, Release.atLayer] using arm
  subst hk
  rw [Pulse.Agrees, five_segment, five_reference]
  cases b <;> norm_num [phaseWord, Int.fract, Pulse.word, Pulse.doubleStep]

/-- Same machine, same two-entry source, sound five-pulse promise: the promised words differ,
    so the catalogue receiver identifies the entry from the word alone. -/
theorem five_words_differ {w} (sound : Release.Sound latest gateFive deepSource w) :
    keepWord (Release.run latest gateFive w [false,false,true]) ≠
      keepWord (Release.run latest gateFive w [false,true,true]) := by
  have word (b : Bool) :
      keepWord (Release.run latest gateFive w [false,b,true]) = some [false,false,true,false,!b] := by
    have live : Release.Live latest gateFive [false,b] :=
      Release.live_at_layer latest _ _ 2 (by simp)
    simpa only [List.cons_append, List.nil_append, five_reference] using
      (word_of_sound sound live (show deepSource [false,b] from ⟨b,rfl⟩) (k := 5) rfl)
  rw [word, word]
  decide

/-! ### Mixed releases at the two-pulse gate -/

/-- Same table, same gate, same two-entry source as `retained_triple`. Two pieces from entry 00
    and one from entry 01: the three retained lengths add to 1/2 (first pulse 1), while the
    native sum log2((9/8)^2 * 11/10) has first pulse 0. -/
theorem mixed_triple_fails :
    let p0 := Release.run latest deepGate deepCharge [false,false,true]
    let p1 := Release.run latest deepGate deepCharge [false,true,true]
    (ReleaseReuse.sumReleases [p0,p0,p1]).map (phaseWord 1) = some [true] ∧
    phaseWord 1 (2 * Real.logb 2 (Splice.ratio [false,false]) +
      Real.logb 2 (Splice.ratio [false,true])) = [false] := by
  dsimp only
  constructor
  · rw [deep_release, deep_release]
    norm_num [ReleaseReuse.sumReleases, phaseWord, Int.fract, Pulse.word, Pulse.doubleStep]
  · have range : ((9/8:ℚ)^2 * (11/10)) ∈ Set.Ico 1 2 := by decide +kernel
    have eq : 2 * Real.logb 2 (Splice.ratio [false,false]) + Real.logb 2 (Splice.ratio [false,true]) =
        Real.logb 2 ((((9/8:ℚ)^2 * (11/10) : ℚ)) : ℝ) := by
      rw [deep_entry, deep_entry]
      simp only [deepRatio, Bool.false_eq_true, if_false, if_true]
      push_cast
      rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow]
      norm_num
    rw [eq, ← RatioRecord.read_ratio _ _ range]
    decide +kernel

/-- The affine increment at layer two is 1/8. On the releasing tick the eligible
charges are +1/16 at 00 and -1/16 at 01. -/
noncomputable def mixedCharge : Reader.Charge Bool := fun layer saved incoming =>
  if layer = 2 ∧ incoming then (if saved then -(1/16) else 1/16) else 0

private theorem mixed_segment (b : Bool) :
    Pulse.segment latest mixedCharge [false,b] = if b then 1/16 else 3/16 := by
  rw [Pulse.segment_charge]
  cases b <;> norm_num [mixedCharge, LastBit.spacing, Pulse.state, latest, Reader.stateAfter]

theorem mixed_release (b : Bool) :
    Release.run latest deepGate mixedCharge [false,b,true] = some ((if b then 1/16 else 3/16), 2) := by
  have live : Release.Live latest deepGate [false,b] := Release.live_at_layer latest _ _ 2 (by simp)
  simpa only [List.cons_append, List.nil_append, mixed_segment] using
    (Release.armed_release mixedCharge live (k := 2) rfl).1

theorem mixed_sound : Release.Sound latest deepGate deepSource mixedCharge := by
  intro m s k arm p eligible
  obtain ⟨b, rfl⟩ := eligible.2.2.2
  have hm : m = 2 := eligible.1.symm
  subst m
  have hk : 2 = k := by simpa [deepGate, Release.atLayer] using arm
  subst k
  rw [Pulse.Agrees, mixed_segment, (deep_words b).1]
  cases b <;> norm_num [phaseWord, Int.fract, Pulse.word, Pulse.doubleStep]

private theorem mixed_counts (m n : ℕ) (budget : m+n ≤ 3) :
    phaseWord 1 (m*(3/16)+n*(1/16)) =
      phaseWord 1 (m * Real.logb 2 (Splice.ratio [false,false]) +
                   n * Real.logb 2 (Splice.ratio [false,true])) := by
  let r : ℚ := (9/8)^m * (11/10)^n
  have hm : m ≤ 3 := by omega
  have hn : n ≤ 3 := by omega
  have range : r ∈ Set.Ico 1 2 := by
    dsimp [r]
    interval_cases m <;> interval_cases n <;> first | omega | decide +kernel
  have logs : Real.logb 2 (r : ℝ) = m * Real.logb 2 (Splice.ratio [false,false]) +
      n * Real.logb 2 (Splice.ratio [false,true]) := by
    rw [deep_entry, deep_entry]
    change Real.logb 2 (((9/8:ℚ)^m * (11/10)^n : ℚ) : ℝ) = _
    simp only [deepRatio, Bool.false_eq_true, if_false, if_true]
    push_cast
    rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow]
  rw [← logs, ← RatioRecord.read_ratio 1 r range]
  dsimp [r]
  interval_cases m <;> interval_cases n <;> first | omega |
    norm_num [phaseWord, Int.fract, Pulse.word, Pulse.doubleStep, Pulse.squareStep]

private theorem counted_sum (bits : List Bool) :
    ReleaseReuse.sumReleases (bits.map fun b => Release.run latest deepGate mixedCharge [false,b,true]) =
      some ((bits.count false : ℝ) * (3/16) + bits.count true * (1/16)) := by
  induction bits with
  | nil => simp [ReleaseReuse.sumReleases]
  | cons b bs ih =>
    rw [List.map_cons, ReleaseReuse.sumReleases, mixed_release, ih]
    cases b <;> simp <;> ring

/-- Any list of up to three executions, including mixtures in any order. Each Boolean
selects prefix 00 or 01 before the releasing 1. The test reads the actual sum. -/
theorem mixed_triples (bits : List Bool) (budget : bits.length ≤ 3) :
    (ReleaseReuse.sumReleases (bits.map fun b => Release.run latest deepGate mixedCharge [false,b,true])).map
      (phaseWord 1) = some (phaseWord 1 (bits.count false * Real.logb 2 (Splice.ratio [false,false]) +
        bits.count true * Real.logb 2 (Splice.ratio [false,true]))) := by
  have count (bs : List Bool) : bs.count false + bs.count true = bs.length := by
    induction bs with
    | nil => rfl
    | cons b bs ih => cases b <;> simp <;> omega
  rw [counted_sum, Option.map_some, mixed_counts _ _ (by rwa [count])]

end Landfall.CatalogueControls
