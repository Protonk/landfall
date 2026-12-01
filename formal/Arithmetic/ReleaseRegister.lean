import Arithmetic.Release
import Arithmetic.Rising
import Arithmetic.NamedRuns

namespace Landfall.ReleaseRegister

open Release Pulse SixBit
open LastBit (cutPrefix)

def fiveBits (j : Fin 32) : List Bool :=
  [j.val.testBit 4, j.val.testBit 3, j.val.testBit 2, j.val.testBit 1, j.val.testBit 0]

private theorem addresses : ∀ j : Fin 32, Reader.address (fiveBits j) = j.val := by decide

theorem five_then_six (p : List Bool) (hp : p.length = 5) :
    reference 5 p = List.replicate 5 false ∧
    reference 6 p = List.replicate 5 false ++ [decide (Reader.address p ≤ 13)] := by
  have bound : Reader.address p < 32 := by simpa [hp] using SquareCarry.address_lt p
  exact ⟨Rising.waiting_zeros p hp.ge, by simpa only [hp, (Rising.depth_five ⟨_, bound⟩).1] using Rising.next_word p⟩

/-- Both values occur in every one of the three-residue, two-register states. -/
theorem all_six_straddle (hold : Bool) (s : Division.DigitState) :
    ∃ i j : Fin 32, i.val ≤ 13 ∧ 13 < j.val ∧ state (register false hold) (fiveBits i) = s ∧
      state (register false hold) (fiveBits j) = s := by
  obtain ⟨r, q⟩ := s
  have grid : ∀ hold : Bool, ∀ r : Fin 3, ∀ q : Bool, ∃ i j : Fin 32, i.val ≤ 13 ∧ 13 < j.val ∧
      state (register false hold) (fiveBits i) = ⟨r,q⟩ ∧ state (register false hold) (fiveBits j) = ⟨r,q⟩ := by
    decide +kernel
  exact grid hold r q

def fullGate : Gate Division.DigitState := atLayer 5 (fun _ => 5)
def namedOverwriteGate : Gate Division.DigitState := atLayer 5 (fun _ => 7)
def namedHeldGate : Gate Division.DigitState := atLayer 5 (fun s => if s.quotient then 9 else 10)
def Named (p : List Bool) := ∃ u, p = cutPrefix u

private theorem zero_five (hold : Bool) {p : List Bool} (hp : p.length = 5) :
    Agrees (register false hold) (fun _ _ _ => 0) p 5 := by
  rw [Agrees, segment_charge, add_zero, hp, (five_then_six p hp).1]
  apply phaseWord_of_interval (by norm_num [LastBit.spacing]) _ _ (by simp)
  norm_num [Rising.zero_address, LastBit.spacing]

private theorem at_layer_sound {σ} (M : Machine σ) (horizon : σ → ℕ) (source : List Bool → Prop) (w : Reader.Charge σ) :
    Sound M (atLayer 5 horizon) source w ↔ ∀ p : List Bool, p.length = 5 → source p →
      Agrees M w p (horizon (state M p)) := by
  constructor
  · intro sound p hp ok
    exact sound 5 _ _ (by simp [atLayer]) p ⟨hp, rfl, live_at_layer M horizon p 5 hp.le, ok⟩
  · intro fit m s k arm p hp
    by_cases hm : m = 5
    · subst m
      simp [atLayer] at arm
      simpa only [← arm, ← hp.2.1] using fit p hp.1 hp.2.2.2
    · simp [atLayer, hm] at arm

theorem full_gate_sound (hold : Bool) :
    Sound (register false hold) fullGate (fun _ => True) (fun _ _ _ => 0) :=
  (at_layer_sound ..).mpr fun _ hp _ => zero_five hold hp

/-- Each individual state has the same sharp bound, with all 32 inputs live at the cut. -/
theorem full_population_bound (hold : Bool) (horizon : Division.DigitState → ℕ) (s : Division.DigitState) (k : ℕ) :
    (∃ w, SoundAt (register false hold) (atLayer 5 horizon) (fun _ => True) w 5 s k) ↔ k ≤ 5 := by
  constructor
  · rintro ⟨w, sound⟩
    by_contra! big
    obtain ⟨i,j,lo,hi,si,sj⟩ := all_six_straddle hold s
    have member (v : Fin 32) (hv : state (register false hold) (fiveBits v) = s) :
        Eligible (register false hold) (atLayer 5 horizon) (fun _ => True) 5 s (fiveBits v) :=
      ⟨rfl, hv, live_at_layer _ horizon (fiveBits v) 5 (by rfl), trivial⟩
    have eq := (design_iff_common ..).mp ⟨w, sound⟩ _ _ (member i si) (member j sj)
    have clash := congrArg (List.take 6) eq
    simp only [reference, take_word _ (show 6 ≤ k by omega)] at clash
    change reference 6 (fiveBits i) = reference 6 (fiveBits j) at clash
    rw [(five_then_six (fiveBits i) rfl).2, (five_then_six (fiveBits j) rfl).2] at clash
    simp [addresses, lo, hi.not_ge] at clash
  · exact fun le => ⟨_, fun _ hp => agrees_shorter le (zero_five hold hp.1)⟩

theorem named_overwrite_sound :
    Sound (register false false) namedOverwriteGate Named (fun _ _ _ => 0) :=
  (at_layer_sound ..).mpr fun _ _ ⟨u, eq⟩ => eq ▸ NamedRuns.overwrite_seven u

theorem named_overwrite_bound (k : ℕ) :
    (∃ w, Sound (register false false) (atLayer 5 (fun _ => k)) Named w) ↔ k ≤ 7 := by
  rw [← NamedRuns.overwrite_horizon]
  constructor
  · rintro ⟨w, sound⟩
    exact ⟨w, fun u => (at_layer_sound ..).mp sound _ rfl ⟨u, rfl⟩⟩
  · rintro ⟨w, fit⟩
    exact ⟨w, (at_layer_sound ..).mpr fun _ _ ⟨u, eq⟩ => eq ▸ fit u⟩

theorem named_held_sound : Sound (register false true) namedHeldGate Named NamedRuns.heldWeights := by
  apply (at_layer_sound ..).mpr
  rintro _ _ ⟨u, rfl⟩
  cases u
  · exact NamedRuns.held_first_misses.1.1 10 (by decide)
  · exact NamedRuns.held_first_misses.2.1 9 (by decide)

theorem installed_held_limit (u : Bool) (k : ℕ) :
    Agrees (register false true) NamedRuns.heldWeights (cutPrefix u) k ↔ k ≤ (if u then 9 else 10) := by
  have limit {n} (h : NamedRuns.FirstMiss u (n+1)) :
      Agrees (register false true) NamedRuns.heldWeights (cutPrefix u) k ↔ k ≤ n :=
    ⟨fun hit => by by_contra! big; exact h.2 (agrees_shorter (by omega) hit), fun hk => h.1 _ (by omega)⟩
  cases u
  · exact limit NamedRuns.held_first_misses.1
  · exact limit NamedRuns.held_first_misses.2

/-- With the named source, one other real table supports every finite horizon on both named runs. -/
theorem named_held_all_horizons : ∃ w, ∀ k, Sound (register false true) (atLayer 5 (fun _ => k)) Named w := by
  let phase (u : Bool) := Rising.phase 5 (Reader.address (cutPrefix u))
  let w := ReadingPair.weights (fun _ => 0) (fun u => phase u - LastBit.spacing 5)
  refine ⟨w, fun k => (at_layer_sound ..).mpr ?_⟩
  rintro _ _ ⟨u, rfl⟩
  rw [Agrees, Rising.reference_phase, segment_readingPair]
  change phaseWord k (LastBit.spacing 5 + _ - _) = phaseWord k (phase u)
  simp [w, ReadingPair.realized_readings]

end Landfall.ReleaseRegister
