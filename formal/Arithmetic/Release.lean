import Arithmetic.PulseHorizon

namespace Landfall.Release

open Pulse

/-- The gate reads the layer and state before the next bit and may offer a horizon.
A zero consumes the tick and continues. -/
abbrev Gate (σ : Type) := ℕ → σ → Option ℕ

structure Event (σ : Type) where
  depth : ℕ
  incoming : σ
  horizon : ℕ
  deriving DecidableEq

/-- The first release event on an input. The receiver sees just the projection in `run`. -/
def scan {σ} (M : SixBit.Machine σ) (g : Gate σ) (i : ℕ) (s : σ) : List Bool → Option (Event σ)
  | [] => none
  | b :: bs =>
    match (if b then g i s else none) with
    | some k => some ⟨i, s, k⟩
    | none => scan M g (i+1) (M.step i s b) bs

abbrev Live {σ} (M : SixBit.Machine σ) (g : Gate σ) (p : List Bool) := scan M g 0 M.start p = none

/-- The two endpoint estimates and the offered horizon. No charge or transition reads this
record. The receiver gets only `output`, their difference and the horizon. -/
structure EndpointRecord where
  first : ℝ
  last : ℝ
  horizon : ℕ

noncomputable def EndpointRecord.output (r : EndpointRecord) := (r.last - r.first, r.horizon)

private noncomputable def nextEstimate {σ} (w : Reader.Charge σ) (i : ℕ) (s : σ) (b : Bool) (q : ℝ) :=
  q + b.toNat * LastBit.spacing i + w i s b

private theorem estimate_snoc {σ} (M : SixBit.Machine σ) (w : Reader.Charge σ) (p : List Bool) (b : Bool) :
    nextEstimate w p.length (state M p) b (logEstimate M w p) = logEstimate M w (p ++ [b]) := by
  simp only [nextEstimate, logEstimate, ReadingPair.mark, LastBit.edge_snoc, Reader.run_snoc, Nat.zero_add, state]
  ring

/-- One pass with a single installed table. The offer before the input can use only the layer and
state. When the gate is armed the current estimate is retained as the first endpoint. On a zero the
pass continues with the updated estimate. No charge, transition or arming decision can read it. -/
noncomputable def endpoints {σ} (M : SixBit.Machine σ) (g : Gate σ) (w : Reader.Charge σ)
    (i : ℕ) (s : σ) (q : ℝ) : List Bool → Option EndpointRecord
  | [] => none
  | b :: bs =>
    let offer := (g i s).map fun k => (q, k)
    let q' := nextEstimate w i s b q
    match b, offer with
    | true, some (tied, k) => some ⟨tied, q', k⟩
    | _, _ => endpoints M g w (i+1) (M.step i s b) q' bs

noncomputable def run {σ} (M : SixBit.Machine σ) (g : Gate σ) (w : Reader.Charge σ) (xs : List Bool) :
    Option (ℝ × ℕ) := (endpoints M g w 0 M.start 0 xs).map EndpointRecord.output

theorem run_eq_scan {σ} (M : SixBit.Machine σ) (g : Gate σ) (w : Reader.Charge σ) (xs : List Bool) :
    run M g w xs = (scan M g 0 M.start xs).map
      fun e => (LastBit.spacing e.depth + w e.depth e.incoming true, e.horizon) := by
  have go (xs : List Bool) (i s q) : (endpoints M g w i s q xs).map EndpointRecord.output =
      (scan M g i s xs).map fun e => (LastBit.spacing e.depth + w e.depth e.incoming true, e.horizon) := by
    induction xs generalizing i s q with
    | nil => rfl
    | cons b bs ih =>
      cases b <;> cases h : g i s <;>
        simp [endpoints, scan, h, ih, EndpointRecord.output, nextEstimate, add_assoc]
  exact go xs 0 M.start 0

theorem scan_append {σ} (M : SixBit.Machine σ) (g : Gate σ) (i s) (p tail : List Bool) :
    scan M g i s (p ++ tail) =
      match scan M g i s p with
      | some e => some e
      | none => scan M g (i+p.length) (Reader.stateAfter M.step i s p) tail := by
  induction p generalizing i s with
  | nil => simp [scan, Reader.stateAfter]
  | cons b bs ih =>
    simp only [List.cons_append, scan, List.length_cons, Reader.stateAfter]
    cases (if b then g i s else none) <;> simp [ih, Nat.add_assoc, Nat.add_comm 1]

private theorem event_depth {σ} {M : SixBit.Machine σ} {g : Gate σ} {i s xs} {e : Event σ}
    (h : scan M g i s xs = some e) : e.depth < i + xs.length := by
  induction xs generalizing i s with
  | nil => simp [scan] at h
  | cons b bs ih =>
    simp only [scan] at h
    split at h
    · cases h; simp
    · have := ih h; simp; omega

theorem armed_release {σ} {M : SixBit.Machine σ} {g : Gate σ} (w : Reader.Charge σ) {p k}
    (live : Live M g p) (arm : g p.length (Pulse.state M p) = some k) :
    run M g w (p ++ [true]) = some (Pulse.segment M w p, k) ∧ Live M g (p ++ [false]) := by
  simp only [run_eq_scan, Live, scan_append, live, Nat.zero_add, Pulse.state] at *
  simp [scan, arm, Pulse.segment_charge, Pulse.state]

private theorem state_snoc {σ} (M : SixBit.Machine σ) (i s) (p : List Bool) (b : Bool) :
    Reader.stateAfter M.step i s (p ++ [b]) = M.step (i+p.length) (Reader.stateAfter M.step i s p) b := by
  induction p generalizing i s with
  | nil => simp [Reader.stateAfter]
  | cons a p ih => simp [Reader.stateAfter, ih, Nat.add_assoc, Nat.add_comm 1]

private theorem endpoints_after_live {σ} {M : SixBit.Machine σ} {g : Gate σ} (w : Reader.Charge σ)
    {p : List Bool} (live : Live M g p) (tail : List Bool) :
    endpoints M g w 0 M.start 0 (p ++ tail) = endpoints M g w p.length (state M p) (logEstimate M w p) tail := by
  induction p using List.reverseRecOn generalizing tail with
  | nil => simp [state, Reader.stateAfter, logEstimate, ReadingPair.mark, SquareCarry.edge, Reader.address, Reader.run]
  | append_singleton p b ih =>
    unfold Live at live
    rw [scan_append] at live
    cases first : scan M g 0 M.start p with
    | some e => simp [first] at live
    | none =>
      rw [List.append_assoc, List.singleton_append, ih first]
      have st : state M (p ++ [b]) = M.step p.length (state M p) b := by
        simp [state, state_snoc]
      simp only [first, Nat.zero_add] at live
      change scan M g p.length (state M p) [b] = none at live
      cases b <;> cases arm : g p.length (state M p) <;>
        simp [scan, endpoints, arm, st, estimate_snoc] at live ⊢

theorem armed_endpoints {σ} {M : SixBit.Machine σ} {g : Gate σ} (w : Reader.Charge σ) {p k}
    (live : Live M g p) (arm : g p.length (state M p) = some k) :
    endpoints M g w 0 M.start 0 (p ++ [true]) = some ⟨logEstimate M w p, logEstimate M w (p ++ [true]), k⟩ := by
  rw [endpoints_after_live w live]
  simp [endpoints, arm, estimate_snoc]

/-- The final tick of this word is its first release. Extensions can observe an earlier event. -/
def Ends {σ} (M : SixBit.Machine σ) (g : Gate σ) (x : List Bool) : Prop :=
  ∃ e, scan M g 0 M.start x = some e ∧ e.depth + 1 = x.length

theorem ends_snoc {σ} {M : SixBit.Machine σ} {g : Gate σ} (p : List Bool) (b : Bool) :
    Ends M g (p ++ [b]) ↔ Live M g p ∧ b = true ∧ ∃ k, g p.length (Pulse.state M p) = some k := by
  unfold Ends Live
  rw [scan_append]
  cases h : scan M g 0 M.start p with
  | some e =>
    have lt := event_depth h
    simp at lt
    simp [show e.depth ≠ p.length by omega]
  | none =>
    cases b <;> simp [scan, Pulse.state]
    cases g p.length (Reader.stateAfter M.step 0 M.start p) <;> simp

theorem first_release_prefix_free {σ} {M : SixBit.Machine σ} {g : Gate σ} {x y : List Bool}
    (hx : Ends M g x) (hy : Ends M g y) (pre : x.IsPrefix y) : x = y := by
  obtain ⟨tail, rfl⟩ := pre
  obtain ⟨e, he, hx⟩ := hx
  obtain ⟨f, hf, hy⟩ := hy
  rw [scan_append, he] at hf
  cases hf
  have empty : tail = [] := List.length_eq_zero_iff.mp (by simp at hy; omega)
  simp [empty]

/-- The source allows the actual continuation p1. Earlier releases remove a prefix from the fiber. -/
def Eligible {σ} (M : SixBit.Machine σ) (g : Gate σ) (source : List Bool → Prop)
    (m : ℕ) (s : σ) (p : List Bool) : Prop :=
  p.length = m ∧ Pulse.state M p = s ∧ Live M g p ∧ source p

def SoundAt {σ} (M : SixBit.Machine σ) (g : Gate σ) (source : List Bool → Prop)
    (w : Reader.Charge σ) (m : ℕ) (s : σ) (k : ℕ) : Prop :=
  ∀ p, Eligible M g source m s p → Pulse.Agrees M w p k

def Sound {σ} (M : SixBit.Machine σ) (g : Gate σ) (source : List Bool → Prop) (w : Reader.Charge σ) : Prop :=
  ∀ m s k, g m s = some k → SoundAt M g source w m s k

theorem installed_sound_iff {σ} (M : SixBit.Machine σ) (g : Gate σ) (source : List Bool → Prop)
    (w : Reader.Charge σ) (m : ℕ) (s : σ) (k : ℕ) :
    SoundAt M g source w m s k ↔ ∀ p, Eligible M g source m s p →
      Pulse.phaseWord k (LastBit.spacing m + w m s true) = Pulse.reference k p := by
  unfold SoundAt Pulse.Agrees
  constructor <;> intro h p hp <;> simpa only [Pulse.segment_charge, hp.1, hp.2.1] using h p hp

/-- On a permitted input an armed, sound reader releases one length with its horizon.
Soundness compares every live history compatible with this state and source. -/
theorem sound_release {σ} {M : SixBit.Machine σ} {g : Gate σ} {source} {w : Reader.Charge σ}
    (sound : Sound M g source w) {p k} (live : Live M g p) (permitted : source p)
    (arm : g p.length (state M p) = some k) :
    ∃ length, run M g w (p ++ [true]) = some (length, k) ∧ phaseWord k length = reference k p :=
  ⟨segment M w p, (armed_release w live arm).1, sound _ _ k arm p ⟨rfl, rfl, live, permitted⟩⟩

def Common {σ} (M : SixBit.Machine σ) (g : Gate σ) (source : List Bool → Prop) (m : ℕ) (s : σ) (k : ℕ) :=
  ∀ p q, Eligible M g source m s p → Eligible M g source m s q → Pulse.reference k p = Pulse.reference k q

theorem design_iff_common {σ} (M : SixBit.Machine σ) (g : Gate σ) (source : List Bool → Prop) (m s k) :
    (∃ w, SoundAt M g source w m s k) ↔ Common M g source m s k := by
  constructor
  · rintro ⟨w, fit⟩ p q hp hq
    have h := (installed_sound_iff ..).mp fit
    exact (h p hp).symm.trans (h q hq)
  · intro common
    by_cases hit : ∃ p, Eligible M g source m s p
    · obtain ⟨p, hp⟩ := hit
      let z := Real.logb 2 (ReadingPair.mark (p ++ [true]) / ReadingPair.mark p)
      refine ⟨fun i _ _ => z - LastBit.spacing i, (installed_sound_iff ..).mpr ?_⟩
      intro q hq
      rw [add_sub_cancel]
      exact (Pulse.reference_log k p).symm.trans (common p q hp hq)
    · exact ⟨fun _ _ _ => 0, fun p hp => (hit ⟨p, hp⟩).elim⟩

/-- Install one table simultaneously across all reachable release layers and states. -/
theorem one_weighting_iff {σ} (M : SixBit.Machine σ) (g : Gate σ) (source : List Bool → Prop) :
    (∃ w, Sound M g source w) ↔ ∀ m s k, g m s = some k → Common M g source m s k := by
  constructor
  · rintro ⟨w, sound⟩ m s k arm
    exact (design_iff_common ..).mp ⟨w, sound m s k arm⟩
  · intro common
    classical
    let phase (m : ℕ) (s : σ) := if h : ∃ p, Eligible M g source m s p then
      Real.logb 2 (ReadingPair.mark (h.choose ++ [true]) / ReadingPair.mark h.choose) else 0
    refine ⟨fun m s _ => phase m s - LastBit.spacing m, fun m s k arm => (installed_sound_iff ..).mpr ?_⟩
    intro p hp
    have hit : ∃ p, Eligible M g source m s p := ⟨p, hp⟩
    simp only [phase, dif_pos hit, add_sub_cancel]
    exact (Pulse.reference_log _ _).symm.trans (common m s k arm _ _ hit.choose_spec hp)

noncomputable def commonLength {σ} (M : SixBit.Machine σ) (g : Gate σ) (source : List Bool → Prop)
    (m : ℕ) (s : σ) (cap : ℕ) : ℕ := open Classical in Nat.findGreatest (Common M g source m s) cap

/-- Longest common prefix length of the capped native traces. An empty live fiber admits the cap. -/
theorem commonLength_greatest {σ} (M : SixBit.Machine σ) (g : Gate σ) (source : List Bool → Prop)
    (m s cap) :
    IsGreatest {k | k ≤ cap ∧ ∃ w, SoundAt M g source w m s k} (commonLength M g source m s cap) ∧
    ∀ k ≤ cap, (∃ w, SoundAt M g source w m s k) ↔ ∀ p q, Eligible M g source m s p →
      Eligible M g source m s q → (Pulse.reference cap p).take k = (Pulse.reference cap q).take k := by
  classical
  have zero : Common M g source m s 0 := fun _ _ _ _ => rfl
  refine ⟨⟨⟨Nat.findGreatest_le _, (design_iff_common ..).mpr (Nat.findGreatest_spec (Nat.zero_le cap) zero)⟩,
    fun k hk => Nat.le_findGreatest hk.1 ((design_iff_common ..).mp hk.2)⟩, ?_⟩
  intro k le
  simpa only [Common, Pulse.reference, Pulse.take_word _ le] using design_iff_common M g source m s k

/-- A preinstalled finite gate reads only the current layer and state. -/
def atLayer {σ} (depth : ℕ) (horizon : σ → ℕ) : Gate σ := fun i s => if i = depth then some (horizon s) else none

theorem live_at_layer {σ} (M : SixBit.Machine σ) (horizon : σ → ℕ) (p : List Bool) (m : ℕ) (h : p.length ≤ m) :
    Live M (atLayer m horizon) p := by
  have go (xs : List Bool) (i s) (hi : i + xs.length ≤ m) : scan M (atLayer m horizon) i s xs = none := by
    induction xs generalizing i s with
    | nil => rfl
    | cons b xs ih =>
      have lt : i < m := by simp at hi; omega
      cases b <;> simp [scan, atLayer, lt.ne, ih _ _ (by simp at hi; omega : i+1+xs.length ≤ m)]
  exact go p 0 M.start (by simpa using h)

end Landfall.Release
