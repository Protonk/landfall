import Arithmetic.ReleaseMass
import Arithmetic.FreshDraw
import Arithmetic.Splice

/-! One logarithmic weight rule at the two departures sharing J = [1/2,1). -/
namespace Landfall.DepartureMass

open Departure (offset translatedMark departureBit departureMark)
open TurnedMarks (turn)
open Pulse (reference phaseWord)

/-- The one-bit prefix entering J from the indicated departure. -/
def entryWord (shifted : Bool) : List Bool := [!shifted]

noncomputable def mass (shifted : Bool) (u v : ℝ) : ℝ :=
  Real.logb 2 ((1 + v - offset shifted) / (1 + u - offset shifted))

theorem departure_total (s : Bool) : mass s (offset s) (offset s + 1) = 1 := by
  cases s <;> norm_num [mass, offset, Real.logb_self_eq_one]

theorem rooted_intervals (s : Bool) :
    ReleaseMass.rooted (entryWord s) = mass s (1/2) 1 ∧
    ReleaseMass.rooted (entryWord s ++ [false]) = mass s (1/2) (3/4) := by
  cases s <;> norm_num [ReleaseMass.rooted, ReadingPair.mark, SquareCarry.edge, Reader.address,
    entryWord, mass, offset]

theorem interval_masses (s : Bool) :
    mass s (1/2) 1 = Real.logb 2 (if s then 3/2 else 4/3) ∧
    mass s (1/2) (3/4) = Real.logb 2 (if s then 5/4 else 7/6) := by
  cases s <;> norm_num [mass, offset]

theorem ordinary_share (s : Bool) :
    ReleaseMass.fair (entryWord s ++ [false]) / ReleaseMass.fair (entryWord s) = 1/2 := by
  norm_num [ReleaseMass.fair, entryWord]

noncomputable def share (s : Bool) : ℝ := mass s (1/2) (3/4) / mass s (1/2) 1

theorem share_logs (s : Bool) :
    share s = Real.log (if s then 5/4 else 7/6) / Real.log (if s then 3/2 else 4/3) := by
  rw [share, (interval_masses s).1, (interval_masses s).2, Real.logb, Real.logb]
  exact div_div_div_cancel_right₀ (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne' _ _

private theorem shared_mass_pos (s : Bool) : 0 < mass s (1/2) 1 := by
  rw [(interval_masses s).1]
  apply Real.logb_pos (by norm_num)
  cases s <;> norm_num

theorem share_separation : share false < 6/11 ∧ 6/11 < share true := by
  have low := (Real.logb_lt_logb_iff (by norm_num : (1:ℝ) < 2)
    (x := (7/6)^11) (y := (4/3)^6) (by positivity) (by positivity)).2 (by norm_num)
  have high := (Real.logb_lt_logb_iff (by norm_num : (1:ℝ) < 2)
    (x := (3/2)^6) (y := (5/4)^11) (by positivity) (by positivity)).2 (by norm_num)
  simp only [Real.logb_pow, Nat.cast_ofNat] at low high
  constructor
  · apply (div_lt_div_iff₀ (shared_mass_pos false) (by norm_num : (0:ℝ) < 11)).2
    rw [(interval_masses false).1, (interval_masses false).2]
    simp only [Bool.false_eq_true, if_false]
    linarith only [low]
  · apply (div_lt_div_iff₀ (by norm_num : (0:ℝ) < 11) (shared_mass_pos true)).2
    rw [(interval_masses true).1, (interval_masses true).2]
    simp only [if_true]
    linarith only [high]

/-- Physical horizontal coordinate of a local endpoint, before the turn. -/
noncomputable def boundary (n k : ℕ) : ℝ := 1/2 + k / (2:ℝ)^(n+1)

/-- k is local to J. The identity also holds at k+1, including the terminal endpoint. -/
theorem subtree_mark (n k : ℕ) :
    translatedMark 0 (n+1) (2^n+k) = translatedMark (1/2) (n+1) k := by
  apply Complex.ext <;> simp [translatedMark, TurnedMarks.mark, pow_succ]
  field_simp

/-- Both endpoints of the native edge at (n,k) within J. Only the chart implementation
    uses the departure-relative index. -/
noncomputable def edge (s : Bool) (n k : ℕ) : ℂ × ℂ :=
  let j := (!s).toNat * 2^n + k
  let mark := translatedMark (offset s) (n+1)
  (mark j, mark (j+1))

theorem edge_coordinates (s : Bool) (n k : ℕ) :
    edge s n k = (⟨boundary n k, 1/2^(n+1)⟩, ⟨boundary n (k+1), 1/2^(n+1)⟩) := by
  have point (j : ℕ) : translatedMark (1/2) (n+1) j = ⟨boundary n j, 1/2^(n+1)⟩ := by
    apply Complex.ext <;> simp [translatedMark, TurnedMarks.mark, boundary]
  cases s <;> simp only [edge, offset, Bool.not_false, Bool.not_true, Bool.toNat_false,
    Bool.toNat_true, one_mul, zero_mul, zero_add, Bool.false_eq_true, if_false, if_true,
    Nat.add_assoc, subtree_mark, point]

/-- A query is local to J. Its absolute depth is n+1, and its ordered children have local
    indices 2*k and 2*k+1 at the next level. Only the oriented endpoints are returned. -/
abbrev Geometry := (n : ℕ) → Fin (2^n) → ℂ × ℂ

noncomputable def geometry (s : Bool) : Geometry :=
  fun n k => Prod.map turn turn (edge s n k)

theorem same_geometry : geometry false = geometry true := by
  funext n k
  simp only [geometry, edge_coordinates]

def childIndex {n : ℕ} (k : Fin (2^n)) (b : Bool) : Fin (2^(n+1)) :=
  ⟨2*k.val + b.toNat, by
    have := k.isLt
    cases b <;> simp [pow_succ] <;> omega⟩

theorem geometry_child (s : Bool) (n : ℕ) (k : Fin (2^n)) (b : Bool) :
    FreshDraw.child (n+1) (geometry s n k).1 b =
      (geometry s (n+1) (childIndex k b)).1 := by
  simp only [geometry, edge, Prod.map_apply, FreshDraw.child_image, childIndex, pow_succ]
  congr 2
  ring

/-- Following the ordered local choices from the shared turned edge reads the corresponding
    entry in either chart. The other endpoint is supplied by the same geometry table. -/
theorem descend_geometry (s : Bool) (path : List Bool) :
    FreshDraw.descend 1 FreshDraw.sharedEdge.1 path =
      (geometry s path.length ⟨Reader.address path, SquareCarry.address_lt path⟩).1 := by
  have root : FreshDraw.sharedEdge.1 =
      turn (translatedMark (offset s) 1 (Reader.address (entryWord s))) := by
    cases s
    · exact congrArg Prod.fst FreshDraw.shared_edge_charts
    · rfl
  rw [root]
  simpa [entryWord, geometry, edge, Pulse.address_cons] using
    FreshDraw.descend_image (offset s) (entryWord s) path

/-- A sufficient additional record, from any source, has to separate these two cases. -/
theorem record_distinguishes {σ : Type*} (keep : Bool → σ)
    (read : σ → Geometry → ℝ)
    (correct : ∀ s, read (keep s) (geometry s) = share s) : keep false ≠ keep true := by
  intro same
  have eq := correct false
  rw [same, same_geometry, correct] at eq
  exact (share_separation.1.trans share_separation.2).ne eq.symm

theorem no_geometry_decoder : ¬ ∃ read : Geometry → ℝ,
    ∀ s, read (geometry s) = share s := by
  rintro ⟨read, correct⟩
  exact record_distinguishes (fun _ => ()) (fun _ => read) correct rfl

theorem parent_marks : departureMark false = Complex.I ∧
    departureMark true = ⟨-(2/5), 4/5⟩ := by
  constructor <;> apply Complex.ext <;>
    norm_num [departureMark, turn, translatedMark, offset, TurnedMarks.mark, Complex.inv_re,
      Complex.inv_im, Complex.normSq_apply]

/-- Mathematical selection given the two exact values and the bit from the parent. -/
theorem parent_bit_share (s : Bool) : share (departureBit (departureMark s)) = share s := by
  rw [Departure.departureBit_eq]

/-- The native mass of I itself carries information about which departure produced it. -/
theorem native_mass_lt : mass false (1/2) (3/4) < mass true (1/2) (3/4) := by
  rw [(interval_masses false).2, (interval_masses true).2]
  exact Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)

noncomputable def weight (s : Bool) (n k : ℕ) : ℝ :=
  mass s (boundary n k) (boundary n (k+1)) / mass s (1/2) 1

private theorem endpoint_pos (s : Bool) (n k : ℕ) : 0 < 1 + boundary n k - offset s := by
  have h : 0 ≤ (k:ℝ) / 2^(n+1) := by positivity
  cases s <;> simp [boundary, offset] <;> linarith

theorem weight_pos (s : Bool) (n : ℕ) (k : Fin (2^n)) : 0 < weight s n k := by
  apply div_pos _ (shared_mass_pos s)
  apply Real.logb_pos (by norm_num)
  apply (one_lt_div (endpoint_pos s n k)).2
  simp [boundary, div_lt_div_iff_of_pos_right (by positivity : (0:ℝ) < 2^(n+1))]

private theorem increment (s : Bool) (n k j : ℕ) :
    mass s (boundary n k) (boundary n j) =
      Real.logb 2 (1 + boundary n j - offset s) - Real.logb 2 (1 + boundary n k - offset s) :=
  Real.logb_div (endpoint_pos s n j).ne' (endpoint_pos s n k).ne'

theorem weights_sum (s : Bool) (n : ℕ) :
    (∑ k ∈ Finset.range (2^n), weight s n k) = 1 := by
  have first : boundary n 0 = 1/2 := by simp [boundary]
  have last : boundary n (2^n) = 1 := by
    simp [boundary, pow_succ]
    field_simp
    norm_num
  unfold weight
  rw [← Finset.sum_div]
  simp_rw [increment]
  rw [Finset.sum_range_sub (fun k => Real.logb 2 (1 + boundary n k - offset s)),
    ← increment, first, last, div_self (shared_mass_pos s).ne']

theorem weight_refinement (s : Bool) (n k : ℕ) :
    weight s (n+1) (2*k) + weight s (n+1) (2*k+1) = weight s n k := by
  have even (j : ℕ) : boundary (n+1) (2*j) = boundary n j := by
    simp [boundary, pow_succ]
    ring
  simp only [weight, increment]
  simp only [show 2*k+1+1 = 2*(k+1) by omega, even]
  ring

theorem split_weights (s : Bool) : weight s 1 0 = share s ∧ weight s 1 1 = 1 - share s := by
  have left : weight s 1 0 = share s := by norm_num [weight, boundary, share]
  have both := weights_sum s 1
  norm_num [Finset.sum_range_succ, left] at both
  exact ⟨left, by linarith⟩

/-- For a fixed departure, test any event on native edges and its image under the turn.
    The receiver is supplied the matching weight of each cell. The turn is its own inverse. -/
theorem turned_event_mass (s : Bool) (n : ℕ) (later : Fin (2^n) → ℝ)
    (matched : ∀ k, later k = weight s n k) (hit : ℂ × ℂ → Bool) :
    WindowLaw.eventMass later (fun k => hit (Prod.map turn turn (geometry s n k))) =
      WindowLaw.eventMass (fun k : Fin (2^n) => weight s n k) (fun k => hit (edge s n k)) := by
  have undo (e : ℂ × ℂ) : Prod.map turn turn (Prod.map turn turn e) = e := by
    obtain ⟨u, v⟩ := e
    simp [turn]
  simp only [WindowLaw.eventMass, matched, geometry, undo]

theorem turned_left_probability (s : Bool) :
    WindowLaw.eventMass (fun k : Fin (2^1) => weight s 1 k)
      (fun k => decide (geometry s 1 k = geometry false 1 0)) = share s := by
  have common : geometry false = geometry s := by cases s <;> simp [same_geometry]
  have index (k : Fin (2^1)) : geometry s 1 k = geometry s 1 0 ↔ k = 0 := by
    refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
    have reading := congrArg (fun e : ℂ × ℂ => Departure.coordinate e.1) h
    simpa [geometry, edge, Departure.chart_coordinate] using reading
  simp [WindowLaw.eventMass, common, index, (split_weights s).1]

/-- The incoming true ties the new reading at the midpoint. The traversed length spans I. -/
theorem reference_mass (s : Bool) (k : ℕ) :
    reference k (entryWord s) = phaseWord k (mass s (1/2) (3/4)) := by
  rw [Pulse.reference_log]
  cases s <;> norm_num [entryWord, ReadingPair.mark, SquareCarry.edge, Reader.address, mass, offset]

theorem reference_two (b : Bool) : reference 2 [b] = [false, !b] := by
  cases b <;> norm_num [reference, Pulse.word, Pulse.squareStep, Pulse.nativeRatio, Reader.address]

def latest : SixBit.Machine Bool where
  start := false
  step _ _ b := b
  code := Bool.toNat

def gate : Release.Gate Bool := Release.atLayer 1 fun _ => 2

noncomputable def charge : Reader.Charge Bool := fun i saved incoming =>
  if i = 1 ∧ incoming then (if saved then -(1/8) else 1/8) else 0

private theorem segment_length (b : Bool) :
    Pulse.segment latest charge [b] = if b then 1/8 else 3/8 := by
  rw [Pulse.segment_charge]
  cases b <;> norm_num [LastBit.spacing, charge, Pulse.state, Reader.stateAfter, latest]

private theorem measured_word (b : Bool) :
    phaseWord 2 (if b then 1/8 else 3/8) = [false, !b] := by
  cases b <;> rw [Pulse.phaseWord_normalized (by constructor <;> norm_num)] <;>
    norm_num [Pulse.word, Pulse.doubleStep]

theorem gate_sound_of_singletons {w : Reader.Charge Bool} (fit : ∀ b, Pulse.Agrees latest w [b] 2) :
    Release.Sound latest gate (fun _ => True) w := by
  intro m s k arm p eligible
  by_cases hm : m = 1
  · subst m
    have hk : 2 = k := by simpa [gate, Release.atLayer] using arm
    subst k
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp eligible.1
    exact fit b
  · simp [gate, Release.atLayer, hm] at arm

theorem gate_sound : Release.Sound latest gate (fun _ => True) charge :=
  gate_sound_of_singletons fun b => by rw [Pulse.Agrees, segment_length, measured_word, reference_two]

theorem measured_release (b : Bool) :
    Release.run latest gate charge [b, true] = some ((if b then 1/8 else 3/8), 2) ∧
    phaseWord 2 (if b then 1/8 else 3/8) = reference 2 [b] := by
  have live : Release.Live latest gate [b] := Release.live_at_layer latest _ [b] 1 (by simp)
  have arm : gate [b].length (Pulse.state latest [b]) = some 2 := rfl
  have fit := gate_sound _ _ _ arm [b] ⟨rfl, rfl, live, trivial⟩
  simpa only [Pulse.Agrees, segment_length, List.cons_append, List.nil_append] using
    And.intro (Release.armed_release charge live arm).1 fit

theorem splice_release (b : Bool) (x : ℝ) (h : ℕ) :
    Splice.splice (Release.run latest gate charge [b, true]) (some (x, h)) =
      some ((if b then 1/8 else 3/8) + x) := by
  rw [(measured_release b).1]
  rfl

theorem merged_two {σ} {M : SixBit.Machine σ} (w : Reader.Charge σ)
    (merge : Pulse.state M [true] = Pulse.state M [false]) :
    ¬ (Pulse.Agrees M w [true] 2 ∧ Pulse.Agrees M w [false] 2) := by
  rintro ⟨left, right⟩
  have same := Pulse.merged_segment w (by rfl) merge
  have eq := left.symm.trans ((congrArg (phaseWord 2) same).trans right)
  simp [reference_two] at eq

/-- Reset the bit on every transition. The two runs now send the same release under any
    one installed table, and the layer-one gate cannot keep its two-pulse promise. -/
theorem forgotten_release (w : Reader.Charge Bool) :
    let M := { latest with step := fun _ _ _ => false }
    Release.run M gate w [true, true] = Release.run M gate w [false, true] ∧
      ¬ Release.Sound M gate (fun _ => True) w := by
  intro M
  constructor
  · rw [Release.run_eq_scan, Release.run_eq_scan]
    rfl
  · intro sound
    have fit (b : Bool) : Pulse.Agrees M w [b] 2 :=
      sound 1 false 2 rfl [b] ⟨rfl, rfl, Release.live_at_layer M _ [b] 1 (by simp), trivial⟩
    exact merged_two (M := M) w rfl ⟨fit true, fit false⟩

/-- At one pulse even a merged machine can use zero charge on both prefixes. -/
theorem zero_charge_one {σ} (M : SixBit.Machine σ) (b : Bool) :
    Pulse.Agrees M (fun _ _ _ => 0) [b] 1 := by
  rw [Pulse.Agrees, Pulse.segment_charge, add_zero]
  cases b <;> rw [Pulse.phaseWord_normalized (by constructor <;> norm_num [LastBit.spacing])] <;>
    norm_num [reference, Pulse.word, Pulse.squareStep, Pulse.doubleStep, Pulse.nativeRatio,
      Reader.address, LastBit.spacing]

end Landfall.DepartureMass
