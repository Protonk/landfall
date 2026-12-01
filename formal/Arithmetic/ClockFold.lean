import Arithmetic.WindowLaw

namespace Landfall.ClockFold

open WindowLaw
open Suffix (Tail pack)

noncomputable def address (d : ℕ) (z : ℝ) : Tail d :=
  ⟨Reader.address (Pulse.phaseWord d z), by
    simpa [Pulse.phaseWord, Pulse.word_length] using SquareCarry.address_lt (Pulse.phaseWord d z)⟩

noncomputable def advance (z : ℝ) := (Pulse.doubleStep (Int.fract z)).2
noncomputable def emitted (z : ℝ) := (Pulse.doubleStep (Int.fract z)).1

theorem clock_word (d : ℕ) (z : ℝ) :
    Pulse.phaseWord (d+1) z = emitted z :: Pulse.phaseWord d (advance z) := by
  have hz : advance z ∈ Set.Ico 0 1 := Pulse.double_normalized ⟨Int.fract_nonneg z, Int.fract_lt_one z⟩
  rw [Pulse.phaseWord_normalized hz]
  rfl

theorem clock_address (d : ℕ) (z : ℝ) :
    address (d+1) z = pack (emitted z) (address d (advance z)) := by
  apply Fin.ext
  change Reader.address (Pulse.phaseWord (d+1) z) = _
  rw [clock_word, Pulse.address_cons]
  cases h : emitted z <;> simp [pack, address, Pulse.phaseWord, Pulse.word_length]

def fold {d : ℕ} (k : Cell d) : Tail d := Fin.ofNat _ k.val

@[simp] theorem fold_pack {d : ℕ} (b : Bool) (s : Tail d) : fold (pack b s) = s := by
  apply Fin.ext
  cases b <;> simp [fold, pack, Nat.mod_eq_of_lt s.isLt]

theorem doubling_fold (d : ℕ) (z : ℝ) : address d (advance z) = fold (address (d+1) z) := by
  rw [clock_address, fold_pack]

/-- A coarse shift with numerator p can be applied before the ordinary tick by using
    the same numerator on the twice finer grid. Dropping that first pulse gives its read. -/
theorem registered_tail {d : ℕ} (p : Tail d) (z : ℝ) :
    (Registered.read (d+1) (d+1) (pack false p) z).tail = Registered.read d d p (advance z) := by
  let shifted := z + Registered.gridPhase (d+1) (pack false p)
  change (Pulse.phaseWord (d+1) shifted).tail = _
  rw [clock_word, List.tail_cons]
  apply Reader.address_injective_at_length
  · simp [Registered.read, Pulse.phaseWord, Pulse.word_length]
  · change (address d (advance shifted)).val = _
    rw [doubling_fold, Registered.read_address]
    have h := Registered.read_address (d+1) (pack false p) z
    change (address (d+1) shifted).val = ((address (d+1) z).val + (pack false p).val) % 2^(d+1) at h
    change (address (d+1) shifted).val % 2^d = ((address d (advance z)).val + p.val) % 2^d
    rw [h, Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega : d ≤ d+1)), doubling_fold]
    simp [pack, fold, Nat.mod_add_mod]

def initialShift {d : ℕ} : (r : ℕ) → Tail d → Tail (d+r)
  | 0, p => p
  | r+1, p => pack false (initialShift r p)

theorem initial_shift_index {d : ℕ} (r : ℕ) (p : Tail d) : (initialShift r p).val = p.val := by
  induction r with
  | zero => rfl
  | succ r ih => simpa [initialShift, pack] using ih

/-- After registration at the start, the remaining word is exactly the coarse registered
    word after r ordinary advances. Its first bit is the designated pulse r+1. -/
theorem registered_drop {d : ℕ} (r : ℕ) (p : Tail d) (z : ℝ) :
    (Registered.read (d+r) (d+r) (initialShift r p) z).drop r =
      Registered.read d d p (advance^[r] z) := by
  induction r generalizing z with
  | zero => rfl
  | succ r ih =>
    rw [← List.drop_tail, Function.iterate_succ_apply]
    exact (congrArg (List.drop r) (registered_tail (initialShift r p) z)).trans (ih (advance z))

noncomputable def mass {ι : Type*} [Fintype ι] (d : ℕ) (w : ι → ℝ) (z : ι → ℝ) (k : Tail d) :=
  Suffix.finiteLaw w (fun t => address d (z t)) {k}

private theorem split_weight {d : ℕ} (k : Cell d) (s : Tail d) (v : ℝ) :
    (if fold k = s then v else 0) =
      (if k = pack false s then v else 0) + (if k = pack true s then v else 0) := by
  obtain ⟨b, t, rfl⟩ := Suffix.address_cases k
  have eq (a c : Bool) : pack a t = pack c s ↔ a = c ∧ t = s := by
    constructor
    · intro h
      exact ⟨by simpa using congrArg Suffix.leadingBit h, by simpa using congrArg fold h⟩
    · rintro ⟨rfl, rfl⟩; rfl
  cases b <;> simp [eq]

theorem doubled_mass {ι : Type*} [Fintype ι] (d : ℕ) (w : ι → ℝ) (z : ι → ℝ) (s : Tail d) :
    mass d w (fun i => advance (z i)) s =
      mass (d+1) w z (pack false s) + mass (d+1) w z (pack true s) := by
  simp only [mass, Suffix.finiteLaw, Set.mem_singleton_iff, ← Finset.sum_add_distrib, doubling_fold]
  exact Finset.sum_congr rfl fun i _ => split_weight _ _ _

private theorem antipode {d : ℕ} (s : Tail d) : pack false s + half d = pack true s := by
  apply Fin.ext
  have bound := (pack true s).isLt
  simpa [Fin.val_add, pack, half, Nat.add_comm s.val] using Nat.mod_eq_of_lt bound

theorem reconstruct_step {ι : Type*} [Fintype ι] (d : ℕ) (w : ι → ℝ) (z : ι → ℝ) (s : Tail d) :
    let μ := mass (d+1) w z
    let sum := mass d w (fun i => advance (z i)) s
    let diff := windowMass μ (pack false s) - windowMass μ (pack false s + 1)
    μ (pack false s) = (sum + diff)/2 ∧ μ (pack true s) = (sum - diff)/2 := by
  dsimp only
  rw [doubled_mass, adjacent_windowMass, antipode]
  constructor <;> ring

/-- At each level the hypothesis supplies every shift of the remaining grid. Each mass
    uses the indicated ordinary advance of its starting law. -/
def Levels {ι κ : Type*} [Fintype ι] [Fintype κ] (w : ι → ℝ) (v : κ → ℝ) :
    (d : ℕ) → (ι → ℝ) → (κ → ℝ) → Prop
  | 0, _, _ => True
  | d+1, x, y =>
    (∀ p : Cell d, eventMass w (fun i => answer p (x i)) = eventMass v (fun i => answer p (y i))) ∧
      Levels w v d (fun i => advance (x i)) (fun i => advance (y i))

theorem levels_reconstruct {ι κ : Type*} [Fintype ι] [Fintype κ] (w : ι → ℝ) (v : κ → ℝ)
    (total : ∑ i, w i = ∑ i, v i) (d : ℕ) (x : ι → ℝ) (y : κ → ℝ) (h : Levels w v d x y) :
    mass d w x = mass d v y := by
  induction d generalizing x y with
  | zero =>
    funext k
    have unique (z : ℝ) : address 0 z = k := Subsingleton.elim (α := Fin 1) _ _
    simp [mass, Suffix.finiteLaw, unique, total]
  | succ d ih =>
    obtain ⟨shifts, later⟩ := h
    have sums := ih _ _ later
    have reports (j : Cell d) : windowMass (mass (d+1) w x) j = windowMass (mass (d+1) v y) j :=
      (registered_eventMass w x j).symm.trans ((shifts (windowShift j)).trans (registered_eventMass v y j))
    funext k
    obtain ⟨b, s, rfl⟩ := Suffix.address_cases k
    have left := reconstruct_step d w x s
    have right := reconstruct_step d v y s
    dsimp only at left right
    rw [sums, reports, reports] at left
    cases b
    · exact left.1.trans right.1.symm
    · exact left.2.trans right.2.symm

/-- Feed each ordinary pulse to the next ordered child. Mark the actual prefixes on
    this path, then turn their endpoints. -/
noncomputable def walkMarks (a : ℝ) (d : ℕ) (z : ℝ) : Suffix.Marks :=
  let w := Pulse.phaseWord (d+1) z
  (TurnedMarks.turn (Departure.translatedMark a 1 (Reader.address (w.take 1))),
   TurnedMarks.turn (Departure.translatedMark a (d+1) (Reader.address w)))

theorem walk_observation (a : ℝ) (d : ℕ) (z : ℝ) :
    walkMarks a d z = Suffix.observe a (address (d+1) z) := by
  have first : Suffix.leadingBit (address (d+1) z) = emitted z := by rw [clock_address, Suffix.leadingBit_pack]
  apply Prod.ext
  · simp [walkMarks, Suffix.observe, first, clock_word, Reader.address]
  · rfl

theorem turned_fold (a : ℝ) (d : ℕ) (z : ℝ) :
    let marks := walkMarks a d z
    Departure.coordinate marks.2 - 2^d * Departure.coordinate marks.1 =
        ((Reader.address (Pulse.phaseWord (d+1) z) % 2^d : ℕ) : ℝ) ∧
      Suffix.decodeSuffix d marks = address d (advance z) := by
  change _ = ((fold (address (d+1) z)).val : ℝ) ∧ _
  rw [walk_observation, clock_address, fold_pack, Suffix.suffix_coordinate, Suffix.reads_suffix]
  exact ⟨rfl, rfl⟩

theorem log_walk (a : ℝ) (d : ℕ) {x : ℝ} (hx : x ∈ Set.Ico 1 2) :
    let marks := walkMarks a d (Real.logb 2 x)
    (Suffix.decodeSuffix d marks).val = Reader.address (Pulse.word Pulse.squareStep (d+1) x) % 2^d := by
  dsimp only
  rw [(turned_fold ..).2, doubling_fold, Pulse.square_word_eq_double hx]
  simp [fold, address, Pulse.phaseWord_normalized (Pulse.log_normalized hx)]

end Landfall.ClockFold
