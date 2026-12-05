import Arithmetic.ConsecutiveCopies

/-! A contact with the armed peg is a payload-free strike. A move closure latches
the result before the peg is rearmed from the held marker. The numerical sweep
below specifies what can strike a peg during forward motion on the unit circle. -/
namespace Landfall.MovePassage

open CarryClock ConsecutiveCopies Finset

/-- Integer copies of the peg at phase `p` traversed in the half-open lifted arc `(a,b]`. -/
noncomputable def copies (a b p : ℝ) : Finset ℤ := Ioc ⌊a - p⌋ ⌊b - p⌋

theorem mem_copies {a b p : ℝ} {k : ℤ} :
    k ∈ copies a b p ↔ p + k ∈ Set.Ioc a b := by
  rw [copies, mem_Ioc, Int.floor_lt, Int.le_floor, Set.mem_Ioc]
  constructor <;> rintro ⟨lo, hi⟩ <;> constructor <;> linarith

/-- Reference trace at the sensor. A strike carries neither its lift nor a timestamp. -/
noncomputable def strikes (a b p : ℝ) : List Unit := List.replicate (copies a b p).card ()

/-- The move closes after all its strikes, including contact exactly at arrival. -/
def reached (contacts : List Unit) : Bool := !contacts.isEmpty

private theorem reached_copies {a b p : ℝ} :
    reached (strikes a b p) = true ↔ (copies a b p).Nonempty := by
  simp [reached, strikes, ← Finset.card_pos, Nat.pos_iff_ne_zero]

private theorem lower_of_strike {a b ρ : ℝ} (le_one : ρ ≤ 1)
    (hit : reached (strikes a b (a + ρ)) = true) : ρ ≤ b - a := by
  obtain ⟨k, hk⟩ := reached_copies.mp hit
  obtain ⟨lo, hi⟩ := mem_copies.mp hk
  have above : (-1 : ℝ) < k := by linarith
  have aboveInt : (-1 : ℤ) < k := by exact_mod_cast above
  have nonneg : 0 ≤ k := by omega
  have : (0 : ℝ) ≤ k := by exact_mod_cast nonneg
  linarith

/-- For a positive subturn piece the first accessible copy is the one placed
from departure. The peg may fire again on a longer forward sweep. -/
theorem reached_iff {a b ρ : ℝ} (piece : ρ ∈ Set.Ioo 0 1) :
    reached (strikes a b (a + ρ)) = true ↔ ρ ≤ b - a := by
  refine ⟨lower_of_strike piece.2.le, fun h => reached_copies.mpr ?_⟩
  exact ⟨0, mem_copies.mpr ⟨by push_cast; linarith [piece.1], by push_cast; linarith⟩⟩

/-- One accumulation bit. Each entry groups the strikes received before that local close. -/
def allReached {d : ℕ} (contacts : Fin d → List Unit) : Bool :=
  (List.ofFn contacts).foldl (fun all hits => all && reached hits) true

theorem allReached_iff {d : ℕ} (contacts : Fin d → List Unit) :
    allReached contacts = true ↔ ∀ j, reached (contacts j) = true := by
  have fold (slots : List (List Unit)) (acc : Bool) :
      slots.foldl (fun all hits => all && reached hits) acc = (acc && slots.all reached) := by
    induction slots generalizing acc with
    | nil => simp
    | cons h t ih => simp [ih, Bool.and_assoc]
  simp only [allReached, fold, Bool.true_and, List.all_eq_true, List.forall_mem_ofFn_iff]

/-- An exact total and a lower bound on every summand leave no room for an overshoot. -/
theorem exact_span_iff {d : ℕ} (s : Fin d → ℝ) (ρ : ℝ) :
    ((∑ j, s j) = d * ρ ∧ ∀ j, ρ ≤ s j) ↔ ∀ j, s j = ρ := by
  constructor
  · rintro ⟨total, lower⟩ j
    have eq : (∑ _j : Fin d, ρ) = ∑ j, s j := by simpa using total.symm
    exact ((sum_eq_sum_iff_of_le (fun j _ => lower j)).mp eq j (mem_univ j)).symm
  · intro exactMoves
    simp [exactMoves]

local notation "m" => (3 / 2 : ℝ)
local notation "X" => orbit m

/-- Monotonicity on an unhalved move and one turn of credit on a halved move
allow every pair of consecutive marks to be traversed forward. -/
theorem forward_lift {f : ℝ → ℝ} (rooted : Rooted f) (mono : MonotoneOn f (Set.Ico 1 2))
    (n : ℕ) : lifted f n ≤ lifted f (n + 1) := by
  have hm : m ∈ Set.Ico 1 2 := by constructor <;> norm_num
  have hx := orbit_mem hm n
  have hy := step_mem hm hx
  rw [lifted_succ]
  apply le_add_of_nonneg_right
  by_cases stays : m * X n < 2
  · have forward : X n ≤ step m (X n) := by rw [step, if_pos stays]; linarith [hx.1]
    simpa [stride, carry, stays] using sub_nonneg.mpr (mono hx hy forward)
  · simp only [stride, carry, if_neg stays, Nat.cast_one]
    linarith [(rooted.2 _ hx).2, (rooted.2 _ hy).1]

noncomputable def oneCopyPeg (f : ℝ → ℝ) (n : ℕ) : ℝ := lifted f n + firstPiece f

/-- The model of a locally armed move, for deriving and auditing its event stream. -/
noncomputable def moveStrikes (f : ℝ → ℝ) (n : ℕ) : List Unit :=
  strikes (lifted f n) (lifted f (n + 1)) (oneCopyPeg f n)

theorem move_reached_iff {f : ℝ → ℝ} (piece : firstPiece f ∈ Set.Ioo 0 1) (n : ℕ) :
    reached (moveStrikes f n) = true ↔ firstPiece f ≤ stride f m (X n) := by
  rw [moveStrikes, oneCopyPeg, reached_iff piece, lifted_succ, add_sub_cancel_left]

/-- This is the physical premise. Each actual move sweeps forward and sends the
strikes of a peg copied from *that* departure, delimited by the move's closure. -/
def ArmedFromEachMark (f : ℝ → ℝ) (i : ℕ) {d : ℕ} (contacts : Fin d → List Unit) : Prop :=
  ∀ j : Fin d, lifted f (i + j) ≤ lifted f (i + j + 1) ∧ contacts j = moveStrikes f (i + j)

private theorem strides_sum (f : ℝ → ℝ) (i d : ℕ) :
    (∑ j : Fin d, stride f m (X (i + j))) = lifted f (i + d) - lifted f i := by
  have stepDiff (n : ℕ) :
      lifted f (n + 1) - lifted f n = stride f m (X n) := by rw [lifted_succ]; ring
  rw [Fin.sum_univ_eq_sum_range (fun j => stride f m (X (i + j)))]
  simp_rw [← stepDiff]
  simpa only [Nat.add_assoc, Nat.add_zero] using sum_range_sub (fun j => lifted f (i + j)) d

/-- The receiver combines the endpoint comparison with the single accumulated bit. -/
theorem span_settled_iff {f : ℝ → ℝ} {i d : ℕ} {contacts : Fin d → List Unit}
    (piece : firstPiece f ∈ Set.Ioo 0 1) (armed : ArmedFromEachMark f i contacts) :
    (lifted f (i + d) - lifted f i = d * firstPiece f ∧ allReached contacts = true) ↔
      ∀ j : Fin d, stride f m (X (i + j)) = firstPiece f := by
  have bits : allReached contacts = true ↔ ∀ j : Fin d, firstPiece f ≤ stride f m (X (i + j)) := by
    rw [allReached_iff]
    apply forall_congr'
    intro j
    rw [(armed j).2, move_reached_iff piece]
  rw [← strides_sum f i d, bits]
  exact exact_span_iff _ _

inductive Tag | G | H deriving DecidableEq, Repr

def Tag.moves : Tag → ℕ | .G => 1 | .H => 2

/-- Move `n` halves and opens the interval at arrival `n+1`. The tag describes
all subsequent moves through the next halving. These indices belong to the proof. -/
def HalvingGap (n : ℕ) (tag : Tag) : Prop :=
  carry m (X n) = 1 ∧ match tag with
    | .G => carry m (X (n + 1)) = 1
    | .H => carry m (X (n + 1)) = 0 ∧ carry m (X (n + 2)) = 1

/-- Everything the endpoint receiver holds for one return interval. -/
structure ReturnRecord where
  piece : ℝ
  opening : ℝ
  closing : ℝ
  tag : Tag

def ReturnRecord.SpanExact (r : ReturnRecord) : Prop :=
  r.closing - r.opening + 1 = r.tag.moves * r.piece

/-- The enriched receiver gets exactly one additional bit at this return. -/
def ReturnRecord.Settles (r : ReturnRecord) (all : Bool) : Prop := r.SpanExact ∧ all = true

noncomputable def returnRecord (f : ℝ → ℝ) (n : ℕ) (tag : Tag) : ReturnRecord :=
  ⟨firstPiece f, f (X (n + 1)), f (X (n + 1 + tag.moves)), tag⟩

/-- Both kinds of actual return credit one whole turn. Only the local tag,
two ordinary halving marks and the original piece enter the endpoint test. -/
theorem return_span_iff (f : ℝ → ℝ) {n : ℕ} {tag : Tag} (gap : HalvingGap n tag) :
    (returnRecord f n tag).SpanExact ↔
      lifted f (n + 1 + tag.moves) - lifted f (n + 1) = tag.moves * firstPiece f := by
  have one : turns m (n + 1 + tag.moves) = turns m (n + 1) + 1 := by
    cases tag with
    | G => exact (turns_succ m (n + 1)).trans (by rw [gap.2])
    | H =>
      obtain ⟨_, silent, half⟩ := gap
      change turns m ((n + 1 + 1) + 1) = _
      rw [turns_succ, half, turns_succ m (n + 1), silent, Nat.add_zero]
  simp only [ReturnRecord.SpanExact, returnRecord, lifted, one, Nat.cast_add, Nat.cast_one]
  constructor <;> intro h <;> linarith

theorem return_settled_iff {f : ℝ → ℝ} {n : ℕ} {tag : Tag} (gap : HalvingGap n tag)
    {contacts : Fin tag.moves → List Unit} (piece : firstPiece f ∈ Set.Ioo 0 1)
    (armed : ArmedFromEachMark f (n + 1) contacts) :
    (returnRecord f n tag).Settles (allReached contacts) ↔
      ∀ j : Fin tag.moves, stride f m (X (n + 1 + j)) = firstPiece f := by
  rw [ReturnRecord.Settles, return_span_iff f gap]
  exact span_settled_iff piece armed

/-- With the two-copy total already exact, the two individual equalities have
the same truth value. The one bit decides either of them, even when it is false. -/
theorem each_move_of_exact_H {f : ℝ → ℝ} {n : ℕ} (gap : HalvingGap n .H)
    (paid : (returnRecord f n .H).SpanExact) {contacts : Fin Tag.H.moves → List Unit}
    (piece : firstPiece f ∈ Set.Ioo 0 1) (armed : ArmedFromEachMark f (n + 1) contacts)
    (j : Fin 2) : allReached contacts = true ↔ stride f m (X (n + 1 + j)) = firstPiece f := by
  have total := (return_span_iff f gap).mp paid
  change lifted f (n + 3) - lifted f (n + 1) = (2 : ℕ) * firstPiece f at total
  push_cast at total
  have together : stride f m (X (n + 1)) = firstPiece f ↔ stride f m (X (n + 2)) = firstPiece f := by
    constructor <;> intro h <;> linarith only [total, lifted_succ f (n + 1), lifted_succ f (n + 2), h]
  have both := return_settled_iff gap piece armed
  constructor
  · intro bit
    exact both.mp ⟨paid, bit⟩ j
  · intro h
    apply (both.mpr _).2
    intro k
    change Fin 2 at k
    fin_cases j <;> fin_cases k
    · exact h
    · exact together.mp h
    · exact together.mpr h
    · exact h

def SettledReturn (f : ℝ → ℝ) (n : ℕ) (tag : Tag) : Prop :=
  HalvingGap n tag ∧ ∃ contacts : Fin tag.moves → List Unit,
    ArmedFromEachMark f (n + 1) contacts ∧ (returnRecord f n tag).Settles (allReached contacts)

/-- Soundness alone also holds for boundary pieces. Even there, a strike
strictly after departure implies the lower bound. -/
theorem exact_of_settled_return {f : ℝ → ℝ} (rooted : Rooted f) {n : ℕ} {tag : Tag}
    (settled : SettledReturn f n tag) :
    ∀ j : Fin tag.moves, stride f m (X (n + 1 + j)) = firstPiece f := by
  obtain ⟨gap, contacts, armed, paid, hits⟩ := settled
  have upper : firstPiece f ≤ 1 := by
    simpa [firstPiece, rooted.1] using (rooted.2 m (by constructor <;> norm_num)).2
  apply (exact_span_iff _ _).mp
  refine ⟨(strides_sum f (n + 1) tag.moves).trans ((return_span_iff f gap).mp paid), ?_⟩
  intro j
  have hit := (allReached_iff contacts).mp hits j
  rw [(armed j).2] at hit
  have lower := lower_of_strike upper hit
  rwa [lifted_succ, add_sub_cancel_left] at lower

/-- Every move of the same block must be covered by a settled return.
Witness indices need not be known to either receiver. -/
theorem settled_blocks_force_reading {f : ℝ → ℝ} (rooted : Rooted f)
    (mono : MonotoneOn f (Set.Ico 1 2))
    (blocks : ∀ L : ℕ, 1 ≤ L → ∃ i : ℕ, ∀ j < L, ∃ n tag,
      SettledReturn f n tag ∧ n + 1 ≤ i + j ∧ i + j < n + 1 + tag.moves) :
    firstPiece f = Real.logb 2 m ∧ Set.EqOn f (Real.logb 2) (Set.Ico 1 2) := by
  apply long_runs_force_reading rooted mono
  intro L hL
  obtain ⟨i, covers⟩ := blocks L hL
  refine ⟨i, fun j hj => ?_⟩
  obtain ⟨n, tag, settled, lo, hi⟩ := covers j hj
  let k : Fin tag.moves := ⟨i + j - (n + 1), by omega⟩
  have h := exact_of_settled_return rooted settled k
  have index : n + 1 + (k : ℕ) = i + j := by dsimp [k]; omega
  rwa [index] at h

end Landfall.MovePassage
