import Arithmetic.CarryCellMidpoint
import Arithmetic.SilentPassage

namespace DidosNumber

open Landfall CarryCells CarryCellMidpoint CellMidpoint SternBrocot

/-- Score any proposed rate against the counts Dido can sum from the bits. -/
theorem estimate_rate {θ : ℝ} (unit : θ ∈ Set.Ico 0 1) {bit : ℕ → Bool}
    (bits : Produces θ bit) {n : ℕ} (hn : 0 < n) (z : ℝ) :
    MinimaxReport.Within {x | Reproduces (count bit) n x} z
        (1 / (2 * (((cell (read bit n)).b : ℝ) * (cell (read bit n)).d))) ↔
      z = (midpoint bit n : ℝ) := by
  rw [show count bit = fun i : ℕ => ⌊(i : ℝ) * θ⌋ from funext (count_eq_floor bits)]
  exact midpoint_forced unit bits hn z

/-- Reading the reduced fraction recovers four integers even on an arbitrary tape. -/
theorem recover_ends (bit : ℕ → Bool) (n : ℕ) :
    let I := cell (read bit n)
    decodeCell (midpoint bit n) = (((I.a : ℤ), I.b), ((I.c : ℤ), I.d)) :=
  decodeCell_midpoint_read bit n

/-- With the public tick and the next k bits, both receivers keep the same real rates. -/
theorem resume {θ : ℝ} (unit : θ ∈ Set.Ico 0 1) {bit : ℕ → Bool}
    (bits : Produces θ bit) {n : ℕ} (hn : 0 < n) (k : ℕ) (x : ℝ) :
    let later := (List.range' n k).map fun i => (bit i).toNat
    let held := follow (decode (midpoint bit n)) n later
    x ∈ Set.Ico (held.1 : ℝ) (held.2 : ℝ) ↔
      x ∈ Set.Ico (cell (read bit (n + k))).left (cell (read bit (n + k))).right :=
  follow_midpoint unit bits hn k x

def handoffInput (bit : ℕ → Bool) (n : ℕ) : ℚ × Bool := (midpoint bit n, bit n)

def endpoints (bit : ℕ → Bool) (n : ℕ) : ℚ × ℚ :=
  let I := cell (read bit n)
  ((I.a : ℚ) / I.b, (I.c : ℚ) / I.d)

local notation "m" => (3 / 2 : ℝ)
local notation "tape" => arrival m

private def recorded (i : ℕ) : Bool :=
  decide (([0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0] : List ℕ).getD i 0 = 1)

/-- Bit i is the carry into arrival i+1. The finite word is certified on Eve's walk. -/
private theorem actual_bit (i : ℕ) (hi : i < 17) : tape i = recorded i := by
  have h := congrArg (fun l : List ℕ => l.getD i 0) carries_three_halves
  simpa [arrival, recorded, hi] using congrArg (fun v : ℕ => decide (v = 1)) h

private theorem actual_read (n : ℕ) (hn : n ≤ 17) : read tape n = read recorded n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change update (read tape n) (n + 1) (tape n) = update (read recorded n) (n + 1) (recorded n)
    rw [ih (by omega), actual_bit n (by omega)]

/-- Two genuine handoffs, including the next bit and the required half-open cell. -/
theorem clockless_collision :
    handoffInput tape 12 = (71/120, false) ∧ handoffInput tape 16 = (71/120, false) ∧
    endpoints tape 13 = (7/12, 3/5) ∧ endpoints tape 17 = (7/12, 10/17) := by
  simp only [handoffInput, midpoint, endpoints, actual_read 12 (by decide),
    actual_read 13 (by decide), actual_read 16 (by decide), actual_read 17 (by decide),
    actual_bit 12 (by decide), actual_bit 16 (by decide)]
  decide +kernel

/-- Even correctness at every positive tick of this single walk is impossible. -/
theorem no_clockless_decoder : ¬ ∃ nextCell : ℚ × Bool → ℚ × ℚ, ∀ n : ℕ, 0 < n →
    nextCell (handoffInput tape n) = endpoints tape (n + 1) := by
  rintro ⟨nextCell, correct⟩
  obtain ⟨at12, at16, at13, at17⟩ := clockless_collision
  have early := correct 12 (by decide)
  have late := correct 16 (by decide)
  rw [at12, at13] at early
  rw [at16, at17] at late
  have := congrArg Prod.snd (early.symm.trans late)
  norm_num at this

open CarryClock ConsecutiveCopies MovePassage SilentPassage

local notation "L" => Real.logb 2
local notation "X" => orbit m

/-- The very same record must receive one verdict on the straight and the lower-bent ruler. -/
theorem no_endpoint_judge : ¬ ∃ judge : ReturnRecord → Bool, ∀ f,
    Rooted f → StrictMonoOn f (Set.Ico 1 2) → (judge (returnRecord f 1 .H) = true ↔
      stride f m (X 2) = firstPiece f ∧ stride f m (X 3) = firstPiece f) := by
  rintro ⟨judge, correct⟩
  obtain ⟨rooted, mono, _, _, _, _, short, _⟩ := halving_endpoint_counterexample
  have logMoves := log_passes (show m ∈ Set.Ico 1 2 by norm_num)
  have logOrder : StrictMonoOn L (Set.Ico 1 2) :=
    fun _ hx _ _ lt => Real.logb_lt_logb (by norm_num) (zero_lt_one.trans_le hx.1) lt
  have yes := (correct L logMoves.1 logOrder).mpr (by
    simpa only [firstPiece, Real.logb_one, sub_zero] using And.intro (logMoves.2 2) (logMoves.2 3))
  rw [← common_return.1] at yes
  exact short.ne ((correct rival rooted mono).mp yes).1

/-- The two lists of contacts are private witnesses for the one bit Dido receives. -/
theorem check_two_moves {f : ℝ → ℝ} (bit : Bool) (piece : firstPiece f ∈ Set.Ioo 0 1)
    (controller : ∃ contacts : Fin 2 → List Unit,
      ArmedFromEachMark f 2 contacts ∧ allReached contacts = bit) :
    (returnRecord f 1 .H).Settles bit ↔ ∀ j : Fin 2, stride f m (X (2 + j)) = firstPiece f := by
  obtain ⟨contacts, armed, rfl⟩ := controller
  exact return_settled_iff actual_returns.1 piece armed

/-- At ticks 4–6 both installations issue the same H receipt, even when the
following G is known. Lowering the silent mark transfers exactly d between moves. -/
theorem later_H_receipt :
    let d := L (5184 / 4963)
    HalvingGap 3 .H ∧ HalvingGap 5 .G ∧
    returnRecord rival 3 .H = returnRecord L 3 .H ∧ 0 < d ∧
    stride L m (X 4) = firstPiece L ∧ stride L m (X 5) = firstPiece L ∧
    stride rival m (X 4) = firstPiece rival - d ∧
    stride rival m (X 5) = firstPiece rival + d := by
  dsimp only
  have ends : rival (X 4) = L (X 4) ∧ rival (X 6) = L (X 6) := by
    norm_num [rival, bend, orbit, step]
  have middle : L (X 5) - rival (X 5) = L (5184 / 4963) := by
    rw [show X 5 = 243 / 128 by norm_num [orbit, step], rival,
        show bend (243 / 128) = 14889 / 8192 by norm_num [bend],
        ← Real.logb_div (by norm_num) (by norm_num)]
    norm_num
  have piece : firstPiece rival = firstPiece L := by norm_num [firstPiece, rival, bend]
  have paid (n : ℕ) : stride L m (X n) = firstPiece L := by
    simpa [firstPiece] using (log_passes (show m ∈ Set.Ico 1 2 by norm_num)).2 n
  refine ⟨by norm_num [HalvingGap, orbit, step, carry], actual_returns.2, ?_,
    Real.logb_pos (by norm_num) (by norm_num), paid 4, paid 5, ?_, ?_⟩
  · change ReturnRecord.mk _ (rival (X 4)) (rival (X 6)) .H = _
    rw [piece, ends.1, ends.2]
    rfl
  · have straight := paid 4
    change L (X 5) - L (X 4) + carry m (X 4) = _ at straight
    change rival (X 5) - rival (X 4) + carry m (X 4) = _
    linarith only [ends.1, middle, piece, straight]
  · have straight := paid 5
    change L (X 6) - L (X 5) + carry m (X 5) = _ at straight
    change rival (X 6) - rival (X 5) + carry m (X 5) = _
    linarith only [ends.2, middle, piece, straight]

end DidosNumber
