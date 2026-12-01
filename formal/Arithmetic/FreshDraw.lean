import Arithmetic.ClockFold

namespace Landfall.FreshDraw

open Departure (coordinate translatedMark children freshPair)
open FrameReceipt (turn)
open PegLaw (price)

/-- The oriented image of the edge over [1/2,1) at height 1/2, recorded by its endpoints. -/
noncomputable def sharedEdge : ℂ × ℂ :=
  (turn (translatedMark (1/2) 1 0), turn (translatedMark (1/2) 1 1))

theorem shared_edge_charts :
    sharedEdge = (turn (translatedMark 0 1 1), turn (translatedMark 0 1 2)) := by
  apply Prod.ext <;> apply congrArg turn <;> apply Complex.ext <;>
    norm_num [sharedEdge, translatedMark, FrameReceipt.mark]

/-- Construct a child from the observed turned endpoint, parent depth, and ordered choice. -/
noncomputable def child (d : ℕ) (w : ℂ) (b : Bool) : ℂ :=
  turn ⟨(2 * coordinate w + b.toNat) / 2^(d+1), 1 / 2^(d+1)⟩

theorem child_image (a : ℝ) (d k : ℕ) (b : Bool) :
    child d (turn (translatedMark a d k)) b = turn (translatedMark a (d+1) (2*k+b.toNat)) := by
  unfold child
  rw [Departure.chart_coordinate]
  apply congrArg turn
  apply Complex.ext <;> simp [translatedMark, FrameReceipt.mark, pow_succ]
  field_simp
  ring

theorem child_reading (a : ℝ) (d k : ℕ) (b : Bool) :
    let w := turn (translatedMark a d k)
    coordinate (child d w b) = 2 * coordinate w + b.toNat := by
  simp only [child_image, Departure.chart_coordinate, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, pow_succ]
  ring

noncomputable def descend (d : ℕ) (w : ℂ) : List Bool → ℂ
  | [] => w
  | b :: rest => descend (d+1) (child d w b) rest

private theorem descend_image (a : ℝ) (pre rest : List Bool) :
    descend pre.length (turn (translatedMark a pre.length (Reader.address pre))) rest =
      turn (translatedMark a (pre ++ rest).length (Reader.address (pre ++ rest))) := by
  induction rest generalizing pre with
  | nil => simp [descend]
  | cons b rest ih =>
    simpa [descend, child_image, Reader.address_snoc, List.append_assoc] using ih (pre ++ [b])

/-- A local passage starts at the supplied image edge. Only its ordered child choices
    and the final right turn drive the descent. The two endpoints arrive at settlement. -/
noncomputable def localPair (u : Fin 16) : Suffix.Marks :=
  (sharedEdge.1, descend 1 sharedEdge.1 (List.ofFn (children u) ++ [true]))

theorem local_image (u : Fin 16) : localPair u = freshPair false u := by
  rw [Departure.fresh_pairs]
  have h := descend_image (1/2) [false] (List.ofFn (children u) ++ [true])
  rw [show Reader.address [false] = 0 from rfl] at h
  have addr : Reader.address (Departure.freshWord true u) = (Departure.freshAddress true u).val := rfl
  have fst : Departure.prefixIndex (Departure.freshAddress true u) 1 = 0 := by
    simp [Departure.prefixIndex, Departure.fresh_bits, Departure.freshWord, Reader.address]
  have snd : Departure.prefixIndex (Departure.freshAddress true u) 6 = (Departure.freshAddress true u).val :=
    SixBit.bits_address _
  simp only [localPair, freshPair, Departure.observe, Departure.marks, fst, snd, Prod.map_apply]
  refine Prod.ext rfl ?_
  simpa [sharedEdge, Departure.offset, ← addr, Departure.freshWord] using h

def folded (u : Fin 16) : Suffix.Tail 5 := ⟨2*u.val+1, by have := u.isLt; change _ < 32; omega⟩

theorem local_fold (u : Fin 16) : Suffix.decodeSuffix 5 (localPair u) = folded u := by
  rw [local_image, Departure.fresh_pairs, freshPair, ← Suffix.observe_six]
  have addr : Departure.freshAddress true u = Suffix.pack false (folded u) := by
    apply Fin.ext
    simpa [folded, Suffix.pack, Nat.add_comm] using (Departure.fresh_addresses u).2
  rw [addr, Suffix.reads_suffix]

theorem sampler_walk (u : Fin 16) :
    let z := Registered.peg 6 (Departure.freshAddress false u)
    Pulse.receive 6 z = Departure.freshWord false u ∧ ClockFold.walkMarks 0 5 z = localPair u := by
  let j := Departure.freshAddress false u
  have addr : ClockFold.address 6 (Registered.peg 6 j) = j := PegLaw.cell_at_peg (e := 5) j
  constructor
  · apply Reader.address_injective_at_length
    · simp [Pulse.receive, Pulse.word_length, Departure.freshWord]
    · exact congrArg Fin.val addr
  · rw [ClockFold.walk_observation, addr, Suffix.observe_six, local_image]
    rfl

/-- A uniform seed is an independent fair switch and a uniform four-bit word.
    In the mixture, heads copies the first child choice into the second slot. -/
abbrev Seed := Bool × Fin 16

def select (mixture : Bool) (seed : Seed) : Fin 16 :=
  if mixture && seed.1 then
    ⟨(if children seed.2 0 then 12 else 0) + seed.2.val % 4, by split <;> omega⟩
  else seed.2

theorem selected_children : ∀ m s, let u := select m s
    children u 0 = children s.2 0 ∧
    children u 1 = (if m && s.1 then children s.2 0 else children s.2 1) ∧
    children u 2 = children s.2 2 ∧ children u 3 = children s.2 3 := by decide

def count (m : Bool) (hit : Fin 16 → Bool) : ℕ :=
  (Finset.univ.filter (fun s : Seed => hit (select m s))).card

noncomputable def probability (m : Bool) (hit : Fin 16 → Bool) : ℝ := count m hit / 32

theorem seed_price (m : Bool) (hit : Fin 16 → Bool) :
    price (fun _ : Seed => 1/32) (fun s => hit (select m s)) = probability m hit := by
  classical
  unfold price probability count
  rw [← Finset.sum_filter]
  simp [div_eq_mul_inv]

noncomputable def weight (m : Bool) (u : Fin 16) := probability m (fun v => decide (v = u))

theorem word_weights (m : Bool) (u : Fin 16) :
    weight m u = if m then (if children u 0 = children u 1 then 3/32 else 1/32) else 1/16 := by
  have table : ∀ m u, count m (fun v => decide (v = u)) =
      if m then (if children u 0 = children u 1 then 3 else 1) else 2 := by decide +kernel
  rw [weight, probability, table]
  cases m <;> by_cases h : children u 0 = children u 1 <;> norm_num [h]

theorem four_fair_reports (m : Bool) (i : Fin 4) (b : Bool) :
    probability m (fun u => children u i == b) = 1/2 := by
  have table : ∀ m (i : Fin 4) b, count m (fun u => children u i == b) = 16 := by decide +kernel
  norm_num [probability, table]

noncomputable def freshPrice (m : Bool) (ticket : Suffix.Tail 5 → Bool) :=
  price (fun _ : Seed => 1/32) (fun s => ticket (Suffix.decodeSuffix 5 (localPair (select m s))))

theorem fresh_price (m : Bool) (ticket : Suffix.Tail 5 → Bool) :
    freshPrice m ticket = price (weight m) (fun u => ticket (folded u)) := by
  have atom (u : Fin 16) : Suffix.finiteLaw (fun _ : Seed => 1/32) (select m) {u} = weight m u := by
    rw [weight, ← seed_price]
    apply Finset.sum_congr rfl
    intro s _
    by_cases h : select m s = u <;> simp [h]
  simp only [freshPrice, local_fold]
  simpa only [atom] using PegLaw.group_price (fun _ : Seed => 1/32) (select m) (fun u => ticket (folded u))

/-- The right side is priced on the original sixteen-outcome population after transport.
    The left side runs the ordered choices on the turned tree with its own fresh seed. -/
theorem fair_transport (ticket : Suffix.Tail 5 → Bool) :
    freshPrice false ticket =
      price (fun _ : Fin 16 => 1/16) (fun u => ticket (Suffix.decodeSuffix 5 (freshPair false u))) := by
  have weights : weight false = fun _ => 1/16 := funext fun u => by simp [word_weights]
  simp only [fresh_price, weights, ← local_image, local_fold]

def cellOne (j : Suffix.Tail 5) := decide (j = 1)

theorem cell_one_prices : freshPrice false cellOne = 1/16 ∧ freshPrice true cellOne = 3/32 := by
  have counts : count false (fun u => cellOne (folded u)) = 2 ∧
      count true (fun u => cellOne (folded u)) = 3 := by decide
  simp only [freshPrice, local_fold]
  rw [seed_price false (fun u => cellOne (folded u)), seed_price true (fun u => cellOne (folded u))]
  simp only [probability, counts.1, counts.2]
  norm_num

def prefixIndex (d : ℕ) (u : Fin 16) := u.val / 2^(4-d)

theorem actual_prefix : ∀ (d : Fin 5) u,
    Reader.address ((List.ofFn (children u)).take d.val) = prefixIndex d.val u := by decide

def atPrefix (d k : ℕ) (u : Fin 16) := decide (prefixIndex d u = k)

noncomputable def visits {ι : Type*} [Fintype ι] (w : ι → ℝ) (choose : ι → Fin 16) (d k : ℕ) :=
  price w (fun i => atPrefix d k (choose i))

/-- The public table gives the chance of each child at the particular reached parent. -/
abbrev Rule := ℕ → ℕ → Bool → ℝ

def incoming (k : ℕ) := decide (k % 2 = 1)

def Governs {ι : Type*} [Fintype ι] (w : ι → ℝ) (choose : ι → Fin 16) (rule : Rule) : Prop :=
  visits w choose 0 0 = 1 ∧ ∀ (d : Fin 4) (k : Fin (2^(d.val+1))),
    visits w choose (d.val+1) k.val =
      visits w choose d.val (k.val/2) * rule d.val (k.val/2) (incoming k.val)

/-- Compute the path weight recursively from the table before any voyage is sampled. -/
noncomputable def pathWeight (rule : Rule) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | d+1, k => pathWeight rule d (k/2) * rule d (k/2) (incoming k)

noncomputable def quote (rule : Rule) (ticket : Suffix.Tail 5 → Bool) :=
  price (fun u : Fin 16 => pathWeight rule 4 u.val) (fun u => ticket (folded u))

theorem cell_one_from_rule (rule : Rule) : quote rule cellOne =
    rule 0 0 false * rule 1 0 false * rule 2 0 false * rule 3 0 false := by
  have hit : ∀ u, cellOne (folded u) = decide (u = 0) := by decide
  simp [quote, price, hit, pathWeight, incoming]

theorem path_weight_sound {ι : Type*} [Fintype ι] {w : ι → ℝ} {choose : ι → Fin 16} {rule : Rule}
    (runs : Governs w choose rule) {d k : ℕ} (depth : d ≤ 4) (valid : k < 2^d) :
    pathWeight rule d k = visits w choose d k := by
  induction d generalizing k with
  | zero =>
    have : k = 0 := by simpa using valid
    subst k
    exact runs.1.symm
  | succ d ih =>
    have parent : k/2 < 2^d := by rw [pow_succ] at valid; omega
    exact (congrArg (· * rule d (k/2) (incoming k)) (ih (by omega) parent)).trans
      (runs.2 ⟨d, by omega⟩ ⟨k, valid⟩).symm

/-- The price uses only the inspected rule. Correctness assumes the fresh source obeys
    its conditional probabilities. Settlement gets the two marks after that draw. -/
theorem quote_sound {ι : Type*} [Fintype ι] (w : ι → ℝ) (choose : ι → Fin 16) (rule : Rule)
    (runs : Governs w choose rule) (ticket : Suffix.Tail 5 → Bool) :
    quote rule ticket = price w (fun i => ticket (Suffix.decodeSuffix 5 (localPair (choose i)))) := by
  have atoms : (fun u : Fin 16 => pathWeight rule 4 u.val) = fun u => Suffix.finiteLaw w choose {u} := by
    funext u
    rw [path_weight_sound runs (by decide) (by exact u.isLt)]
    apply Finset.sum_congr rfl
    intro i _
    simp [atPrefix, prefixIndex, Fin.ext_iff]
  rw [quote, atoms]
  simp only [local_fold]
  exact (PegLaw.group_price w choose (fun u => ticket (folded u))).symm

private def quarters (m : Bool) (d k : ℕ) (b : Bool) : ℕ :=
  if m && d == 1 then (if b.toNat = k then 3 else 1) else 2

noncomputable def selectionRule (m : Bool) : Rule := fun d k b => quarters m d k b / 4

theorem programs_govern (m : Bool) : Governs (fun _ : Seed => 1/32) (select m) (selectionRule m) := by
  have root : ∀ m, count m (atPrefix 0 0) = 32 := by decide
  have branching : ∀ m (d : Fin 4) (k : Fin (2^(d.val+1))),
      4 * count m (atPrefix (d.val+1) k.val) =
      count m (atPrefix d.val (k.val/2)) * quarters m d.val (k.val/2) (incoming k.val) := by decide +kernel
  constructor
  · simp only [visits, seed_price m (atPrefix 0 0), probability, root]
    norm_num
  · intro d k
    simp only [visits, seed_price m (atPrefix _ _), probability, selectionRule]
    have eq : (4 : ℝ) * (count m (atPrefix (d.val+1) k.val) : ℝ) =
        (count m (atPrefix d.val (k.val/2)) : ℝ) * quarters m d.val (k.val/2) (incoming k.val) := by
      exact_mod_cast branching m d k
    linarith only [eq]

theorem second_child_odds (first : Bool) :
    selectionRule false 1 first.toNat first = 1/2 ∧
    selectionRule true 1 first.toNat first = 3/4 ∧ selectionRule true 1 first.toNat (!first) = 1/4 := by
  cases first <;> norm_num [selectionRule, quarters]

/-- The actual conditional probability of repeating the first bit at the reached parent. -/
theorem second_given_first (m first : Bool) :
    visits (fun _ : Seed => 1/32) (select m) 2 (3*first.toNat) /
      visits (fun _ : Seed => 1/32) (select m) 1 first.toNat = if m then 3/4 else 1/2 := by
  have one : first.toNat < 2^1 := by cases first <;> decide
  have two : 3*first.toNat < 2^2 := by cases first <;> decide
  rw [← path_weight_sound (programs_govern m) (by decide) two,
    ← path_weight_sound (programs_govern m) (by decide) one]
  cases m <;> cases first <;> norm_num [pathWeight, selectionRule, quarters, incoming]

theorem public_quotes : quote (selectionRule false) cellOne = 1/16 ∧ quote (selectionRule true) cellOne = 3/32 :=
  ⟨(quote_sound _ _ _ (programs_govern false) _).trans cell_one_prices.1,
   (quote_sound _ _ _ (programs_govern true) _).trans cell_one_prices.2⟩

theorem transport_from_rule {ι : Type*} [Fintype ι] (w : ι → ℝ) (choose : ι → Fin 16)
    (runs : Governs w choose (selectionRule false)) (ticket : Suffix.Tail 5 → Bool) :
    price w (fun i => ticket (Suffix.decodeSuffix 5 (localPair (choose i)))) =
      price (fun _ : Fin 16 => 1/16) (fun u => ticket (Suffix.decodeSuffix 5 (freshPair false u))) :=
  (quote_sound _ _ _ runs ticket).symm.trans
    ((quote_sound _ _ _ (programs_govern false) ticket).trans (fair_transport ticket))

theorem folded_injective : Function.Injective folded := by
  intro u v h
  have eq := congrArg Fin.val h
  dsimp [folded] at eq
  exact Fin.ext (by omega)

theorem possible_suffixes (m : Bool) : Set.range (fun s => folded (select m s)) = Set.range folded := by
  ext k
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨select m s, rfl⟩
  · rintro ⟨u, rfl⟩
    exact ⟨(false,u), by simp [select]⟩

/-- Information available before departure in the control. The law of the child
    conditional on the reached prefix is supplied separately in the positive theorem. -/
structure Briefing where
  edge : ℂ × ℂ
  orderedChild : ℕ → ℂ → Bool → ℂ
  possible : Set (Suffix.Tail 5)
  marginal : Fin 4 → Bool → ℝ

noncomputable def briefing (m : Bool) : Briefing :=
  ⟨sharedEdge, child, Set.range (fun s => folded (select m s)),
    fun i b => probability m (fun u => children u i == b)⟩

theorem same_briefing : briefing false = briefing true := by
  simp only [briefing, possible_suffixes, four_fair_reports]

theorem no_briefing_price : ¬ ∃ prequote : Briefing → ℝ,
    ∀ m, prequote (briefing m) = freshPrice m cellOne := by
  rintro ⟨prequote, h⟩
  have fair := h false
  rw [same_briefing, h true, cell_one_prices.1, cell_one_prices.2] at fair
  norm_num at fair

theorem first_child_control :
    (∀ u, Suffix.decodeSuffix 5 (freshPair false u) = Suffix.decodeSuffix 5 (freshPair true u)) ∧
    Departure.freshPrice false = 1 ∧ Departure.freshPrice true = 0 :=
  ⟨fun u => congrArg _ (Departure.fresh_pairs u), Departure.fresh_prices⟩

end Landfall.FreshDraw
