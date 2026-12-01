import Arithmetic.Release
import Arithmetic.Rising

namespace Landfall.OuterCylinder

open Release Pulse
open LastBit (spacing)

/-- One additional trit: 0 for 00, 2 for 11, and 1 for mixed. After just one
bit its provisional outer value remembers that first bit. -/
abbrev Tag := Fin 3

def side (b : Bool) : Tag := if b then 2 else 0
def classify (a b : Bool) : Tag := if a = b then side a else 1

def stepTag (i : ℕ) (t : Tag) (b : Bool) : Tag :=
  if i = 0 then side b else if i = 1 then (if t = side b then t else 1) else t

def machine : SixBit.Machine (Division.DigitState × Tag) where
  start := (Division.initial, 1)
  step i s b := ((SixBit.register false false).step i s.1 b, stepTag i s.2 b)
  code s := 3 * (SixBit.register false false).code s.1 + s.2.val

def gate : Gate (Division.DigitState × Tag) := fun m s =>
  if 2 ≤ m ∧ s.2 ≠ 1 then some (m+1) else none

noncomputable def weights : Reader.Charge (Division.DigitState × Tag) := fun i s b =>
  if 2 ≤ i ∧ b = true ∧ s.2 = 2 then -(spacing i)/2 else 0

def waiting (u : Bool) (n : ℕ) := [u,u] ++ List.replicate n false
def completed (u : Bool) (n : ℕ) := waiting u n ++ [true]

@[simp] theorem waiting_length (u n) : (waiting u n).length = n+2 := by simp [waiting]

private theorem frozen (i : ℕ) (s : Division.DigitState × Tag) (b : Bool) (hi : 2 ≤ i) :
    (machine.step i s b).2 = s.2 := by simp [machine, stepTag, show i ≠ 0 by omega, show i ≠ 1 by omega]

private theorem frozen_tail (xs : List Bool) (i s) (hi : 2 ≤ i) :
    (Reader.stateAfter machine.step i s xs).2 = s.2 := by
  induction xs generalizing i s with
  | nil => rfl
  | cons b xs ih => exact (ih _ _ (by omega)).trans (frozen i s b hi)

theorem retained (a b : Bool) (tail : List Bool) :
    (state machine (a::b::tail)).2 = classify a b := by
  rw [show state machine (a::b::tail) = Reader.stateAfter machine.step 2
    (state machine [a,b]) tail from rfl, frozen_tail _ _ _ (by decide)]
  cases a <;> cases b <;> rfl

private theorem live_tail (xs : List Bool) (i s) (hi : 2 ≤ i) :
    scan machine gate i s xs = none ↔ s.2 = 1 ∨ true ∉ xs := by
  induction xs generalizing i s with
  | nil => simp [scan]
  | cons b xs ih =>
    cases b <;> by_cases ht : s.2 = 1 <;>
      simp [scan, gate, hi, ht, ih (i+1) _ (by omega), frozen i s _ hi]

theorem live_after_two (a b : Bool) (tail : List Bool) :
    Live machine gate (a::b::tail) ↔ a ≠ b ∨ true ∉ tail := by
  cases a <;> cases b <;>
    change scan machine gate 2 (state machine [_,_]) tail = none ↔ _ <;>
    rw [live_tail _ _ _ (by decide)] <;> simp [state, Reader.stateAfter, machine, stepTag, side]

private theorem waiting_tag (u n) : (state machine (waiting u n)).2 = side u := by
  simpa [waiting, classify] using retained u u (List.replicate n false)

private theorem waiting_ready (u : Bool) (n : ℕ) :
    Live machine gate (waiting u n) ∧ gate (waiting u n).length (state machine (waiting u n)) =
      some ((waiting u n).length+1) := by
  constructor
  · exact (live_after_two ..).mpr (Or.inr (by simp))
  · cases u <;> simp [gate, waiting_tag, side]

private theorem ready_iff (p : List Bool) (k : ℕ) :
    (Live machine gate p ∧ gate p.length (state machine p) = some k) ↔
      (∃ u n, p = waiting u n) ∧ k = p.length + 1 := by
  constructor
  · rintro ⟨live, arm⟩
    have enough : 2 ≤ p.length ∧ (state machine p).2 ≠ 1 := by
      by_contra no; simp [gate, no] at arm
    simp [gate, enough] at arm
    refine ⟨?_, arm.symm⟩
    match p with
    | [] | [_] => simp at enough
    | a::b::tail =>
      have same : a = b := by
        by_contra diff
        exact enough.2 (by simp [retained, classify, diff])
      subst b
      have zeros := (live_after_two ..).mp live
      have tailEq : tail = List.replicate tail.length false := List.eq_replicate_iff.mpr
        ⟨rfl, fun b hb => by cases b <;> simp_all⟩
      exact ⟨a, tail.length, congrArg (fun t => a::a::t) tailEq⟩
  · rintro ⟨⟨u,n,rfl⟩,rfl⟩
    exact waiting_ready u n

theorem release_language (x : List Bool) :
    Ends machine gate x ↔ ∃ u n, x = completed u n := by
  obtain rfl | ⟨p,b,rfl⟩ := List.eq_nil_or_concat x
  · simp [Ends, scan, completed]
  · rw [List.concat_eq_append, ends_snoc]
    constructor
    · rintro ⟨live, rfl, k, arm⟩
      obtain ⟨⟨u,n,rfl⟩,_⟩ := (ready_iff ..).mp ⟨live,arm⟩
      exact ⟨u,n,rfl⟩
    · rintro ⟨u,n,eq⟩
      obtain ⟨rfl,last⟩ := List.append_inj' (show p ++ [b] = waiting u n ++ [true] from eq) rfl
      obtain rfl : b = true := List.cons.inj last |>.1
      exact ⟨(waiting_ready u n).1,rfl,_,(waiting_ready u n).2⟩

theorem completed_injective : Function.Injective (fun un : Bool × ℕ => completed un.1 un.2) := by
  rintro ⟨u,n⟩ ⟨v,k⟩ eq
  have sizes := congrArg List.length eq
  have times : n = k := by simpa [completed] using sizes
  have first := congrArg List.head? eq
  have tags : u = v := by simpa [completed, waiting] using first
  simp [times, tags]

noncomputable def base (u : Bool) : ℝ := if u then 7/4 else 1

theorem waiting_mark (u : Bool) (n : ℕ) : ReadingPair.mark (waiting u n) = base u := by
  induction n with
  | zero =>
    cases u <;> norm_num [waiting, base, ReadingPair.mark, SquareCarry.edge, Reader.address, List.foldl]
  | succ n ih =>
    rw [show waiting u (n+1) = waiting u n ++ [false] by simp [waiting, List.replicate_succ'],
      ReadingPair.mark_zero, ih]

noncomputable def releasedLength (u : Bool) (m : ℕ) := if u then spacing m / 2 else spacing m

private theorem released_word (u : Bool) (m : ℕ) : phaseWord (m+1) (releasedLength u m) =
    List.replicate m false ++ [!u] := by
  have pos : 0 < spacing m := by unfold spacing; positivity
  have bound : spacing m < 1 := by
    rw [spacing, div_lt_one (by positivity)]
    exact one_lt_pow₀ (by norm_num) (by omega)
  have unit : (2:ℝ)^(m+1) * spacing m = 1 := by simp [spacing]
  apply phaseWord_of_interval (by cases u <;> simp [releasedLength, Set.mem_Ico] <;> constructor <;> linarith) _ _ (by simp)
  cases u <;> simp [releasedLength, Reader.address_snoc, Rising.zero_address, ← mul_div_assoc, unit]
  norm_num

/-- The same installed gate and weighting work at every release time. -/
theorem outer_release (u : Bool) (n : ℕ) :
    let p := waiting u n
    run machine gate weights (completed u n) = some (releasedLength u p.length, p.length+1) ∧
    phaseWord (p.length+1) (releasedLength u p.length) = reference (p.length+1) p := by
  let p := waiting u n
  have seg : segment machine weights p = releasedLength u p.length := by
    rw [segment_charge]
    cases u <;> simp [p, weights, waiting_tag, releasedLength, side]
    ring
  refine ⟨(armed_release weights (waiting_ready u n).1 (waiting_ready u n).2).1.trans (by rw [seg]), ?_⟩
  rw [released_word, Rising.next_word]
  have bounds := Rising.outer_bits p.length (Reader.address p) (by simp [p])
  change (ReadingPair.mark p ≤ 5/4 → _) ∧ (7/4 ≤ ReadingPair.mark p → _) at bounds
  rw [waiting_mark] at bounds
  cases u
  · rw [bounds.1 (by norm_num [base])]; rfl
  · rw [bounds.2 (by norm_num [base])]; rfl

theorem outer_sound : Sound machine gate (fun _ => True) weights := by
  intro m s k arm p hp
  obtain ⟨rfl,rfl,live,_⟩ := hp
  obtain ⟨⟨u,n,rfl⟩,rfl⟩ := (ready_iff ..).mp ⟨live,arm⟩
  have actual := (armed_release weights live arm).1
  have certified := outer_release u n
  rw [← show waiting u n ++ [true] = completed u n from rfl] at certified
  have eq := Option.some.inj (actual.symm.trans certified.1)
  exact (congrArg (phaseWord _) (Prod.mk.inj eq).1).trans certified.2

/-- Infinite inputs with no completed prefix: mixed opening or a tail consisting entirely of zeros. -/
theorem never_releases (a b : Bool) (tail : ℕ → Bool) :
    (∀ n : ℕ, Live machine gate (a::b::List.ofFn (fun i : Fin n => tail i.val))) ↔
      a ≠ b ∨ ∀ i, tail i = false := by
  simp only [live_after_two, List.mem_ofFn]
  by_cases h : a = b
  · simp only [h, ne_self_iff_false, false_or, not_exists]
    constructor
    · intro all i
      exact Bool.eq_false_iff.mpr (all (i+1) ⟨i, by omega⟩)
    · intro all n i; simp [all]
  · simp [h]

end Landfall.OuterCylinder
