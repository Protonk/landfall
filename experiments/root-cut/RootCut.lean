import Arithmetic.SquareCarry
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Log
import Mathlib.Data.Fintype.Card

namespace Landfall.RootCut

abbrev Digit := Bool × Bool
def value (d : Digit) := 2 * d.1.toNat + d.2.toNat
def accepted (a q : ℕ) := q*q ≤ a ∧ a < (q+1)*(q+1)
def nextBit (a : ℕ) (d : Digit) := decide ((4*a + value d).sqrt % 2 = 1)
def flags (q r : ℕ) := (decide (q < r), decide (r = q))
def receive (pins : Bool × Bool) (d : Digit) := pins.1 || (pins.2 && (d.1 || d.2))
def trial (q r : ℕ) (d : Digit) := decide (4*q+1 ≤ 4*r+value d)

private theorem digit_lt (d : Digit) : value d < 4 := by
  rcases d with ⟨h,l⟩; cases h <;> cases l <;> decide

theorem accepted_remainders (a q : ℕ) :
    accepted a q ↔ ∃ r ≤ 2*q, a = q*q+r := by
  constructor
  · rintro ⟨lo, hi⟩
    refine ⟨a-q*q, ?_, by omega⟩
    have : a ≤ q*q+2*q := by nlinarith
    omega
  · rintro ⟨r, hr, rfl⟩
    constructor <;> nlinarith

theorem root_step (q r : ℕ) (d : Digit) (hr : r ≤ 2*q) :
    (4*(q*q+r)+value d).sqrt = 2*q + (trial q r d).toNat := by
  have hd := digit_lt d
  by_cases h : 4*q+1 ≤ 4*r+value d <;> simp [trial, h] <;>
    symm <;> apply Nat.eq_sqrt.mpr <;> constructor <;> nlinarith

theorem flags_trial (q r : ℕ) (d : Digit) : receive (flags q r) d = trial q r d := by
  rcases d with ⟨h,l⟩
  by_cases gt : q < r <;> by_cases eq : r = q <;> cases h <;> cases l <;>
    simp [receive, flags, trial, value, Bool.toNat, gt, eq] <;> omega

theorem one_digit (q r : ℕ) (d : Digit) (hr : r ≤ 2*q) :
    receive (flags q r) d = nextBit (q*q+r) d := by
  rw [flags_trial]; unfold nextBit; rw [root_step q r d hr]
  cases trial q r d <;> simp [Bool.toNat]

def advance (a : ℕ) (d : Digit) := 4*a+value d
def digitsOfRoot (a : ℕ) : List Digit → List Bool
  | [] => []
  | d::ds => nextBit a d :: digitsOfRoot (advance a d) ds
def extend (a : ℕ) (ds : List Digit) := ds.foldl advance a
def pack (q : ℕ) (bs : List Bool) := bs.foldl (fun a b => 2*a+b.toNat) q

def resume (q r : ℕ) : List Digit → List Bool
  | [] => []
  | d::ds =>
    let b := receive (flags q r) d
    let rem := if b then 4*r+value d-(4*q+1) else 4*r+value d
    b :: resume (2*q+b.toNat) rem ds

theorem resume_correct (ds : List Digit) (q r : ℕ) (hr : r ≤ 2*q) :
    resume q r ds = digitsOfRoot (q*q+r) ds := by
  induction ds generalizing q r with
  | nil => rfl
  | cons d ds ih =>
    simp only [resume, digitsOfRoot, List.cons.injEq]
    refine ⟨one_digit q r d hr, ?_⟩
    rw [flags_trial]
    have hd := digit_lt d
    by_cases h : 4*q+1 ≤ 4*r+value d
    · simp [trial, h]
      have rem := Nat.sub_add_cancel h
      have eq : advance (q*q+r) d =
          (2*q+1)*(2*q+1)+(4*r+value d-(4*q+1)) := by unfold advance; nlinarith
      rw [eq]; apply ih; omega
    · simp [trial, h]
      have eq : advance (q*q+r) d = (2*q)*(2*q)+(4*r+value d) := by unfold advance; ring
      rw [eq]; apply ih; omega

theorem pack_root (a : ℕ) (ds : List Digit) :
    pack a.sqrt (digitsOfRoot a ds) = (extend a ds).sqrt := by
  induction ds generalizing a with
  | nil => rfl
  | cons d ds ih =>
    change pack (2*a.sqrt+(nextBit a d).toNat) (digitsOfRoot (advance a d) ds) = _
    suffices 2*a.sqrt+(nextBit a d).toNat = (advance a d).sqrt by rw [this]; exact ih _
    generalize hq : a.sqrt = q
    obtain ⟨r, hr, ar⟩ := (accepted_remainders a q).mp (Nat.eq_sqrt.mp hq.symm)
    rw [ar, ← one_digit q r d hr, flags_trial]
    exact (root_step q r d hr).symm

/-- Leading zero digits allow every representable A at the same prefix length. -/
theorem reachable (n a : ℕ) (bound : a < 4^n) :
    ∃ ds : List Digit, ds.length = n ∧ extend 0 ds = a := by
  induction n generalizing a with
  | zero =>
    have : a = 0 := by simpa using bound
    exact ⟨[],rfl,this.symm⟩
  | succ n ih =>
    rw [pow_succ] at bound
    obtain ⟨pre, len, val⟩ := ih (a / 4) ((Nat.div_lt_iff_lt_mul (by decide)).mpr bound)
    have low : ∃ d : Digit, value d = a % 4 := by
      have : a%4 = 0 ∨ a%4 = 1 ∨ a%4 = 2 ∨ a%4 = 3 := by omega
      rcases this with h|h|h|h
      · exact ⟨(false,false),h.symm⟩
      · exact ⟨(false,true),h.symm⟩
      · exact ⟨(true,false),h.symm⟩
      · exact ⟨(true,true),h.symm⟩
    obtain ⟨d, hd⟩ := low
    refine ⟨pre ++ [d], by simp [len], ?_⟩
    simp only [extend, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change 4 * extend 0 pre + value d = a
    rw [val, hd]; omega

def zeroDigit : Digit := (false,false)
private theorem zero_extension (a k : ℕ) :
    extend a (List.replicate k zeroDigit) = a*(2^k)*(2^k) := by
  induction k generalizing a with
  | zero => simp [extend]
  | succ k ih =>
    rw [List.replicate_succ]
    change extend (4*a+0) (List.replicate k zeroDigit) = _
    rw [ih, pow_succ]; ring

theorem scaled_separates {q a b t : ℕ} (valid : accepted a q) (lt : a < b) (size : 2*(q+1) ≤ t) :
    (a*t*t).sqrt < (b*t*t).sqrt := by
  let u := (a*t*t).sqrt
  have upper : u < (q+1)*t := by
    apply Nat.sqrt_lt.mpr
    have h := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right valid.2
      (by omega : 0 < t)) (by omega : 0 < t)
    nlinarith
  have space : 2*u+1 ≤ t*t := by nlinarith [Nat.mul_le_mul_right t size]
  have floor : u*u ≤ a*t*t := Nat.sqrt_le (a*t*t)
  have step := Nat.mul_le_mul_right t (Nat.mul_le_mul_right t (Nat.succ_le_of_lt lt))
  change u+1 ≤ (b*t*t).sqrt
  apply Nat.le_sqrt.mpr; nlinarith

def witnessLength (q : ℕ) := Nat.clog 2 (2*(q+1))
theorem common_zeros {q r s : ℕ} (lt : r < s) (bound : s ≤ 2*q) :
    digitsOfRoot (q*q+r) (List.replicate (witnessLength q) zeroDigit) ≠
    digitsOfRoot (q*q+s) (List.replicate (witnessLength q) zeroDigit) := by
  intro same
  have legal (x : ℕ) (h : x ≤ 2*q) : accepted (q*q+x) q :=
    (accepted_remainders _ _).mpr ⟨x,h,rfl⟩
  have left := pack_root (q*q+r) (List.replicate (witnessLength q) zeroDigit)
  have right := pack_root (q*q+s) (List.replicate (witnessLength q) zeroDigit)
  rw [← Nat.eq_sqrt.mpr (legal r (by omega)), zero_extension, same] at left
  rw [← Nat.eq_sqrt.mpr (legal s bound), zero_extension] at right
  have apart := scaled_separates (legal r (by omega)) (b := q*q+s) (by omega)
    (Nat.le_pow_clog (by decide : 1 < 2) (2*(q+1)))
  exact (Nat.ne_of_lt apart) (left.symm.trans right)

-- The public q chooses the protocol. Every bit pattern below 2^b is a message.
def FitsCut {X Y : Type} (q b : ℕ) (answer : ℕ → X → Y) : Prop :=
  ∃ (send : ℕ → ℕ) (read : ℕ → X → Y), ∀ r ≤ 2*q,
    send r < 2^b ∧ ∀ x, read (send r) x = answer r x
def one (q r : ℕ) := nextBit (q*q+r)
def allBits (q r : ℕ) := digitsOfRoot (q*q+r)
def oneCode (q r : ℕ) := 2*(flags q r).1.toNat + (flags q r).2.toNat
def readOne (code : ℕ) := receive (decide (2 ≤ code), decide (code % 2 = 1))

private theorem code_spec (q r : ℕ) (d : Digit) :
    oneCode q r < 4 ∧ readOne (oneCode q r) d = receive (flags q r) d := by
  unfold oneCode
  rcases flags q r with ⟨h,l⟩; cases h <;> cases l <;> decide +revert

private theorem rows {q : ℕ} (pos : 1 ≤ q) :
    one q 0 (false,true) = false ∧ one q q (false,true) = true ∧
    one q 0 zeroDigit = false ∧ one q q zeroDigit = false ∧ one q (q+1) zeroDigit = true := by
  unfold one
  simp only [← one_digit q 0 _ (by omega), ← one_digit q q _ (by omega),
    ← one_digit q (q+1) _ (by omega)]
  simp [flags, receive, zeroDigit]; omega

theorem one_price {q b : ℕ} (pos : 1 ≤ q) : FitsCut q b (one q) ↔ 2 ≤ b := by
  constructor
  · rintro ⟨send, read, h⟩
    obtain ⟨lo, mid, lo0, mid0, hi⟩ := rows pos
    have h0 := h 0 (by omega)
    have h1 := h q (by omega)
    have h2 := h (q+1) (by omega)
    have sep {r s : ℕ} (hr : r ≤ 2*q) (hs : s ≤ 2*q) (d : Digit)
        (diff : one q r d ≠ one q s d) : send r ≠ send s := by
      intro eq; apply diff; rw [← (h r hr).2 d, ← (h s hs).2 d, eq]
    have := sep (by omega : 0 ≤ 2*q) (by omega : q ≤ 2*q) (false,true) (by simp [lo, mid])
    have := sep (by omega : 0 ≤ 2*q) (by omega : q+1 ≤ 2*q) zeroDigit (by simp [lo0, hi])
    have := sep (by omega : q ≤ 2*q) (by omega : q+1 ≤ 2*q) zeroDigit (by simp [mid0, hi])
    by_contra! small
    have capacity : 2^b ≤ 2 := Nat.pow_le_pow_right (by decide) (by omega : b ≤ 1)
    omega
  · intro enough
    refine ⟨oneCode q, readOne, fun r hr => ⟨?_, fun d => (code_spec q r d).2.trans (one_digit q r d hr)⟩⟩
    exact (code_spec q r zeroDigit).1.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) enough)

theorem zero_root (b : ℕ) : FitsCut 0 b (one 0) := by
  refine ⟨fun _ => 0, fun _ d => d.1 || d.2, fun r hr => ⟨by positivity, ?_⟩⟩
  have : r = 0 := by omega
  subst r; intro d; rw [one, ← one_digit 0 0 d (by decide)]; rfl

theorem stop_price (q : ℕ) : FitsCut q 0 (fun _ (_ : Unit) => q) :=
  ⟨fun _ => 0, fun _ _ => q, fun _ _ => ⟨Nat.zero_lt_one, fun _ => rfl⟩⟩

def EarlyFits (q b : ℕ) : Prop :=
  ∃ (send : ℕ → Digit → ℕ) (read : ℕ → Digit → Bool), ∀ r d, r ≤ 2*q →
    send r d < 2^b ∧ read (send r d) d = one q r d

theorem early_price {q b : ℕ} (pos : 1 ≤ q) : EarlyFits q b ↔ 1 ≤ b := by
  constructor
  · rintro ⟨send, read, h⟩
    by_contra! small
    have eq : b = 0 := by omega
    have lo := h 0 (false,true) (by omega)
    have mid := h q (false,true) (by omega)
    rw [eq] at lo mid; simp only [pow_zero] at lo mid
    have same : send 0 (false,true) = send q (false,true) := by omega
    obtain ⟨lo', mid', _⟩ := rows pos
    have := lo.2; rw [same, mid.2, lo', mid'] at this; contradiction
  · intro enough
    refine ⟨fun r d => (receive (flags q r) d).toNat, fun c _ => decide (c = 1), ?_⟩
    intro r d hr; rw [one, ← one_digit q r d hr]
    have two : 2 ≤ 2^b := Nat.pow_le_pow_right (by decide : 0 < 2) enough
    cases hb : receive (flags q r) d <;> simp [hb, Bool.toNat]; omega

theorem early_zero (b : ℕ) : EarlyFits 0 b := by
  obtain ⟨send, read, h⟩ := zero_root b
  exact ⟨fun r _ => send r, read, fun r d hr => ⟨(h r hr).1, (h r hr).2 d⟩⟩

/-- The digit was present at the latch and only the saved verdict reaches the output. -/
def VerdictOnly (q b : ℕ) : Prop :=
  ∃ (send : ℕ → Digit → ℕ) (read : ℕ → Bool), ∀ r d, r ≤ 2*q →
    send r d < 2^b ∧ read (send r d) = one q r d

theorem verdict_only_price (q b : ℕ) : VerdictOnly q b ↔ 1 ≤ b := by
  constructor
  · rintro ⟨send, read, h⟩
    by_contra! small
    have eq : b = 0 := by omega
    have lo := h q (false,false) (by omega)
    have hi := h q (false,true) (by omega)
    rw [eq] at lo hi; simp only [pow_zero] at lo hi
    have same : send q (false,false) = send q (false,true) := by omega
    have conflict := lo.2
    rw [same, hi.2] at conflict
    simp [one, ← one_digit q q _ (by omega), flags, receive] at conflict
  · intro enough
    refine ⟨fun r d => (receive (flags q r) d).toNat, fun c => decide (c = 1), ?_⟩
    intro r d hr; rw [one, ← one_digit q r d hr]
    have two : 2 ≤ 2^b := Nat.pow_le_pow_right (by decide : 0 < 2) enough
    cases hb : receive (flags q r) d <;> simp [hb, Bool.toNat]; omega

theorem suffix_price (q b : ℕ) : FitsCut q b (allBits q) ↔ Nat.clog 2 (2*q+1) ≤ b := by
  rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
  constructor
  · rintro ⟨send, read, h⟩
    let code (i : Fin (2*q+1)) : Fin (2^b) := ⟨send i, (h i (by omega)).1⟩
    have inj : Function.Injective code := by
      intro i j equal
      have msg := congrArg Fin.val equal
      change send i = send j at msg
      have agree (ds : List Digit) : digitsOfRoot (q*q+i) ds = digitsOfRoot (q*q+j) ds := by
        change allBits q i ds = allBits q j ds
        rw [← (h i (by omega)).2 ds, ← (h j (by omega)).2 ds, msg]
      apply Fin.ext
      rcases lt_trichotomy i.val j.val with lt|eq|lt
      · exact False.elim (common_zeros lt (by omega : j.val ≤ 2*q) (agree _))
      · exact eq
      · exact False.elim (common_zeros lt (by omega : i.val ≤ 2*q) (agree _).symm)
    simpa using Fintype.card_le_of_injective code inj
  · intro enough
    exact ⟨id, resume q, fun r hr => ⟨by simpa using (show r < 2^b by omega), fun ds => resume_correct ds q r hr⟩⟩

-- The target is Boolean-valued, represented by 0 and 1 in the reader's real additive scores.
def andTable : Table := fun u v => if u && v then 1 else 0

theorem and_early : ∃ w, SquareCarry.earlyScore w SquareCarry.wordCarry = andTable :=
  SquareCarry.early_exact andTable

theorem and_late : ¬ ∃ w h, Fits andTable (SquareCarry.lateScore w h) 0 := by
  rw [SquareCarry.late_iff, Reader.canFit_sixBits_iff, canFit_iff]
  norm_num [andTable, discrepancy]

theorem and_replay : ∃ (w : Reader.Charge (Fin 3)) (finalCharge : Fin 3 → Bool → Bool → ℝ),
    ∀ u v, Reader.score w u v + finalCharge (SquareCarry.terminal u v)
      (SquareCarry.wordCarry u v) ((Reader.word u v).getLastD false) = andTable u v :=
  SquareCarry.late_with_last_bit andTable

theorem flag_thresholds (q r : ℕ) :
    ((flags q r).1 = true ↔ (2*q+1)^2 < 4*(q*q+r)) ∧
    ((flags q r).2 = true ↔ 4*(q*q+r)+1 = (2*q+1)^2) := by
  simp only [flags, decide_eq_true_eq]; constructor <;> constructor <;> intro h <;> nlinarith

/-- At q=2 the first query contains d alone. Dido can remember d when e arrives. -/
def twoAtTwo (r : ℕ) (query : Digit × Option Digit) :=
  match query.2 with
  | none => nextBit (4+r) query.1
  | some e => nextBit (advance (4+r) query.1) e
def finishTwo (reply : Digit × Option Digit → Bool) (d e : Digit) :=
  pack 2 [reply (d,none), reply (d,some e)]
private def twoColumns (reply : Digit × Option Digit → Bool) :=
  (finishTwo reply zeroDigit (false,true), finishTwo reply (false,true) zeroDigit)

theorem two_digit_price (b : ℕ) : FitsCut 2 b twoAtTwo ↔ 3 ≤ b := by
  constructor
  · rintro ⟨send, read, correct⟩
    have distinct : ∀ i j : Fin 5, twoColumns (twoAtTwo i) = twoColumns (twoAtTwo j) → i = j := by
      decide +kernel
    let code (i : Fin 5) : Fin (2^b) := ⟨send i, (correct i (by omega)).1⟩
    have seen (i : Fin 5) : twoColumns (read (send i)) = twoColumns (twoAtTwo i) := by
      simp only [twoColumns, finishTwo, (correct i (by omega)).2]
    have inj : Function.Injective code := by
      intro i j eq
      have merged : send i = send j := congrArg Fin.val eq
      apply distinct; rw [← seen i, ← seen j, merged]
    have room : 5 ≤ 2^b := by simpa using Fintype.card_le_of_injective code inj
    exact (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr room
  · intro enough
    have room : 8 ≤ 2^b := Nat.pow_le_pow_right (by decide : 0 < 2) enough
    exact ⟨id, twoAtTwo, fun r hr => ⟨by dsimp; omega, fun _ => rfl⟩⟩

theorem two_digit_collision (d e : Digit) : ∃ r : Fin 4,
    finishTwo (twoAtTwo r) d e = finishTwo (twoAtTwo (r.val+1)) d e := by
  decide +revert +kernel

end Landfall.RootCut
