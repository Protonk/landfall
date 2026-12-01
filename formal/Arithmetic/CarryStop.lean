import Arithmetic.SplicePrecision

/-! After the initial words the reader at the join gets one pair of bits per tick.
The first equal pair decides the carry into the original addresses. -/
namespace Landfall.CarryStop

open Pulse Join

abbrev Tick := Bool × Bool

def scan : List Tick → Option Bool
  | [] => none
  | (a,b)::rest => if a = b then some a else scan rest

def after (d : ℕ) (u v : List Bool) : List Tick := (u.drop d).zip (v.drop d)

theorem waiting_iff (ps : List Tick) : scan ps = none ↔ ∀ p ∈ ps, p.1 ≠ p.2 := by
  induction ps with
  | nil => simp [scan]
  | cons p ps ih =>
    obtain ⟨a,b⟩ := p
    by_cases eq : a = b <;> simp [scan, eq, ih]

/-- The online reader retains just its verdict. Equal bits decide a pending
verdict, and a decided verdict survives every later tick. -/
def step (verdict : Option Bool) (p : Tick) : Option Bool :=
  verdict.orElse fun _ => if p.1 = p.2 then some p.1 else none

theorem scan_snoc (ps : List Tick) (p : Tick) : scan (ps ++ [p]) = step (scan ps) p := by
  unfold step
  induction ps with
  | nil => cases p; rfl
  | cons q ps ih => cases q with
    | mk a b => by_cases eq : a = b <;> simp [scan, eq, ih]

/-- The sum of the two suffix addresses is below, on, or above the last
ambiguous address. This also handles an empty suffix. -/
theorem scan_bounds (ps : List Tick) :
    let n := Reader.address (ps.map Prod.fst) + Reader.address (ps.map Prod.snd)
    match scan ps with
    | none => n+1 = 2^ps.length
    | some false => n+2 ≤ 2^ps.length
    | some true => 2^ps.length ≤ n := by
  induction ps using List.reverseRecOn with
  | nil => rfl
  | append_singleton ps p ih =>
    obtain ⟨a,b⟩ := p
    rw [scan_snoc, step]
    simp only [List.map_append, List.map_cons, List.map_nil, Reader.address_snoc, List.length_append,
      List.length_cons, List.length_nil, Nat.zero_add, pow_succ]
    cases h : scan ps with
    | none => cases a <;> cases b <;> simp_all <;> omega
    | some c => cases c <;> cases a <;> cases b <;> simp_all <;> omega

private theorem doubled (x : ℝ) : (doubleStep (Int.fract x)).2 = Int.fract (2*x) := by
  have split : 2*x = 2*Int.fract x + ((2*⌊x⌋ : ℤ) : ℝ) := by
    push_cast; linarith only [Int.fract_add_floor x]
  rw [split, Int.fract_add_intCast]
  unfold doubleStep
  split
  · rename_i hi
    rw [← Int.fract_sub_one (2*Int.fract x), Int.fract_eq_self.mpr
      (show 2*Int.fract x-1 ∈ Set.Ico 0 1 by constructor <;> linarith [Int.fract_lt_one x])]
  · rename_i lo
    rw [Int.fract_eq_self.mpr (show 2*Int.fract x ∈ Set.Ico 0 1 by constructor <;> linarith [Int.fract_nonneg x])]

private theorem phaseWord_cons (t : ℕ) (x : ℝ) :
    phaseWord (t+1) x = (doubleStep (Int.fract x)).1 :: phaseWord t (2*x) := by simp [phaseWord, word, doubled]

theorem phaseWord_append (d t : ℕ) (x : ℝ) :
    phaseWord (d+t) x = phaseWord d x ++ phaseWord t (2^d*x) := by
  induction d generalizing x with
  | zero => simp [phaseWord, word]
  | succ d ih =>
    rw [Nat.succ_add, phaseWord_cons, phaseWord_cons d, ih, List.cons_append, pow_succ, mul_assoc]

theorem phaseWord_prefix {m n : ℕ} (h : m ≤ n) (x : ℝ) : (phaseWord m x).IsPrefix (phaseWord n x) := by
  simpa only [phaseWord, take_word _ h] using List.take_prefix m (phaseWord n x)

private theorem fill {w : List Bool} {f : ℝ} (hf : f ∈ Set.Ico 0 1) :
    let x := ((Reader.address w : ℝ)+f) / 2^w.length
    phaseWord w.length x = w ∧ Int.fract (2^w.length*x) = f := by
  let N := (2:ℝ)^w.length
  have pos : 0 < N := by dsimp [N]; positivity
  have bound : (Reader.address w : ℝ)+1 ≤ N := by dsimp [N]; exact_mod_cast SquareCarry.address_lt w
  have norm : ((Reader.address w : ℝ)+f)/N ∈ Set.Ico 0 1 :=
    ⟨div_nonneg (add_nonneg (Nat.cast_nonneg _) hf.1) pos.le, (div_lt_one pos).mpr (by linarith [hf.2])⟩
  have scale : N*(((Reader.address w : ℝ)+f)/N) = (Reader.address w : ℝ)+f := by field_simp
  refine ⟨phaseWord_of_interval norm _ _ rfl (by rw [scale]; constructor <;> linarith [hf.1,hf.2]), ?_⟩
  change Int.fract (N*_) = f
  rw [scale, add_comm, Int.fract_add_natCast, Int.fract_eq_self.mpr hf]

/-- Full observed transcripts on the two independent wires. -/
def Matches (u v : List Bool) (ps : List Tick) (x y : ℝ) : Prop :=
  phaseWord (u.length+ps.length) x = u ++ ps.map Prod.fst ∧
  phaseWord (v.length+ps.length) y = v ++ ps.map Prod.snd

private theorem separate {w tail : List Bool} {x : ℝ}
    (h : phaseWord (w.length+tail.length) x = w++tail) :
    phaseWord w.length x = w ∧ phaseWord tail.length (2^w.length*x) = tail := by
  rw [phaseWord_append] at h
  exact List.append_inj h (word_length ..)

private theorem tail_bounds {w : List Bool} {z : ℝ} (h : phaseWord w.length z = w) :
    (Reader.address w : ℝ) ≤ 2^w.length*Int.fract z ∧
    2^w.length*Int.fract z < (Reader.address w : ℝ)+1 := by
  have mem := (phaseWord_iff_cell ..).mp h
  have pos : (0:ℝ) < 2^w.length := by positivity
  exact ⟨by simpa [mul_comm] using (div_le_iff₀ pos).mp mem.1,
    by simpa [mul_comm] using (lt_div_iff₀ pos).mp mem.2⟩

theorem scan_sound {u v : List Bool} (depth : u.length = v.length) {ps : List Tick} {x y : ℝ} {b : Bool}
    (seen : Matches u v ps x y) (decided : scan ps = some b) : carry u.length x y = b.toNat := by
  have left := tail_bounds (separate (w := u) (tail := ps.map Prod.fst) (by simpa using seen.1)).2
  have right := tail_bounds (separate (w := v) (tail := ps.map Prod.snd) (by simpa using seen.2)).2
  simp only [List.length_map, ← depth] at left right
  have N : 0 < (2:ℝ)^ps.length := by positivity
  have bounds := scan_bounds ps
  rw [decided] at bounds
  let f := Int.fract ((2:ℝ)^u.length*x)
  let g := Int.fract ((2:ℝ)^u.length*y)
  change _ ≤ _*f ∧ _*f < _ at left
  change _ ≤ _*g ∧ _*g < _ at right
  change (if 1 ≤ f+g then 1 else 0 : ℕ) = b.toNat
  cases b with
  | false =>
    have low : (Reader.address (ps.map Prod.fst) : ℝ) + Reader.address (ps.map Prod.snd) + 2 ≤ 2^ps.length := by
      exact_mod_cast bounds
    have small : (2:ℝ)^ps.length*(f+g) < 2^ps.length*1 := by rw [mul_add]; linarith [left.2,right.2]
    rw [if_neg ((lt_of_mul_lt_mul_left small N.le).not_ge)]; rfl
  | true =>
    have high : (2:ℝ)^ps.length ≤ (Reader.address (ps.map Prod.fst) : ℝ) + Reader.address (ps.map Prod.snd) := by
      exact_mod_cast bounds
    have large : (2:ℝ)^ps.length*1 ≤ 2^ps.length*(f+g) := by rw [mul_add]; linarith [left.1,right.1]
    rw [if_pos ((mul_le_mul_iff_right₀ N).mp large)]; rfl

/-- Insert an arbitrary point of the suffix cell after the initial word. -/
private theorem complete (w tail : List Bool) (f : ℝ) (hf : f ∈ Set.Ico 0 1) :
    ∃ x : ℝ, phaseWord (w.length+tail.length) x = w++tail ∧
      Int.fract (2^w.length*x) = ((Reader.address tail : ℝ)+f)/2^tail.length := by
  let r := ((Reader.address tail : ℝ)+f)/2^tail.length
  have N : (0:ℝ) < 2^tail.length := by positivity
  have bound : (Reader.address tail : ℝ)+1 ≤ 2^tail.length := by exact_mod_cast SquareCarry.address_lt tail
  have hr : r ∈ Set.Ico 0 1 := ⟨div_nonneg (add_nonneg (Nat.cast_nonneg _) hf.1) N.le,
    (div_lt_one N).mpr (by linarith [hf.2])⟩
  let x := ((Reader.address w : ℝ)+r)/2^w.length
  obtain ⟨pre, remainder⟩ := fill (w := w) hr
  refine ⟨x, ?_, remainder⟩
  rw [phaseWord_append, pre]
  have suff : phaseWord tail.length (2^w.length*x) = phaseWord tail.length r := by
    simp only [phaseWord, x, remainder, Int.fract_eq_self.mpr hr]
  rw [suff, (fill (w := tail) hf).1]

/-- With all pairs mixed, lower endpoints witness zero. Taking both suffix
midpoints lands on the included carry diagonal and witnesses one. -/
theorem mixed_completions (u v : List Bool) (depth : u.length = v.length) {ps : List Tick}
    (mixed : scan ps = none) (b : Bool) :
    ∃ x y, Matches u v ps x y ∧ carry u.length x y = b.toNat := by
  let f : ℝ := if b then 1/2 else 0
  have hf : f ∈ Set.Ico 0 1 := by cases b <;> norm_num [f]
  obtain ⟨x,hx,rx⟩ := complete u (ps.map Prod.fst) f hf
  obtain ⟨y,hy,ry⟩ := complete v (ps.map Prod.snd) f hf
  refine ⟨x,y,⟨by simpa using hx,by simpa using hy⟩,?_⟩
  have bounds := scan_bounds ps
  rw [mixed] at bounds
  have edge : (Reader.address (ps.map Prod.fst) : ℝ)+Reader.address (ps.map Prod.snd)+1 = 2^ps.length := by
    exact_mod_cast bounds
  rw [← depth] at ry
  simp only [carry, rx, ry, List.length_map, ← add_div, le_div_iff₀ (by positivity : 0 < (2:ℝ)^ps.length), one_mul]
  cases b <;> simp [f] <;> linarith

private theorem code_of_match {u v : List Bool} {ps x y} (depth : u.length = v.length) (seen : Matches u v ps x y) :
    Reader.address (phaseWord u.length (x+y)) =
      (Reader.address u + Reader.address v + carry u.length x y) % 2^u.length := by
  have hu := (separate (w := u) (tail := ps.map Prod.fst) (by simpa using seen.1)).1
  have hv := (separate (w := v) (tail := ps.map Prod.snd) (by simpa using seen.2)).1
  rw [address_add, hu, depth, hv, ← depth]

/-- The online verdict is both sound and earliest under independent completions.
At positive depth the two possible carry values name distinct output cells modulo a turn. -/
theorem stopping_iff (u v : List Bool) (depth : u.length = v.length) (hd : 1 ≤ u.length) (ps : List Tick) :
    CanCertify (u ++ ps.map Prod.fst) (v ++ ps.map Prod.snd) u.length ↔ (scan ps).isSome := by
  have fromObs {x y : ℝ} (hx : phaseWord (u ++ ps.map Prod.fst).length x = u ++ ps.map Prod.fst)
      (hy : phaseWord (v ++ ps.map Prod.snd).length y = v ++ ps.map Prod.snd) :
      Matches u v ps x y := ⟨by simpa using hx, by simpa using hy⟩
  cases verdict : scan ps with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, iff_false]
    rintro ⟨out,len,sound⟩
    have code (b : Bool) :
        Reader.address out = (Reader.address u + Reader.address v + b.toNat) % 2^u.length := by
      obtain ⟨x,y,seen,hc⟩ := mixed_completions u v depth verdict b
      have answer := sound x y (by simpa using seen.1) (by simpa using seen.2)
      rw [len] at answer
      rw [← answer, code_of_match depth seen, hc]
    have different := (code false).symm.trans (code true)
    simp only [Bool.toNat_false, Bool.toNat_true, Nat.add_zero] at different
    have modEq : 0 ≡ 1 [MOD 2^u.length] := Nat.ModEq.add_left_cancel' _ different
    have big : 1 < 2^u.length := one_lt_pow₀ (by decide) (by omega)
    simp [Nat.ModEq, Nat.mod_eq_of_lt big] at modEq
  | some b =>
    simp only [Option.isSome_some, iff_true]
    obtain ⟨x,hx,_⟩ := complete u (ps.map Prod.fst) 0 (by norm_num)
    obtain ⟨y,hy,_⟩ := complete v (ps.map Prod.snd) 0 (by norm_num)
    have seen : Matches u v ps x y := ⟨by simpa using hx,by simpa using hy⟩
    refine ⟨phaseWord u.length (x+y), word_length .., ?_⟩
    intro x' y' hx' hy'
    have seen' := fromObs hx' hy'
    rw [show (phaseWord u.length (x+y)).length = u.length from word_length ..]
    apply Reader.address_injective_at_length (by simp [phaseWord, word_length])
    rw [code_of_match depth seen, code_of_match depth seen', scan_sound depth seen verdict, scan_sound depth seen' verdict]

/-- Pulses 9 through 15 on the native B and C wires. -/
def bSuffix := [true,true,false,true,false,false,true]
def cSuffix := [false,false,true,false,true,true,true]

open SplicePrecision (bWord cWord)

theorem control_words :
    bWord 15 = NamedRuns.eight true ++ bSuffix ∧
    cWord 15 = List.replicate 8 false ++ cSuffix := by
  obtain ⟨hb,hc⟩ := Prod.mk.inj SplicePrecision.input_addresses.2
  exact ⟨Reader.address_injective_at_length (word_length ..) hb,
    Reader.address_injective_at_length (word_length ..) hc⟩

/-- The first six pairs after depth eight are mixed. The seventh pair is 11. -/
theorem control_stops :
    let ps := after 8 (bWord 15) (cWord 15)
    (∀ t : Fin 7, scan (ps.take t.val) = none) ∧ ps[6]? = some (true,true) ∧ scan ps = some true := by
  rw [control_words.1, control_words.2]
  decide

/-- The installed B and C horizons cover one extra pair together. The reader
is still waiting when those paired readings run out. -/
theorem control_releases :
    Splice.heldRelease true = some (Splice.heldLength true,9) ∧
    Splice.cRelease = some (Splice.cLength,11) ∧
    scan (after 8 (bWord 9) (cWord 11)) = none ∧ ¬CanCertify (bWord 9) (cWord 11) 8 := by
  refine ⟨(Splice.held_release true).1, Splice.outer_piece.1, ?_, SplicePrecision.component_horizons_insufficient⟩
  rw [show bWord 9 = (bWord 15).take 9 from (take_word _ (by decide : 9 ≤ 15) _).symm,
    show cWord 11 = (cWord 15).take 11 from (take_word _ (by decide : 11 ≤ 15) _).symm,
    control_words.1, control_words.2]
  decide

end Landfall.CarryStop
