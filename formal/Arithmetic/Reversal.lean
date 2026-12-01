import Arithmetic.CarryStop

/-! A released piece can be reversed. The receiver at the join gets the two
pulse words alone, or also the record that this piece was reversed. -/
namespace Landfall.Reversal

open Pulse Join

noncomputable def reversePhase (x : ℝ) := Int.fract (-x)

/-- The constructor records the operation with its particular input and output. -/
inductive MadeByReversal : ℝ → ℝ → Prop where
  | reverse (x : ℝ) : MadeByReversal x (reversePhase x)

structure ReversedPair where
  forward : ℝ
  backward : ℝ
  record : MadeByReversal forward backward

noncomputable def reverse (x : ℝ) : ReversedPair := ⟨x, reversePhase x, .reverse x⟩

noncomputable def reverseRelease (release : Option (ℝ × ℕ)) :=
  release.map fun (x, _) => reverse x

theorem reverse_held_release : reverseRelease (Splice.heldRelease true) = some (reverse (9/512)) := by
  rw [Splice.held_release_value]; rfl

private theorem zero_word (k : ℕ) : phaseWord k 0 = List.replicate k false := by
  apply phaseWord_of_interval (by norm_num) _ _ (by simp)
  simp [Rising.zero_address]

/-- Given the record, every zero pulse is certified before either wire is read. -/
theorem recorded_sum {x y : ℝ} (record : MadeByReversal x y) (k : ℕ) :
    phaseWord k (x+y) = List.replicate k false := by
  cases record
  have whole : x + reversePhase x = ((-⌊-x⌋ : ℤ) : ℝ) := by
    simp only [reversePhase, Int.fract, Int.cast_neg]; ring
  rw [whole, ← zero_word, phaseWord, phaseWord, Int.fract_intCast, Int.fract_zero]

noncomputable abbrev native := Registered.nativeLength true
noncomputable abbrev delivered := Splice.heldLength true

theorem native_phase : native = Real.logb 2 (77/76) := by
  change Real.logb 2 (Splice.ratio (LastBit.cutPrefix true)) = _
  rw [show Splice.ratio (LastBit.cutPrefix true) = 77/76 from NamedRuns.named_ratios.2]

private theorem native_range : native ∈ Set.Ioo 0 1 := by
  rw [native_phase]
  exact ⟨Real.logb_pos (by norm_num) (by norm_num), (log_normalized (by norm_num : (77/76:ℝ) ∈ Set.Ico 1 2)).2⟩

/-- Equality with any dyadic grid line would equate a power of the odd integer 77 with an even number. -/
theorem native_off_grid (m a : ℕ) : (2:ℝ)^m*native ≠ a := by
  intro grid
  rw [native_phase] at grid
  have le := powers_le_iff 77 76 (2^m) a (by decide) (by decide)
  have lt := powers_lt_iff 77 76 (2^m) a (by decide) (by decide)
  push_cast at le lt
  have eq := le_antisymm (le.mpr grid.ge) (le_of_not_gt (lt.not.mpr (by linarith)))
  have odd : Odd ((77:ℕ)^(2^m)) := (by decide : Odd (77:ℕ)).pow
  have even := ((by decide : Even (76:ℕ)).pow_of_ne_zero (by positivity : (2:ℕ)^m ≠ 0)).mul_left (2^a)
  exact (Nat.not_even_iff_odd.mpr odd) (eq ▸ even)

private theorem reverse_interior {x : ℝ} (hx : x ∈ Set.Ioo 0 1) : reversePhase x = 1-x := by
  have h := Int.fract_eq_self.mpr ⟨hx.1.le,hx.2⟩
  rw [reversePhase, Int.fract_neg (by rw [h]; exact hx.1.ne'), h]

def complement (w : List Bool) := w.map Bool.not

theorem complement_address (w : List Bool) :
    Reader.address w + Reader.address (complement w) + 1 = 2^w.length := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w b ih =>
    simp only [complement, List.map_append, List.map_cons, List.map_nil, Reader.address_snoc,
      List.length_append, List.length_cons, List.length_nil, Nat.zero_add, pow_succ] at *
    cases b <;> simp <;> omega

/-- Both endpoints of the forward cell are strict at the native phase. Reflection
therefore gives the complementary address at every finite depth. -/
theorem native_complement (m : ℕ) :
    phaseWord m (reversePhase native) = complement (phaseWord m native) := by
  let w := phaseWord m native
  have len : w.length = m := word_length ..
  have norm : native ∈ Set.Ico 0 1 := ⟨native_range.1.le,native_range.2⟩
  have floor : Reader.address w = ⌊2^m*native⌋₊ := by
    change Reader.address (phaseWord m native) = _
    rw [phaseWord_normalized norm]; exact (word_floor norm m).2
  have bounds := (Nat.floor_eq_iff (mul_nonneg (by positivity) norm.1)).mp floor.symm
  have strict := lt_of_le_of_ne bounds.1 (native_off_grid m (Reader.address w)).symm
  have opposite : (Reader.address w : ℝ) + Reader.address (complement w) + 1 = 2^m := by
    exact_mod_cast len ▸ complement_address w
  rw [reverse_interior native_range]
  apply phaseWord_of_interval (by constructor <;> linarith [native_range.1,native_range.2]) m (complement w)
    (by simp [complement,len])
  rw [mul_sub, mul_one]
  constructor <;> linarith [bounds.2]

/-- The attainable sum interval straddles one full turn at every common precision. -/
theorem complementary_interval (w : List Bool) :
    sumInterval w (complement w) = Set.Ico (1-1/2^w.length) (1+1/2^w.length) := by
  have opposite : (Reader.address w : ℝ) + Reader.address (complement w) + 1 = 2^w.length := by
    exact_mod_cast complement_address w
  have len : (complement w).length = w.length := List.length_map ..
  unfold sumInterval lower upper
  rw [len, ← add_div, ← add_div]
  congr 1 <;> field_simp <;> linarith

theorem native_sum_interval (m : ℕ) :
    sumInterval (phaseWord m native) (phaseWord m (reversePhase native)) = Set.Ico (1-1/2^m) (1+1/2^m) := by
  rw [native_complement, complementary_interval, show (phaseWord m native).length = m from word_length ..]

private theorem no_cell (w : List Bool) : ¬CanCertify w (complement w) 8 := by
  rintro ⟨out,len,certified⟩
  have cert (s : ℝ) (hs : s ∈ Set.Ico (1-1/2^w.length) (1+1/2^w.length)) : phaseWord 8 s = out := by
    rw [← len]
    exact (phaseWord_iff_cell ..).mpr ((certifies_iff_cell ..).mp certified
      ⟨s,complementary_interval w ▸ hs,rfl⟩)
  let width := 1/(2:ℝ)^w.length
  have pos : 0 < width := by dsimp [width]; positivity
  have small : width ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
  have atOne := cert 1 ⟨by linarith, by linarith⟩
  have z := zero_word 8
  have zeros : out = List.replicate 8 false := atOne.symm.trans (by simpa [phaseWord] using z)
  let s := 1-width/2
  have atLow := cert s ⟨by dsimp [s]; linarith, by dsimp [s]; linarith⟩
  rw [zeros] at atLow
  have mem := (phaseWord_iff_cell (List.replicate 8 false) s).mp (by simpa using atLow)
  have norm : s ∈ Set.Ico 0 1 := by dsimp [s]; constructor <;> linarith
  have hi := mem.2
  rw [Int.fract_eq_self.mpr norm] at hi
  norm_num [upper, Rising.zero_address, s] at hi
  linarith

/-- The input wires may even be read to different depths. Their separate words
never certify any depth-eight output when independent completions stay eligible. -/
theorem native_never (i j : ℕ) :
    ¬CanCertify (phaseWord i native) (phaseWord j (reversePhase native)) 8 := by
  intro h
  have extended := refine_certificate (CarryStop.phaseWord_prefix (le_max_left i j) _)
    (CarryStop.phaseWord_prefix (le_max_right i j) _) h
  rw [native_complement] at extended
  exact no_cell _ extended

theorem native_waits (d m : ℕ) :
    CarryStop.scan (CarryStop.after d (phaseWord m native) (phaseWord m (reversePhase native))) = none := by
  have mixed (w : List Bool) : CarryStop.scan (w.zip (complement w)) = none := by
    induction w with
    | nil => rfl
    | cons b w ih => cases b <;> simpa [complement, CarryStop.scan] using ih
  rw [native_complement]
  simpa only [CarryStop.after, complement, List.map_drop] using mixed ((phaseWord m native).drop d)

theorem delivered_phases : delivered = 9/512 ∧ reversePhase delivered = 503/512 := by
  have h : delivered = 9/512 := NamedRuns.held_segments true
  exact ⟨h, by rw [h,reverse_interior (by norm_num)]; norm_num⟩

private def forwardNine := NamedRuns.eight true ++ [true]
private def backwardNine := complement (NamedRuns.eight true) ++ [true]

private theorem nine_words :
    phaseWord 9 delivered = forwardNine ∧ phaseWord 9 (reversePhase delivered) = backwardNine ∧
    phaseWord 9 native = forwardNine ∧ phaseWord 9 (reversePhase native) = complement forwardNine := by
  have forward : phaseWord 9 delivered = forwardNine := by
    rw [delivered_phases.1]
    exact phaseWord_of_interval (by norm_num) _ _ rfl (by change (9:ℝ) ≤ _ ∧ _ < 9+1; norm_num)
  have backward : phaseWord 9 (reversePhase delivered) = backwardNine := by
    rw [delivered_phases.2]
    exact phaseWord_of_interval (by norm_num) _ _ rfl (by change (503:ℝ) ≤ _ ∧ _ < 503+1; norm_num)
  have same : phaseWord 9 delivered = phaseWord 9 native := (Splice.held_release true).2.trans (Rising.reference_phase ..)
  exact ⟨forward,backward,same.symm.trans forward, by rw [native_complement, ← same, forward]⟩

private theorem shorten {i j : ℕ} {x y : ℝ} (h : i ≤ j) (eq : phaseWord j x = phaseWord j y) :
    phaseWord i x = phaseWord i y := by
  simpa only [phaseWord,take_word _ h] using congrArg (List.take i) eq

private theorem eight_words (x : ℝ) : phaseWord 8 x = (phaseWord 9 x).take 8 :=
  (take_word _ (by decide : 8 ≤ 9) _).symm

noncomputable def addresses (k : ℕ) (x : ℝ) := (Reader.address (phaseWord k x), Reader.address (phaseWord k (reversePhase x)))

theorem reversal_addresses :
    addresses 8 native = (4,251) ∧ addresses 8 delivered = (4,251) ∧
    addresses 9 native = (9,502) ∧ addresses 9 delivered = (9,503) := by
  obtain ⟨f,b,n,r⟩ := nine_words
  simp only [addresses, eight_words, f,b,n,r]
  decide

theorem ninth_pair :
    CarryStop.after 8 (phaseWord 9 delivered) (phaseWord 9 (reversePhase delivered)) = [(true,true)] ∧
    CarryStop.after 8 (phaseWord 9 native) (phaseWord 9 (reversePhase native)) = [(true,false)] := by
  obtain ⟨f,b,n,r⟩ := nine_words
  rw [f,b,n,r]; decide

theorem delivered_interval :
    sumInterval (phaseWord 9 delivered) (phaseWord 9 (reversePhase delivered)) = Set.Ico (512/512) (514/512) := by
  obtain ⟨f,b,_,_⟩ := nine_words
  rw [f,b]
  change Set.Ico ((9:ℝ)/2^9 + 503/2^9) ((9+1:ℝ)/2^9 + (503+1)/2^9) = _
  norm_num

/-- The included lower endpoint wraps to zero. Independent completions fill
the entire half-open output cell, including its left edge. -/
theorem delivered_wrap :
    Int.fract '' sumInterval (phaseWord 9 delivered) (phaseWord 9 (reversePhase delivered)) =
      cell (List.replicate 8 false) := by
  rw [delivered_interval]
  ext z
  change (∃ s ∈ Set.Ico (512/512:ℝ) (514/512), Int.fract s = z) ↔ _
  simp only [cell, Set.mem_Ico, lower, upper, Rising.zero_address, List.length_replicate, Nat.cast_zero]
  constructor
  · rintro ⟨s,⟨lo,hi⟩,rfl⟩
    have inside : s-1 ∈ Set.Ico 0 1 := by constructor <;> linarith
    rw [← Int.fract_sub_one s, Int.fract_eq_self.mpr inside]
    constructor <;> linarith
  · rintro ⟨lo,hi⟩
    exact ⟨z+1, ⟨by linarith, by linarith⟩, by
      rw [Int.fract_add_one, Int.fract_eq_self.mpr (show z ∈ Set.Ico 0 1 by constructor <;> linarith)]⟩

theorem delivered_certifies_zero :
    Certifies (phaseWord 9 delivered) (phaseWord 9 (reversePhase delivered)) (List.replicate 8 false) :=
  (certifies_iff_cell ..).mpr delivered_wrap.le

/-- The very pulse which first certifies the delivered join also first breaks
agreement between the reversed delivery and the reversed native reference. -/
theorem ninth_pulse (m : ℕ) :
    (CanCertify (phaseWord m delivered) (phaseWord m (reversePhase delivered)) 8 ↔ 9 ≤ m) ∧
    (phaseWord m (reversePhase delivered) = phaseWord m (reversePhase native) ↔ m < 9) := by
  obtain ⟨f,b,n,r⟩ := nine_words
  have forward : phaseWord 8 delivered = phaseWord 8 native := shorten (by decide : 8 ≤ 9) (f.trans n.symm)
  have backward : phaseWord 8 (reversePhase delivered) = phaseWord 8 (reversePhase native) := by
    rw [eight_words, eight_words (reversePhase native), b,r]; decide
  have miss : phaseWord 9 (reversePhase delivered) ≠ phaseWord 9 (reversePhase native) := by rw [b,r]; decide
  constructor <;> constructor
  · intro claim
    by_contra! small
    have extended := refine_certificate (CarryStop.phaseWord_prefix (by omega : m ≤ 8) _)
      (CarryStop.phaseWord_prefix (by omega : m ≤ 8) _) claim
    rw [forward, backward] at extended
    exact native_never 8 8 extended
  · intro large
    exact refine_certificate (CarryStop.phaseWord_prefix large _) (CarryStop.phaseWord_prefix large _)
      ⟨_, by simp, delivered_certifies_zero⟩
  · intro eq
    by_contra! large
    exact miss (shorten large eq)
  · exact fun small => shorten (by omega : m ≤ 8) backward

end Landfall.Reversal
