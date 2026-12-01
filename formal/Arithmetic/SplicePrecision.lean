import Arithmetic.Join
import Arithmetic.Splice

/-! The receiver at the join gets the two native words. Their independent real
completions are all eligible. The exact-ratio control in 'Splice' has more input. -/
namespace Landfall.SplicePrecision

open Pulse Splice Join
open LastBit (cutPrefix)
open NamedRuns (eight)

noncomputable abbrev bWord (k : ℕ) := reference k (cutPrefix true)
noncomputable abbrev cWord (k : ℕ) := reference k cPrefix

/-- Fixed-length binary words used to certify the two native 15-pulse observations. -/
private def digits (length address : ℕ) := (List.range length).reverse.map address.testBit

private theorem fifteen_words : bWord 15 = digits 15 617 ∧ cWord 15 = digits 15 23 := by
  constructor
  · change word squareStep 15 (ratio (cutPrefix true)) = _
    rw [show ratio (cutPrefix true) = 77/76 from NamedRuns.named_ratios.2]
    exact square_word_of_powers 77 76 (by decide) (by decide) (by decide) _ _ (by decide)
      (by decide +kernel) (by decide +kernel)
  · change word squareStep 15 (ratio cPrefix) = _
    rw [c_input.2]
    exact square_word_of_powers 2049 2048 (by decide) (by decide) (by decide) _ _ (by decide)
      (by decide +kernel) (by decide +kernel)

theorem input_addresses :
    (Reader.address (bWord 14), Reader.address (cWord 14)) = (308,11) ∧
    (Reader.address (bWord 15), Reader.address (cWord 15)) = (617,23) := by
  have prefix14 (p : List Bool) : reference 14 p = (reference 15 p).take 14 :=
    (take_word _ (by decide : 14 ≤ 15) _).symm
  rw [show bWord 14 = (bWord 15).take 14 from prefix14 _, show cWord 14 = (cWord 15).take 14 from prefix14 _,
    fifteen_words.1, fifteen_words.2]
  decide

theorem input_intervals :
    sumInterval (bWord 14) (cWord 14) = Set.Ico (319/2^14) (321/2^14) ∧
    sumInterval (bWord 15) (cWord 15) = Set.Ico (640/2^15) (642/2^15) := by
  have len (k : ℕ) (p : List Bool) : (reference k p).length = k := word_length ..
  have ⟨b14,c14⟩ := Prod.mk.inj input_addresses.1
  have ⟨b15,c15⟩ := Prod.mk.inj input_addresses.2
  norm_num [sumInterval, lower, upper, b14, c14, b15, c15, bWord, cWord, len]

/-- The two 14-bit observations admit both sides of 320/2^14. Each witness
is realized by completions of the very same observed pair. -/
theorem fourteen_ambiguous : ¬CanCertify (bWord 14) (cWord 14) 8 := by
  rintro ⟨out,len,claims⟩
  have atSum (s : ℝ) (mem : s ∈ Set.Ico (319/2^14:ℝ) (321/2^14)) : phaseWord 8 s = out := by
    rw [← len]
    apply (phaseWord_iff_cell ..).mpr
    exact (certifies_iff_cell ..).mp claims ⟨s, input_intervals.1.symm ▸ mem, rfl⟩
  have low : phaseWord 8 (319/2^14) = eight true :=
    phaseWord_of_interval (by norm_num) _ _ rfl (by change (4:ℝ) ≤ _ ∧ _ < 4+1; norm_num)
  have edge : phaseWord 8 (320/2^14) = eight false :=
    phaseWord_of_interval (by norm_num) _ _ rfl (by change (5:ℝ) ≤ _ ∧ _ < 5+1; norm_num)
  have eq := (low.symm.trans (atSum _ (by norm_num))).trans ((atSum _ (by norm_num)).symm.trans edge)
  exact (by decide : eight true ≠ eight false) eq

/-- At fifteen the attainable lower endpoint equals 5/256. Equality belongs
to cell five and even the excluded upper endpoint is below 6/256. -/
theorem fifteen_certifies : Certifies (bWord 15) (cWord 15) (eight false) := by
  apply (certifies_iff_cell ..).mpr
  rintro _ ⟨s,hs,rfl⟩
  rw [input_intervals.2] at hs
  obtain ⟨lo,hi⟩ := hs
  rw [Int.fract_eq_self.mpr (show s ∈ Set.Ico 0 1 by constructor <;> linarith)]
  change (5:ℝ)/2^8 ≤ s ∧ s < (5+1)/2^8
  constructor <;> linarith

private theorem reference_prefix (p : List Bool) {a b : ℕ} (h : a ≤ b) : (reference a p).IsPrefix (reference b p) := by
  simpa only [reference, take_word _ h] using List.take_prefix a (reference b p)

/-- An iff for every common precision, with an existential over all proposed
eight-pulse words. The two independent native observations are the only input. -/
theorem first_common_precision (m : ℕ) : CanCertify (bWord m) (cWord m) 8 ↔ 15 ≤ m := by
  constructor
  · intro claim
    by_contra! small
    exact fourteen_ambiguous (refine_certificate (reference_prefix _ (by omega : m ≤ 14))
      (reference_prefix _ (by omega : m ≤ 14)) claim)
  · intro large
    exact refine_certificate (reference_prefix _ large) (reference_prefix _ large) ⟨eight false, rfl, fifteen_certifies⟩

theorem component_horizons_insufficient : ¬CanCertify (bWord 9) (cWord 11) 8 :=
  fun claim => fourteen_ambiguous (refine_certificate (reference_prefix _ (by decide : 9 ≤ 14))
    (reference_prefix _ (by decide : 11 ≤ 14)) claim)

/-- On B+C the actual native remainders contribute a carry at depth eight.
The remainders of the two delivered lengths contribute zero. -/
theorem carries_at_join :
    carry 8 (Registered.nativeLength true) (Real.logb 2 (ratio cPrefix)) = 1 ∧
    carry 8 (heldLength true) cLength = 0 := by
  have ⟨named,extra⟩ := component_addresses true
  have b := (Prod.mk.inj named).1
  have c := (Prod.mk.inj extra).1
  have hb : phaseWord 8 (Registered.nativeLength true) = reference 8 (cutPrefix true) :=
    (Rising.reference_phase 8 (cutPrefix true)).symm
  have hc : phaseWord 8 (Real.logb 2 (ratio cPrefix)) = reference 8 cPrefix := by
    rw [reference_log, ratio_at_marks]; rfl
  have native := address_add 8 (Registered.nativeLength true) (Real.logb 2 (ratio cPrefix))
  rw [← product_phase, product_phaseWord, product_eight, hb, hc, b, c] at native
  have delivered := address_add 8 (heldLength true) cLength
  rw [add_comm (heldLength true), ← joinedLength, delivered_eight, (Prod.mk.inj named).2,
    (Prod.mk.inj extra).2] at delivered
  constructor
  · unfold carry at native ⊢
    split <;> rename_i h <;> simp [h] at native ⊢
    exact False.elim ((by decide : Reader.address (eight false) ≠ 4) native)
  · unfold carry at delivered ⊢
    split <;> rename_i h <;> simp [h] at delivered ⊢
    exact False.elim ((by decide : Reader.address (eight true) ≠ 5) delivered)

end Landfall.SplicePrecision
