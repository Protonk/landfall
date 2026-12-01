import Arithmetic.RatioRecord
import Arithmetic.Join

/-! Reuse of lengths from separate executions of 11 and 01. The budget is experimental. -/
namespace Landfall.ReleaseReuse

open Pulse (phaseWord reference)
open DepartureMass (latest gate)
open Registered (gridPhase)

noncomputable abbrev x : ℝ := Real.logb 2 (7/6)
noncomputable abbrev y : ℝ := Real.logb 2 (5/4)

/-- One installed pair of deliveries must work for every later choice of counts in the budget. -/
def Reuse (L k : ℕ) (a b : ℝ) : Prop :=
  ∀ m n : ℕ, 1 ≤ m+n → m+n ≤ L →
    phaseWord k (m*a+n*b) = phaseWord k (m*x+n*y)

theorem native_sum (m n : ℕ) :
    m*x+n*y = Real.logb 2 (((7/6 : ℚ)^m * (5/4)^n : ℚ) : ℝ) := by
  push_cast
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow]

private def nativeTwo (m n : ℕ) :=
  Pulse.word Pulse.squareStep 2 ((7/6 : ℚ)^m * (5/4)^n)

private theorem native_two (m n : ℕ) (small : m+n ≤ 3) :
    phaseWord 2 (m*x+n*y) = nativeTwo m n := by
  rw [native_sum]
  apply (RatioRecord.read_ratio ..).symm
  constructor
  · exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))
  · calc
      _ ≤ (5/4 : ℚ)^m * (5/4)^n :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) m) (by positivity)
      _ = (5/4 : ℚ)^(m+n) := (pow_add ..).symm
      _ ≤ (5/4 : ℚ)^3 := pow_le_pow_right₀ (by norm_num) small
      _ < _ := by norm_num

/-- At each total, list the two-pulse addresses in increasing order of the number of 01 runs. -/
theorem native_rows :
    let row := fun t : ℕ => (List.range (t+1)).map fun n =>
      Reader.address (phaseWord 2 (((t-n : ℕ) : ℝ)*x+n*y))
    (row 1, row 2, row 3) = ([0,1], [1,2,2], [2,3,3,3]) := by
  have compute (t : ℕ) (ht : t ≤ 3) :
      ((List.range (t+1)).map fun n => Reader.address (phaseWord 2 (((t-n : ℕ) : ℝ)*x+n*y))) =
        (List.range (t+1)).map fun n => Reader.address (nativeTwo (t-n) n) := by
    apply List.map_congr_left
    intro n hn
    have := List.mem_range.mp hn
    rw [native_two _ _ (by omega)]
  dsimp only
  rw [compute 1 (by decide), compute 2 (by decide), compute 3 (by decide)]
  decide +kernel

/-- Address of a sum of two dyadic deliveries, including wrap modulo one. -/
private theorem grid_address (p i j m n : ℕ) :
    Reader.address (phaseWord 2 (m*((i:ℝ)/2^p)+n*((j:ℝ)/2^p))) =
      (4*(m*i+n*j)/2^p)%4 := by
  have eq := Registered.address_mod 2 (m*((i:ℝ)/2^p)+n*((j:ℝ)/2^p))
  have scale : (2:ℝ)^2 * (m*((i:ℝ)/2^p)+n*((j:ℝ)/2^p)) =
      ((4*(m*i+n*j) : ℕ) : ℝ) / ((2^p : ℕ) : ℝ) := by push_cast; ring
  rw [scale, Int.floor_div_natCast, Int.floor_natCast] at eq
  exact_mod_cast eq

private theorem grid_agrees_iff (p i j m n : ℕ) (small : m+n ≤ 3) :
    phaseWord 2 (m*((i:ℝ)/2^p)+n*((j:ℝ)/2^p)) = phaseWord 2 (m*x+n*y) ↔
      (4*(m*i+n*j)/2^p)%4 = Reader.address (nativeTwo m n) := by
  rw [native_two m n small, ← grid_address]
  exact ⟨congrArg _, Reader.address_injective_at_length (by simp [phaseWord, nativeTwo, Pulse.word_length])⟩

private abbrev GridTest (L p i j : ℕ) :=
  ∀ m n : Fin (L+1), 1 ≤ m.val+n.val → m.val+n.val ≤ L →
    (4*(m.val*i+n.val*j)/2^p)%4 = Reader.address (nativeTwo m n)

private theorem grid_test (L p : ℕ) (i j : Fin (2^p)) (small : L ≤ 3) :
    Reuse L 2 (gridPhase p i) (gridPhase p j) ↔ GridTest L p i j := by
  constructor
  · intro fit m n pos bound
    exact (grid_agrees_iff p i j m n (bound.trans small)).1 (fit m n pos bound)
  · intro test m n pos bound
    exact (grid_agrees_iff p i j m n (bound.trans small)).2
      (test ⟨m, by omega⟩ ⟨n, by omega⟩ pos bound)

theorem pair_grid (i j : Fin (2^4)) :
    Reuse 2 2 (gridPhase 4 i) (gridPhase 4 j) ↔ i.val = 3 ∧ j.val = 5 := by
  rw [grid_test _ _ _ _ (by decide)]
  revert i j
  decide +kernel

theorem triple_grid (i j : Fin (2^5)) :
    Reuse 3 2 (gridPhase 5 i) (gridPhase 5 j) ↔ i.val = 7 ∧ j.val = 10 := by
  rw [grid_test _ _ _ _ (by decide)]
  revert i j
  decide +kernel

theorem pair_reuse : Reuse 2 2 (3/16) (5/16) := by
  convert (pair_grid 3 5).2 (by decide) using 1 <;> norm_num [gridPhase, Fin.val_ofNat]

theorem triple_reuse : Reuse 3 2 (7/32) (10/32) := by
  convert (triple_grid 7 10).2 (by decide) using 1 <;> norm_num [gridPhase, Fin.val_ofNat]

def FitsGrid (L p : ℕ) := ∃ i j : Fin (2^p), Reuse L 2 (gridPhase p i) (gridPhase p j)

private theorem finer_grid {L p q : ℕ} (h : p ≤ q) (fit : FitsGrid L p) : FitsGrid L q := by
  obtain ⟨i,j,ok⟩ := fit
  obtain ⟨i',hi⟩ := Registered.lift_gridPhase h i
  obtain ⟨j',hj⟩ := Registered.lift_gridPhase h j
  exact ⟨i', j', hi ▸ hj ▸ ok⟩

theorem least_pair_precision : IsLeast {p | FitsGrid 2 p} 4 := by
  refine ⟨⟨3, 5, (pair_grid 3 5).2 (by decide)⟩, ?_⟩
  intro p hp
  by_contra! h
  obtain ⟨i,j,fit⟩ := finer_grid (show p ≤ 3 by omega) hp
  have exhausted : ∀ i j : Fin (2^3), ¬ GridTest 2 3 i j := by decide +kernel
  exact exhausted i j ((grid_test 2 3 i j (by decide)).1 fit)

theorem least_triple_precision : IsLeast {p | FitsGrid 3 p} 5 := by
  refine ⟨⟨7, 10, (triple_grid 7 10).2 (by decide)⟩, ?_⟩
  intro p hp
  by_contra! h
  obtain ⟨i,j,fit⟩ := finer_grid (show p ≤ 4 by omega) hp
  have exhausted : ∀ i j : Fin (2^4), ¬ GridTest 3 4 i j := by decide +kernel
  exact exhausted i j ((grid_test 3 4 i j (by decide)).1 fit)

/-- Install the two desired lengths before the run. At layer one the affine increment is 1/4. -/
noncomputable def install (a b : ℝ) : Reader.Charge Bool := fun layer saved incoming =>
  if layer = 1 ∧ incoming then (if saved then a else b) - 1/4 else 0

private theorem segment_installed (a b : ℝ) (first : Bool) :
    Pulse.segment latest (install a b) [first] = if first then a else b := by
  rw [Pulse.segment_charge]
  cases first <;> norm_num [install, LastBit.spacing, Pulse.state, latest, Reader.stateAfter]

theorem installed_release (a b : ℝ) (first : Bool) :
    Release.run latest gate (install a b) [first,true] = some ((if first then a else b), 2) := by
  have live : Release.Live latest gate [first] := Release.live_at_layer latest _ _ 1 (by simp)
  have arm : gate [first].length (Pulse.state latest [first]) = some 2 := rfl
  simpa only [List.cons_append, List.nil_append, segment_installed] using
    (Release.armed_release (install a b) live arm).1

theorem sound_of_reuse {L : ℕ} {a b : ℝ} (one : 1 ≤ L) (fit : Reuse L 2 a b) :
    Release.Sound latest gate (fun _ => True) (install a b) := by
  apply DepartureMass.gate_sound_of_singletons
  intro first
  rw [Pulse.Agrees, segment_installed, DepartureMass.reference_two]
  cases first
  · simpa using ((fit 0 1 (by decide) one).trans (native_two 0 1 (by decide))).trans
      (by decide +kernel : nativeTwo 0 1 = [false,true])
  · simpa using ((fit 1 0 (by decide) one).trans (native_two 1 0 (by decide))).trans
      (by decide +kernel : nativeTwo 1 0 = [false,false])

theorem pair_installation :
    Release.Sound latest gate (fun _ => True) (install (3/16) (5/16)) ∧
    ∀ first, Release.run latest gate (install (3/16) (5/16)) [first,true] =
      some ((if first then 3/16 else 5/16), 2) :=
  ⟨sound_of_reuse (by decide) pair_reuse, installed_release _ _⟩

theorem triple_installation :
    Release.Sound latest gate (fun _ => True) (install (7/32) (10/32)) ∧
    ∀ first, Release.run latest gate (install (7/32) (10/32)) [first,true] =
      some ((if first then 7/32 else 10/32), 2) :=
  ⟨sound_of_reuse (by decide) triple_reuse, installed_release _ _⟩

theorem repair_charges :
    (install (3/16) (5/16) 1 true true, install (3/16) (5/16) 1 false true) = (-1/16, 1/16) ∧
    (install (7/32) (10/32) 1 true true, install (7/32) (10/32) 1 false true) = (-1/32, 1/16) := by
  norm_num [install]

/-- Extract lengths from separate runs. The result carries only the sum. -/
noncomputable def sumReleases : List (Option (ℝ × ℕ)) → Option ℝ
  | [] => some 0
  | piece :: rest => do
    let (length, _) ← piece
    return length + (← sumReleases rest)

private theorem sum_supplied (rs : List (ℝ × ℕ)) :
    sumReleases (rs.map some) = some ((rs.map Prod.fst).sum) := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [sumReleases, ih]

theorem sum_runs (a b : ℝ) (m n : ℕ) :
    let run := Release.run latest gate (install a b)
    sumReleases (List.replicate m (run [true,true]) ++ List.replicate n (run [false,true])) =
      some (m*a+n*b) := by
  dsimp only
  rw [installed_release, installed_release]
  have h := sum_supplied (List.replicate m (a,2) ++ List.replicate n (b,2))
  simp only [List.map_append, List.map_replicate, List.sum_append, List.sum_replicate, nsmul_eq_mul] at h
  exact h

theorem power_certificates :
    2*16^2 < 25^2 ∧ 25^4 < 8*16^4 ∧ 8*144^4 < 245^4 := by decide +kernel

theorem native_products : 2*y = Real.logb 2 (25/16) ∧ 2*x+y = Real.logb 2 (245/144) := by
  constructor
  · convert native_sum 0 2 using 1 <;> norm_num
  · convert native_sum 2 1 using 1 <;> norm_num

theorem original_splice :
    let piece := Release.run latest gate DepartureMass.charge [false,true]
    Splice.splice piece piece = some (3/4) ∧
    phaseWord 2 (3/4) = [true,true] ∧ phaseWord 2 (2*y) = [true,false] := by
  dsimp only
  rw [(DepartureMass.measured_release false).1]
  refine ⟨?_, ?_, ?_⟩
  · change some ((3/8:ℝ)+3/8) = some (3/4)
    norm_num
  · norm_num [phaseWord, Int.fract, Pulse.word, Pulse.doubleStep]
  · simpa using (native_two 0 2 (by decide)).trans (by decide +kernel : nativeTwo 0 2 = [true,false])

theorem original_pairs (m n : ℕ) (pos : 1 ≤ m+n) (bound : m+n ≤ 2) :
    phaseWord 2 (m*(1/8)+n*(3/8)) = phaseWord 2 (m*x+n*y) ↔ n ≠ 2 := by
  have table : ∀ i j : Fin 3, 1 ≤ i.val+j.val → i.val+j.val ≤ 2 →
      ((4*(i.val*1+j.val*3)/2^3)%4 = Reader.address (nativeTwo i j) ↔ j.val ≠ 2) := by decide +kernel
  simpa only [show (2:ℝ)^3 = 8 by norm_num, Nat.cast_one, Nat.cast_ofNat] using
    (grid_agrees_iff 3 1 3 m n (by omega)).trans (table ⟨m, by omega⟩ ⟨n, by omega⟩ pos bound)

theorem pair_fails_three :
    phaseWord 2 (11/16) = [true,false] ∧ phaseWord 2 (2*x+y) = [true,true] ∧
    ¬ Reuse 3 2 (3/16) (5/16) := by
  have delivered : phaseWord 2 (11/16) = [true,false] := by
    norm_num [phaseWord, Int.fract, Pulse.word, Pulse.doubleStep]
  have native : phaseWord 2 (2*x+y) = [true,true] := by
    simpa using (native_two 2 1 (by decide)).trans (by decide +kernel : nativeTwo 2 1 = [true,true])
  refine ⟨delivered, native, fun fit => ?_⟩
  have h := fit 2 1 (by decide) (by decide)
  norm_num [delivered, native] at h

theorem equal_pair_witnesses :
    phaseWord 2 (1/4) = [false,true] ∧ phaseWord 2 (1/4+1/4) = [true,false] ∧
    phaseWord 2 (3/8) = [false,true] ∧ phaseWord 2 (3/8+3/8) = [true,true] := by
  norm_num [phaseWord, Int.fract, Pulse.word, Pulse.doubleStep]

theorem words_do_not_certify : ¬ Join.CanCertify [false,true] [false,true] 2 := by
  rintro ⟨out, length, cert⟩
  obtain ⟨u, low, v, high⟩ := equal_pair_witnesses
  have a := cert (1/4) (1/4) u u
  have b := cert (3/8) (3/8) v v
  rw [length, low] at a
  rw [length, high] at b
  simp [← a] at b

theorem exact_real_table :
    Release.Sound latest gate (fun _ => True) (install x y) ∧ ∀ L k, Reuse L k x y := by
  have fit (L k : ℕ) : Reuse L k x y := fun _ _ _ _ => rfl
  exact ⟨sound_of_reuse (by decide) (fit 1 2), fit⟩

end Landfall.ReleaseReuse
