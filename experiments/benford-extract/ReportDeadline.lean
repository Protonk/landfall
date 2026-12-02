import RefinedTravel

/-! The peg obtained by doubling the actual issue, and two open-loop pulse deadlines. -/
namespace Landfall.ReportDeadline

open AfterRelease Rendezvous RefinedTravel Pulse
local notation "L" => Real.logb 2

def doubledPower (issued : ℚ) := issued * issued
def sqrtRatio (v : ℚ) : ℚ := (v.num.natAbs.sqrt : ℚ) / v.den.sqrt
/-- Recover the scale-one power for the square-carry reader from the scale-four peg. -/
def pegRatio (issued : ℚ) := sqrtRatio (sqrtRatio (doubledPower issued))

theorem measured_peg :
    doubledPower (oldEnd/C0) = 81/16 ∧ pegRatio (oldEnd/C0) = 3/2 ∧
    (pegRatio (oldEnd/C0))^4 = doubledPower (oldEnd/C0) ∧
    doubledPower (oldEnd/C0) = peg retained := by decide +kernel

theorem double_issue : d0+d0 = outer := by rw [d0,measured_legs.1]; ring

noncomputable def gross (P : Finset ℝ) := d0+right P
noncomputable abbrev gap := d1-d0

theorem gap_bounds {P : Finset ℝ} (hp : (3/2 : ℝ) ∈ P) :
    0 ≤ outer-gross P ∧ outer-gross P ≤ gap := by
  obtain ⟨lo,hi,_⟩ := midpoint_stability hp
  unfold gross
  constructor <;> linarith [required_by_partition hp]

theorem gap_short : gap < 1/2 := by
  linarith [displacement_cells.1.1,displacement_cells.2.1.2]

theorem coarse_arrival : gross coarse = outer := by
  have h := required_by_partition (P := coarse) (Finset.mem_singleton_self _)
  rw [show B coarse (5/4) = d0 from coarse_midpoint] at h
  unfold gross
  linarith

theorem inserted_arrival : gross inserted = outer-gap := by
  have h := required_by_partition (P := inserted) (by simp [inserted,partialGrid,coarse])
  rw [show B inserted (5/4) = d1 from at_vertex (by constructor <;> norm_num)
    (Finset.mem_insert_self ..)] at h
  unfold gross
  linarith

/-- Three integer comparisons, with all logarithms confined to their interpretation. -/
theorem deadline_bounds :
    71/128 < outer-gap ∧ outer < 75/128 ∧ 1/64 < gap := by
  have curve : L (54/25) = 2*(outer-gap) := by
    rw [show (54/25:ℝ) = (3/2)^3 / (5/4)^2 by norm_num,Real.logb_div (by norm_num) (by norm_num),
      Real.logb_pow,Real.logb_pow,measured_legs.1]
    unfold gap d0 d1
    norm_num
    ring
  have lower := (powers_lt_iff 54 25 64 71 (by decide) (by decide)).1 (by decide +kernel)
  have upper := (powers_le_iff 3 2 128 75 (by decide) (by decide)).not.mp (by decide +kernel)
  have width := (powers_lt_iff 25 24 32 1 (by decide) (by decide)).1 (by decide +kernel)
  norm_num at lower upper width
  have balance := refined_balance.1
  have root := double_issue
  rw [measured_legs.1] at root
  exact ⟨by linarith,by linarith [measured_legs.1],by linarith⟩

abbrev five := [true,false,false,true,false]

private theorem five_cell {x : ℝ} (lo : 18/32 ≤ x) (hi : x < 19/32) : phaseWord 5 x = five := by
  apply phaseWord_of_interval (z := x) (by constructor <;> linarith) 5 five rfl
  change (18:ℝ) ≤ 2^5*x ∧ 2^5*x < 18+1
  constructor <;> linarith

theorem open_loop_five {P : Finset ℝ} (hp : (3/2:ℝ) ∈ P) :
    phaseWord 5 (gross P+1/128) = five ∧ phaseWord 5 outer = five ∧
    (0:ℝ) < 1/128 ∧ 1/128 < gap := by
  obtain ⟨glo,ghi⟩ := gap_bounds hp
  obtain ⟨lo,hi,width⟩ := deadline_bounds
  exact ⟨five_cell (by linarith) (by linarith),five_cell (by linarith) (by linarith),
    by norm_num,by linarith⟩

theorem coarse_overshoot : outer < gross coarse + 1/128 := by rw [coarse_arrival]; linarith

theorem open_loop_misses_contact :
    ((gross coarse+1/128 : ℝ) : Wheel) ≠ (outer : Wheel) := by
  have t : outer ∈ Set.Ico 0 (0+1) := by
    constructor <;> linarith [deadline_bounds.1,deadline_bounds.2.1,deadline_bounds.2.2]
  have a : gross coarse+1/128 ∈ Set.Ico 0 (0+1) := by
    rw [coarse_arrival]
    constructor <;> linarith [t.1,deadline_bounds.2.1]
  exact fun eq => coarse_overshoot.ne' ((AddCircle.coe_eq_coe_iff_of_mem_Ico a t).1 eq)

/-- This argument allows any common translation, including arbitrarily many turns. -/
theorem six_separate (u : ℝ) :
    phaseWord 6 (gross coarse+u) ≠ phaseWord 6 (gross inserted+u) := by
  intro same
  let a := gross coarse+u
  let b := gross inserted+u
  let w := phaseWord 6 a
  have len : w.length = 6 := word_length ..
  have ha : Int.fract a ∈ Join.cell w := (Join.phaseWord_iff_cell ..).1 (by rw [len])
  have hb : Int.fract b ∈ Join.cell w := (Join.phaseWord_iff_cell ..).1 (by rw [len]; exact same.symm)
  have width : Join.upper w - Join.lower w = 1/64 := by
    unfold Join.upper Join.lower
    rw [len]
    ring
  have diff : a-b = gap := by dsimp [a,b]; rw [coarse_arrival,inserted_arrival]; ring
  have short : -(1/64) < Int.fract a-Int.fract b ∧ Int.fract a-Int.fract b < 1/64 := by
    constructor <;> linarith [ha.1,ha.2,hb.1,hb.2]
  have sameClass : ((Int.fract a-Int.fract b : ℝ) : Wheel) = (gap : Wheel) := by
    rw [← diff]
    simp
  have central : Int.fract a-Int.fract b ∈ Set.Ico (-(1/2)) (-(1/2)+1) := by
    constructor <;> linarith [short.1,short.2]
  have actual : gap ∈ Set.Ico (-(1/2)) (-(1/2)+1) := by
    constructor <;> linarith [gap_short,deadline_bounds.2.2]
  have eq := (AddCircle.coe_eq_coe_iff_of_mem_Ico central actual).1 sameClass
  linarith [short.2,deadline_bounds.2.2]

theorem no_open_loop_six (u : ℝ) (w : List Bool) :
    ¬ ∀ P : Finset ℝ, (3/2:ℝ) ∈ P → phaseWord 6 (gross P+u) = w := by
  intro hit
  exact six_separate u ((hit coarse (Finset.mem_singleton_self _)).trans
    (hit inserted (by simp [inserted,partialGrid,coarse])).symm)

theorem before_correction_misses : phaseWord 6 (gross inserted) ≠ phaseWord 6 outer := by
  simpa [coarse_arrival] using (six_separate 0).symm

theorem boundary_from_below {r : ℝ} (pos : 0<r) (small : r<1/2) :
    phaseWord 1 (1/2-r) = [false] ∧ phaseWord 1 (1/2) = [true] := by
  constructor
  · apply phaseWord_of_interval (z := 1/2-r) (by constructor <;> linarith) 1 [false] rfl
    norm_num [Reader.address,Bool.toNat]
    constructor <;> linarith
  · apply phaseWord_of_interval (z := (1/2:ℝ)) (by constructor <;> norm_num) 1 [true] rfl
    norm_num [Reader.address,Bool.toNat]

end Landfall.ReportDeadline
