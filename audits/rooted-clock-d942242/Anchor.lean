import Arithmetic.Partition

namespace Landfall.InternalAnchor

theorem forced_left (t : Table) (c : Charges) (τ : ℝ)
    (fit : Fits t c.score τ) (saturation : discrepancy t = 4 * τ) :
    c.score false false = t false false + τ := by
  have a := abs_le.mp (fit false false)
  have b := abs_le.mp (fit true false)
  have e := abs_le.mp (fit false true)
  have f := abs_le.mp (fit true true)
  dsimp [Charges.score, discrepancy] at *
  linarith

theorem pinned_cell_bound (t : Table) (c : Charges) (τ : ℝ)
    (fit : Fits t c.score τ) (pin : c.score false false = t false false) :
    discrepancy t ≤ 3 * τ := by
  have b := abs_le.mp (fit true false)
  have e := abs_le.mp (fit false true)
  have f := abs_le.mp (fit true true)
  dsimp [Charges.score, discrepancy] at *
  linarith

noncomputable def linearCharges (A B : ℝ) : Charges :=
  ⟨fun u => if u then (A+B)/2 else A, fun v => if v then (B-A)/2 else 0⟩

theorem pinned_fit (t : Table) (same_midpoint : t true false = t false true)
    (τ a b : ℝ) (ha : 0 ≤ a ∧ a ≤ τ) (hb : 0 ≤ b ∧ b ≤ τ)
    (pos : 0 ≤ discrepancy t) (bound : discrepancy t ≤ 2*τ + a+b) :
    let c := linearCharges (t false false + a) (t true true + b)
    Fits t c.score τ ∧ c.score false false = t false false + a ∧
    c.score true true = t true true + b := by
  dsimp only
  constructor
  · intro u v
    cases u <;> cases v <;> rw [abs_le] <;>
      simp only [Charges.score, linearCharges, if_false, if_true, Bool.false_eq_true] <;>
      unfold discrepancy at * <;> constructor <;> linarith
  · exact ⟨by simp [Charges.score, linearCharges], by simp [Charges.score, linearCharges]; ring⟩

noncomputable def halfProbes : Probes := ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num⟩

theorem midpoint_targets (a b : ℝ) :
    halfProbes.target a b true false = halfProbes.target a b false true := by
  simp [Probes.target, Probes.sample, halfProbes]

theorem half_factor (r : ℝ) (hr : 0 < r) :
    halfProbes.factor (r-1) = (1+r)^2/(4*r) := by
  change 1+(1/2 : ℝ)*(1/2)*((r-1)^2/(1+(1/2+1/2)*(r-1))) = _
  rw [show 1+(1/2+1/2)*(r-1) = r by ring]
  field_simp [hr.ne']
  ring

theorem outer_inner_certificates :
    ((1+(5/4 : ℝ))^2/(4*(5/4))) = 81/80 ∧
    ((1+(32/25 : ℝ))^2/(4*(32/25))) = 3249/3200 ∧
    (3249/3200 : ℝ)^3 < (81/80 : ℝ)^4 ∧ (5/4 : ℝ)^3 < 2 := by norm_num


theorem forced_cell_left (p : Probes) (a b : ℝ) (ha : 0 < a) (hab : a < b) (c : Charges)
    (fit : Fits (p.target a b) c.score (p.loss (b/a-1))) :
    c.score false false = correction a + p.loss (b/a-1) ∧ 0 < p.loss (b/a-1) := by
  have D : discrepancy (p.target a b) = 4 * p.loss (b/a-1) := by
    rw [p.discrepancy_target ha hab.le]
    unfold Probes.loss
    ring
  have got := forced_left _ c _ fit D
  have pos := p.discrepancy_pos ha hab
  exact ⟨by simpa [Probes.target, Probes.sample] using got, by linarith only [pos, D]⟩

noncomputable def tau := Real.logb 2 (81/80) / 3

private theorem D_eq (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    discrepancy (halfProbes.target a b) = Real.logb 2 ((1+b/a)^2/(4*(b/a))) := by
  rw [Probes.discrepancy_target _ ha hab, half_factor _ (div_pos (ha.trans_le hab) ha)]

def WithEnds (a b τ l r : ℝ) : Prop := ∃ c : Charges,
  Fits (halfProbes.target a b) c.score τ ∧
  c.score false false = correction a + l ∧ c.score true true = correction b + r

theorem three_cell_competitor :
    WithEnds 1 (5/4) tau 0 tau ∧
    WithEnds (5/4) (8/5) tau tau tau ∧
    WithEnds (8/5) 2 tau tau 0 := by
  have tpos : 0 < tau := div_pos (Real.logb_pos (by norm_num) (by norm_num)) (by norm_num)
  have mid_bound : Real.logb 2 (3249/3200) ≤ 4*tau := by
    have lt := Real.logb_lt_logb (by norm_num : (1:ℝ)<2)
      (by positivity : 0 < (3249/3200 : ℝ)^3) outer_inner_certificates.2.2.1
    rw [Real.logb_pow, Real.logb_pow] at lt
    unfold tau
    push_cast at lt
    linarith
  have report (a b l r : ℝ) (ha : 0 < a) (hab : a < b)
      (hl : 0 ≤ l ∧ l ≤ tau) (hr : 0 ≤ r ∧ r ≤ tau)
      (bound : discrepancy (halfProbes.target a b) ≤ 2*tau+l+r) : WithEnds a b tau l r := by
    have ls : halfProbes.target a b false false = correction a := by simp [Probes.target, Probes.sample]
    have rs : halfProbes.target a b true true = correction b := by
      unfold Probes.target Probes.sample
      congr 1
      dsimp [halfProbes]
      ring
    obtain ⟨fit, left, right⟩ := pinned_fit _ (midpoint_targets a b) _ _ _ hl hr
      (halfProbes.discrepancy_pos ha hab).le bound
    exact ⟨_, fit, ls ▸ left, rs ▸ right⟩
  constructor
  · apply report _ _ _ _ (by norm_num) (by norm_num) ⟨le_rfl,tpos.le⟩ ⟨tpos.le,le_rfl⟩
    rw [D_eq _ _ (by norm_num) (by norm_num)]
    norm_num [tau]
    linarith
  constructor
  · apply report _ _ _ _ (by norm_num) (by norm_num) ⟨tpos.le,le_rfl⟩ ⟨tpos.le,le_rfl⟩
    rw [D_eq _ _ (by norm_num) (by norm_num)]
    norm_num
    linarith only [mid_bound]
  · apply report _ _ _ _ (by norm_num) (by norm_num) ⟨tpos.le,le_rfl⟩ ⟨le_rfl,tpos.le⟩
    rw [D_eq _ _ (by norm_num) (by norm_num)]
    norm_num [tau]
    linarith

theorem geometric_first_cell_fails (c : Charges) (pin : c.score false false = correction 1) :
    ¬ Fits (halfProbes.target 1 (Partition.commonRatio 3)) c.score tau := by
  let r := Partition.commonRatio 3
  have cube : r^3 = 2 := by
    rw [show r = Partition.commonRatio 3 from rfl, Partition.commonRatio_pow]
    norm_num
  have rg : (5/4 : ℝ) < r := by
    by_contra! h
    have nonneg : 0 ≤ r := zero_le_one.trans (Partition.commonRatio_gt_one (by decide : 0<3)).le
    have pow := pow_le_pow_left₀ nonneg h 3
    nlinarith [cube]
  have loss := halfProbes.loss_strictMono (show (5/4-1 : ℝ) ∈ Set.Ici 0 by norm_num)
    (show r-1 ∈ Set.Ici 0 from show 0 ≤ r-1 by linarith) (show 5/4-1 < r-1 by linarith)
  have first : halfProbes.loss (5/4-1) = Real.logb 2 (81/80) / 4 := by
    rw [Probes.loss, half_factor _ (by norm_num)]
    norm_num
  rw [first] at loss
  intro fit
  have pin' : c.score false false = halfProbes.target 1 r false false := by simpa [Probes.target, Probes.sample] using pin
  have bound := pinned_cell_bound _ c _ fit pin'
  rw [Probes.discrepancy_target _ (by norm_num) (Partition.commonRatio_gt_one (by decide : 0<3)).le, div_one] at bound
  unfold Probes.loss at loss
  unfold tau at bound
  change Real.logb 2 (halfProbes.factor (r-1)) ≤ _ at bound
  linarith

end Landfall.InternalAnchor
