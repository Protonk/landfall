import Arithmetic.Partition

namespace Landfall.FittedMarks

/-- The lift Alice actually reads on a labelled probe, including its affine part. -/
def reading (p : Probes) (a b : ℝ) (c : Charges) (u v : Bool) :=
  p.sample a b u v - 1 + c.score u v

noncomputable def midpoint : Probes := ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num⟩

/-- Saturation determines all four signed errors of every attaining score. -/
theorem saturated (t : Table) (c : Charges) (τ : ℝ) (fit : Fits t c.score τ)
    (sharp : discrepancy t = 4 * τ) (u v : Bool) :
    c.score u v - t u v = if u = v then τ else -τ := by
  have a := abs_le.mp (fit false false)
  have b := abs_le.mp (fit true false)
  have e := abs_le.mp (fit false true)
  have f := abs_le.mp (fit true true)
  dsimp [Charges.score, discrepancy] at *
  cases u <;> cases v <;> simp <;> linarith

theorem cell_errors (p : Probes) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (c : Charges)
    (fit : Fits (p.target a b) c.score (p.loss (b/a-1))) (u v : Bool) :
    reading p a b c u v - Real.logb 2 (p.sample a b u v) =
      if u = v then p.loss (b/a-1) else -p.loss (b/a-1) := by
  have sharp := p.discrepancy_target ha hab
  have eq := saturated _ _ _ fit (by rw [sharp, Probes.loss]; ring) u v
  unfold reading
  convert eq using 1
  unfold Probes.target correction
  ring

noncomputable def D (r : ℝ) := Real.logb 2 ((1+r)^2/(4*r))

theorem midpoint_loss {r : ℝ} (hr : 0 < r) : midpoint.loss (r-1) = D r / 4 := by
  unfold Probes.loss D
  congr 2
  change 1+(1/2 : ℝ)*(1/2)*((r-1)^2/(1+(1/2+1/2)*(r-1))) = _
  rw [show 1+(1/2+1/2)*(r-1) = r by ring]
  field_simp [hr.ne']
  ring

theorem midpoint_discrepancy {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    discrepancy (midpoint.target a b) = D (b/a) ∧
      D (b/a) = Real.logb 2 ((a+b)^2/(4*a*b)) := by
  have hr : 0 < b/a := div_pos (ha.trans_le hab) ha
  constructor
  · have h := midpoint_loss hr
    rw [Probes.loss] at h
    rw [Probes.discrepancy_target _ ha hab]
    linarith
  · unfold D
    congr 1
    field_simp

theorem diagonal_sample (p : Probes) (cover : p.α+p.β=1) (a b : ℝ) (side : Bool) :
    p.sample a b side side = if side then b else a := by
  cases side <;> simp [Probes.sample, cover]

theorem uncovered_right (p : Probes) (short : p.α+p.β<1) {a b : ℝ} (hab : a<b) (u v : Bool) :
    p.sample a b u v < b := by
  have ha := p.prefix_pos
  have hb := p.suffix_pos
  have lt (t : ℝ) (ht : t<1) : a+t*(b-a)<b := by nlinarith [mul_pos (sub_pos.mpr ht) (sub_pos.mpr hab)]
  apply lt
  cases u <;> cases v <;> simp <;> linarith

variable {N : ℕ} (P : Partition N) (p : Probes) (c : Fin N → Charges)

def placed (i : Fin N) (u v : Bool) := reading p (P.vertex i.castSucc) (P.vertex i.succ) (c i) u v

def OptimalFit := ∀ i : Fin N, Fits (p.target (P.vertex i.castSucc) (P.vertex i.succ))
  (c i).score (p.loss (Partition.commonRatio N - 1))

theorem optimal_errors (hN : 0 < N) (fit : OptimalFit P p c) (i : Fin N) (u v : Bool) :
    placed P p c i u v - Real.logb 2 (p.sample (P.vertex i.castSucc) (P.vertex i.succ) u v) =
      if u = v then p.loss (Partition.commonRatio N - 1) else -p.loss (Partition.commonRatio N - 1) := by
  have geom := (P.admits_optimum_iff p hN).1 ⟨c,fit⟩
  have ratio := geom ▸ Partition.geometric_ratio hN i
  have hi : P.vertex i.succ / P.vertex i.castSucc = Partition.commonRatio N := ratio
  apply (cell_errors p (P.vertex_pos _) (Fin.strictMono_iff_lt_succ.mp P.increasing i).le (c i)
    (hi ▸ fit i) u v).trans
  rw [hi]

theorem vertex_readings (hN : 0 < N) (fit : OptimalFit P p c) (cover : p.α+p.β=1)
    (i : Fin N) (side : Bool) :
    placed P p c i side side =
      Real.logb 2 (P.vertex (if side then i.succ else i.castSucc)) + p.loss (Partition.commonRatio N-1) := by
  have h := optimal_errors P p c hN fit i side side
  rw [diagonal_sample p cover, if_pos rfl] at h
  cases side <;> simp_all only [if_true, Bool.false_eq_true, if_false] <;> linarith

/-- One subtraction from actual fitted readings, with no target evaluation in the operation. -/
def relative (hN : 0 < N) (i : Fin N) (u v : Bool) :=
  placed P p c i u v - placed P p c ⟨0,hN⟩ false false

theorem relative_vertices (hN : 0 < N) (fit : OptimalFit P p c) (cover : p.α+p.β=1)
    (i : Fin N) (side : Bool) :
    let k := if side then i.succ else i.castSucc
    relative P p c hN i side side = Real.logb 2 (P.vertex k) ∧
    Real.logb 2 (P.vertex k) = (k.val : ℝ)/N := by
  dsimp only
  let k : Fin (N+1) := if side then i.succ else i.castSucc
  have first := vertex_readings P p c hN fit cover ⟨0,hN⟩ false
  change placed P p c ⟨0,hN⟩ false false = Real.logb 2 (P.vertex 0) + _ at first
  rw [P.first, Real.logb_one, zero_add] at first
  constructor
  · rw [relative, vertex_readings P p c hN fit cover, first, add_sub_cancel_right]
  · change Real.logb 2 (P.vertex k) = _
    rw [(P.admits_optimum_iff p hN).1 ⟨c,fit⟩, Partition.geometric_vertex, Real.logb_rpow (by norm_num) (by norm_num)]

theorem relative_midpoints (hN : 0 < N) (fit : OptimalFit P midpoint c) (i : Fin N) (u : Bool) :
    relative P midpoint c hN i u (!u) -
      Real.logb 2 (midpoint.sample (P.vertex i.castSucc) (P.vertex i.succ) u (!u)) =
        -2 * midpoint.loss (Partition.commonRatio N-1) := by
  have h := optimal_errors P midpoint c hN fit i u (!u)
  have first := vertex_readings P midpoint c hN fit (by norm_num [midpoint]) ⟨0,hN⟩ false
  change placed P midpoint c ⟨0,hN⟩ false false = Real.logb 2 (P.vertex 0) + _ at first
  rw [P.first, Real.logb_one, zero_add] at first
  rw [relative, first]
  cases u <;> simp at h ⊢ <;> linarith

end Landfall.FittedMarks
