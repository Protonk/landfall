import Arithmetic.FittedMarks

namespace Landfall.AnchoredFit

open FittedMarks (midpoint D)
variable {N : ℕ}

noncomputable abbrev target (P : Partition N) (i : Fin N) :=
  midpoint.target (P.vertex i.castSucc) (P.vertex i.succ)

private theorem disc (P : Partition N) (i : Fin N) :
    discrepancy (target P i) = D (P.ratio i) :=
  (FittedMarks.midpoint_discrepancy (P.vertex_pos _) (Fin.strictMono_iff_lt_succ.mp P.increasing i).le).1

/-- Vertex biases are shared across cells. A zero bias gives the exact lifted endpoint
    since the fitted correction is added to the affine reading. -/
def Realizes (P : Partition N) (τ : ℝ) (e : Fin (N+1) → ℝ) (c : Fin N → Charges) : Prop :=
  e 0 = 0 ∧ e (Fin.last N) = 0 ∧ ∀ i,
    Fits (target P i) (c i).score τ ∧
    (c i).score false false = target P i false false + e i.castSucc ∧
    (c i).score true true = target P i true true + e i.succ

def Admits (P : Partition N) (τ : ℝ) := ∃ e c, Realizes P τ e c

theorem midpoint_mean (t : Table) (c : Charges) (l r : ℝ)
    (left : c.score false false = t false false+l) (right : c.score true true = t true true+r) :
    ((c.score true false-t true false)+(c.score false true-t false true))/2 =
      (l+r-discrepancy t)/2 := by
  dsimp [Charges.score, discrepancy] at *
  linarith

theorem midpoint_labels_can_differ :
    ∃ c : Charges, c.score false false = 0 ∧ c.score true true = 0 ∧
      c.score true false = 1 ∧ c.score false true = -1 := by
  exact ⟨⟨fun u => if u then 1 else 0, fun v => if v then -1 else 0⟩, by norm_num [Charges.score]⟩

def vertexFree (k : Fin (N+1)) : ℝ := if k=0 ∨ k=Fin.last N then 0 else 1

/-- Two midpoint bounds, plus one for each endpoint whose bias is free. -/
def capacity (i : Fin N) : ℝ := 2 + vertexFree i.castSucc + vertexFree i.succ

theorem capacity_eq (hN : 2 ≤ N) (i : Fin N) :
    capacity i = if i.val=0 ∨ i.val+1=N then 3 else 4 := by
  have hi := i.isLt
  simp only [capacity, vertexFree, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ, Fin.val_last, Fin.val_zero]
  split_ifs <;> norm_num <;> grind

private theorem free_bounds (k : Fin (N+1)) (τ : ℝ) (ht : 0 ≤ τ) :
    0 ≤ vertexFree k * τ ∧ vertexFree k * τ ≤ τ := by unfold vertexFree; split <;> simp [ht]

private theorem bias_upper {e : Fin (N+1) → ℝ} (first : e 0 = 0) (last : e (Fin.last N) = 0)
    (k : Fin (N+1)) {τ : ℝ} (le : e k ≤ τ) : e k ≤ vertexFree k * τ := by
  unfold vertexFree
  split
  next h => rcases h with rfl | rfl <;> simp [first, last]
  next => simpa using le

theorem necessary {P : Partition N} {τ : ℝ} (ok : Admits P τ) (i : Fin N) :
    D (P.ratio i) ≤ capacity i * τ := by
  obtain ⟨e,c,h0,hN,h⟩ := ok
  obtain ⟨fit,hl,hr⟩ := h i
  have bounds (u v : Bool) := abs_le.mp (fit u v)
  have l := bias_upper h0 hN i.castSucc (τ := τ) (by linarith only [(bounds false false).1, hl])
  have r := bias_upper h0 hN i.succ (τ := τ) (by linarith only [(bounds true true).1, hr])
  have mids := midpoint_mean _ _ _ _ hl hr
  rw [disc] at mids
  unfold capacity
  linarith only [l,r,mids,(bounds true false).2,(bounds false true).2]

theorem tight_cell {P : Partition N} {τ e c} (fit : Realizes P τ e c) (i : Fin N)
    (tight : D (P.ratio i) = capacity i * τ) :
    e i.castSucc = vertexFree i.castSucc * τ ∧ e i.succ = vertexFree i.succ * τ ∧
    (c i).score true false - target P i true false = -τ ∧
    (c i).score false true - target P i false true = -τ := by
  obtain ⟨h0,hN,h⟩ := fit
  obtain ⟨ok,hl,hr⟩ := h i
  have l := bias_upper h0 hN i.castSucc (τ := τ) (by linarith only [(abs_le.mp (ok false false)).1, hl])
  have r := bias_upper h0 hN i.succ (τ := τ) (by linarith only [(abs_le.mp (ok true true)).1, hr])
  have mids := midpoint_mean _ _ _ _ hl hr
  rw [disc, tight, capacity, add_mul, add_mul] at mids
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [mids,l,r,(abs_le.mp (ok true false)).2,(abs_le.mp (ok false true)).2]

/-- These charges interpolate the two supplied corrected endpoint values at the labels. -/
noncomputable def linearCharges (a b : ℝ) : Charges :=
  ⟨fun u => if u then (a+b)/2 else a, fun v => if v then (b-a)/2 else 0⟩

private theorem linear_fit (t : Table) (same : t true false = t false true)
    (τ l r : ℝ) (hl : 0 ≤ l ∧ l ≤ τ) (hr : 0 ≤ r ∧ r ≤ τ)
    (pos : 0 ≤ discrepancy t) (bound : discrepancy t ≤ 2*τ+l+r) :
    let c := linearCharges (t false false+l) (t true true+r)
    Fits t c.score τ ∧ c.score false false = t false false+l ∧
      c.score true true = t true true+r := by
  dsimp only
  constructor
  · intro u v
    cases u <;> cases v <;> rw [abs_le] <;>
      simp only [Charges.score, linearCharges, if_false, if_true, Bool.false_eq_true] <;>
      unfold discrepancy at * <;> constructor <;> linarith
  · exact ⟨by simp [Charges.score, linearCharges], by simp [Charges.score, linearCharges]; ring⟩

/-- Actual tables, with equal readings at the two midpoint labels and bias τ at each
    interior vertex. This also supplies a fit if midpoint agreement is required. -/
theorem attain (P : Partition N) (τ : ℝ) (ht : 0 ≤ τ)
    (bound : ∀ i, D (P.ratio i) ≤ capacity i * τ) :
    ∃ c, Realizes P τ (fun k => vertexFree k * τ) c ∧
      ∀ i, (c i).score true false = (c i).score false true := by
  let c (i : Fin N) := linearCharges (target P i false false + vertexFree i.castSucc * τ)
    (target P i true true + vertexFree i.succ * τ)
  refine ⟨c, ⟨by simp [vertexFree], by simp [vertexFree], ?_⟩, ?_⟩
  · intro i
    apply linear_fit
    · simp [target, Probes.target, Probes.sample, midpoint]
    · exact free_bounds _ _ ht
    · exact free_bounds _ _ ht
    · exact (midpoint.discrepancy_pos (P.vertex_pos _) (Fin.strictMono_iff_lt_succ.mp P.increasing i)).le
    · rw [disc]
      simpa [capacity, add_mul] using bound i
  · intro i
    simp [c, linearCharges, Charges.score]
    ring

private theorem cap_pos (i : Fin N) : 0 < capacity i := by
  unfold capacity vertexFree
  split_ifs <;> norm_num

noncomputable def tolerance (P : Partition N) (hN : 0 < N) : ℝ :=
  Finset.univ.sup' ⟨⟨0,hN⟩, Finset.mem_univ _⟩ (fun i => D (P.ratio i)/capacity i)

theorem admits_iff (P : Partition N) (hN : 0 < N) (τ : ℝ) :
    Admits P τ ↔ tolerance P hN ≤ τ := by
  have nonempty : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0,hN⟩, Finset.mem_univ _⟩
  have max_le := Finset.sup'_le_iff (s := (Finset.univ : Finset (Fin N))) nonempty
    (fun i => D (P.ratio i)/capacity i) (a := τ)
  change tolerance P hN ≤ τ ↔ _ at max_le
  rw [max_le]
  simp only [Finset.mem_univ, true_implies, div_le_iff₀ (cap_pos _)]
  constructor
  · intro h i
    simpa [mul_comm] using necessary h i
  · intro h
    let i : Fin N := ⟨0,hN⟩
    have dpos := midpoint.discrepancy_pos (P.vertex_pos i.castSucc) (Fin.strictMono_iff_lt_succ.mp P.increasing i)
    change 0 < discrepancy (target P i) at dpos
    rw [disc] at dpos
    have ht := pos_of_mul_pos_left (dpos.trans_le (h i)) (cap_pos i).le
    obtain ⟨c, fit, _⟩ := attain P τ ht.le (by simpa [mul_comm] using h)
    exact ⟨_, c, fit⟩

theorem least_tolerance (P : Partition N) (hN : 0 < N) :
    IsLeast {τ | Admits P τ} (tolerance P hN) :=
  ⟨(admits_iff ..).2 le_rfl, fun _ h => (admits_iff ..).1 h⟩

theorem placed_vertex {P : Partition N} {τ e c} (fit : Realizes P τ e c) (i : Fin N) (side : Bool) :
    let k := if side then i.succ else i.castSucc
    FittedMarks.placed P midpoint c i side side = Real.logb 2 (P.vertex k) + e k := by
  have left := (fit.2.2 i).2.1
  have right := (fit.2.2 i).2.2
  have sample := FittedMarks.diagonal_sample midpoint (by norm_num [midpoint]) (P.vertex i.castSucc) (P.vertex i.succ)
  dsimp only [target, Probes.target, correction] at left right
  cases side <;> unfold FittedMarks.placed FittedMarks.reading <;>
    simp only [sample, Bool.false_eq_true, if_false, if_true] at * <;> linarith

theorem placed_midpoint (a b : ℝ) (c : Charges) (equal : c.score true false = c.score false true) :
    FittedMarks.reading midpoint a b c true false =
      (FittedMarks.reading midpoint a b c false false + FittedMarks.reading midpoint a b c true true)/2 := by
  unfold FittedMarks.reading Probes.sample midpoint Charges.score at *
  simp at *
  linarith

end Landfall.AnchoredFit
