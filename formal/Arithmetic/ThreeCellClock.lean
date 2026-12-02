import Arithmetic.AnchoredFit

namespace Landfall.ThreeCellClock

open FittedMarks (D midpoint)
open AnchoredFit (Admits capacity)

theorem D_increasing : StrictMonoOn D (Set.Ici 1) := by
  intro x hx y hy lt
  have h := midpoint.loss_strictMono (show 0 ≤ x-1 by linarith only [hx.out])
    (show 0 ≤ y-1 by linarith only [hy.out]) (show x-1<y-1 by linarith)
  rw [FittedMarks.midpoint_loss (zero_lt_one.trans_le hx), FittedMarks.midpoint_loss (zero_lt_one.trans_le hy)] at h
  linarith

private theorem D_one : D 1 = 0 := by norm_num [D]
private theorem D_pos {x : ℝ} (hx : 1 < x) : 0 < D x := D_one ▸ D_increasing (by simp) hx.le hx

structure Solution (b i τ : ℝ) : Prop where
  boundary_gt : 1 < b
  interior_gt : b < i
  outer : D b = 3*τ
  inner : D i = 4*τ
  product : b^2*i = 2

/-- The intermediate value is taken between 1 and the geometric three-cell ratio. -/
theorem solution_exists : ∃ b i τ, Solution b i τ := by
  let g := Partition.commonRatio 3
  have hg : 1 < g := Partition.commonRatio_gt_one (by decide)
  have cube : g^3=2 := by rw [show g=Partition.commonRatio 3 from rfl, Partition.commonRatio_pow]; norm_num
  have atg : 2/g^2=g := (div_eq_iff (by positivity : g^2 ≠ 0)).2 (by nlinarith [cube])
  let f := fun r : ℝ => 4*D r-3*D (2/r^2)
  have cont : ContinuousOn f (Set.Icc 1 g) := by
    intro r hr
    have rp : 0<r := zero_lt_one.trans_le hr.1
    apply ContinuousAt.continuousWithinAt
    unfold f D
    fun_prop (disch := positivity)
  have f1 : f 1 < 0 := by
    have pos := D_pos (by norm_num : (1:ℝ)<2)
    simpa [f, D_one] using (show 4*(0:ℝ)-3*D 2<0 by linarith)
  have fg : 0 < f g := by dsimp [f]; rw [atg]; linarith only [D_pos hg]
  obtain ⟨b, hb, root⟩ := intermediate_value_Icc hg.le cont (show (0:ℝ) ∈ Set.Icc (f 1) (f g) from ⟨f1.le,fg.le⟩)
  have blo : 1<b := lt_of_le_of_ne hb.1 (by rintro rfl; linarith)
  have bhi : b<g := lt_of_le_of_ne hb.2 (by rintro rfl; linarith)
  have bp := zero_lt_one.trans blo
  have prod : b^2*(2/b^2)=2 := by field_simp
  have inner : b < 2/b^2 := by
    apply (lt_div_iff₀ (sq_pos_of_pos bp)).2
    nlinarith [pow_lt_pow_left₀ bhi bp.le (by decide : 3 ≠ 0), cube]
  refine ⟨b,2/b^2,D b/3,blo,inner,by ring,?_,prod⟩
  change 4*D b-3*D (2/b^2)=0 at root
  linarith

variable {b i τ : ℝ}

noncomputable def partition (s : Solution b i τ) : Partition 3 where
  vertex := ![1,b,b*i,2]
  first := rfl
  last := rfl
  increasing := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro k
    have bp := zero_lt_one.trans s.boundary_gt
    have ip := bp.trans s.interior_gt
    have hi := s.boundary_gt.trans s.interior_gt
    have mid := mul_lt_mul_of_pos_left hi bp
    have last := mul_lt_mul_of_pos_right s.boundary_gt (mul_pos bp ip)
    fin_cases k <;> change _ < _ <;> dsimp <;> nlinarith [s.product, s.boundary_gt]

theorem ratios (s : Solution b i τ) :
    (partition s).ratio 0 = b ∧ (partition s).ratio 1 = i ∧ (partition s).ratio 2 = b := by
  have bp := zero_lt_one.trans s.boundary_gt
  have ip := bp.trans s.interior_gt
  change b/1=b ∧ b*i/b=i ∧ 2/(b*i)=b
  exact ⟨div_one _, by field_simp, (div_eq_iff (mul_pos bp ip).ne').2 (by nlinarith [s.product])⟩

private theorem filled (s : Solution b i τ) (k : Fin 3) :
    D ((partition s).ratio k) = capacity k * τ := by
  obtain ⟨lo,mid,hi⟩ := ratios s
  rw [AnchoredFit.capacity_eq (by decide)]
  fin_cases k
  · change D ((partition s).ratio 0) = _; rw [lo,s.outer]; norm_num
  · change D ((partition s).ratio 1) = _; rw [mid,s.inner]; norm_num
  · change D ((partition s).ratio 2) = _; rw [hi,s.outer]; norm_num

private theorem ratio_rigidity {n : ℕ} (P Q : Partition n) (bound : ∀ k, P.ratio k ≤ Q.ratio k) : P=Q := by
  let y := fun k => P.vertex k / Q.vertex k
  have anti : Antitone y := Fin.antitone_iff_succ_le.mpr fun k => by
    have h := (div_le_div_iff₀ (P.vertex_pos _) (Q.vertex_pos _)).1 (bound k)
    exact (div_le_div_iff₀ (Q.vertex_pos _) (Q.vertex_pos _)).2 (by linarith only [h])
  apply Partition.ext
  funext k
  have low := anti (Fin.zero_le k)
  have high := anti (Fin.le_last k)
  have start : y 0 = 1 := by simp [y,P.first,Q.first]
  have finish : y (Fin.last n) = 1 := by simp [y,P.last,Q.last]
  rw [start] at low
  rw [finish] at high
  have eq := le_antisymm low high
  exact (div_eq_one_iff_eq (Q.vertex_pos k).ne').1 eq

theorem unique_partition (s : Solution b i τ) (P : Partition 3) :
    Admits P τ ↔ P = partition s := by
  constructor
  · intro h
    apply ratio_rigidity
    intro k
    apply D_increasing.le_iff_le ((P.one_lt_ratio k).le) (((partition s).one_lt_ratio k).le) |>.mp
    rw [filled s]
    exact AnchoredFit.necessary h k
  · rintro rfl
    have pos := D_pos s.boundary_gt
    obtain ⟨c,ok,_⟩ := AnchoredFit.attain (partition s) τ (by linarith [s.outer]) (fun k => (filled s k).le)
    exact ⟨_,c,ok⟩

theorem minimax (s : Solution b i τ) : IsLeast {t | ∃ P : Partition 3, Admits P t} τ := by
  refine ⟨⟨_,(unique_partition s _).2 rfl⟩, ?_⟩
  rintro t ⟨P,h⟩
  by_contra! lt
  have weak := (AnchoredFit.admits_iff P (by decide) τ).2 (((AnchoredFit.admits_iff P (by decide) t).1 h).trans lt.le)
  obtain rfl := (unique_partition s P).1 weak
  have first := AnchoredFit.necessary h 0
  rw [filled s, AnchoredFit.capacity_eq (by decide)] at first
  norm_num at first
  linarith

theorem solution_unique {b' i' t' : ℝ} (s : Solution b i τ) (s' : Solution b' i' t') :
    b=b' ∧ i=i' ∧ τ=t' := by
  have et := (minimax s).unique (minimax s')
  subst t'
  have other := (unique_partition s' _).2 rfl
  have eq := (unique_partition s _).1 other
  obtain ⟨l,m,_⟩ := ratios s
  obtain ⟨l',m',_⟩ := ratios s'
  rw [eq] at l' m'
  exact ⟨l.symm.trans l',m.symm.trans m',rfl⟩

noncomputable def vertexPhase (b i τ : ℝ) : Fin 4 → ℝ :=
  ![0, Real.logb 2 b + τ, Real.logb 2 (b*i) + τ, 1]

private theorem phase_gaps (s : Solution b i τ) :
    Real.logb 2 (b*i) + Real.logb 2 b = 1 ∧ 0 < τ ∧ τ < Real.logb 2 b := by
  have bp := zero_lt_one.trans s.boundary_gt
  have ip := bp.trans s.interior_gt
  have dpos := D_pos s.boundary_gt
  have small : D b < Real.logb 2 b := by
    apply Real.logb_lt_logb (by norm_num) (div_pos (sq_pos_of_pos (by linarith)) (by positivity))
    apply (div_lt_iff₀ (by positivity)).2
    nlinarith [mul_pos (by linarith : 0<3*b+1) (sub_pos.mpr s.boundary_gt)]
  constructor
  · rw [← Real.logb_mul (mul_pos bp ip).ne' bp.ne', show (b*i)*b=2 by nlinarith [s.product],
      Real.logb_self_eq_one (by norm_num)]
  · constructor <;> linarith [s.outer]

theorem increasing_fitted_vertices (s : Solution b i τ) : StrictMono (vertexPhase b i τ) := by
  obtain ⟨eq,pos,lt⟩ := phase_gaps s
  have bp := zero_lt_one.trans s.boundary_gt
  have mid := Real.logb_lt_logb (by norm_num : (1:ℝ)<2) bp
    (lt_mul_of_one_lt_right bp (s.boundary_gt.trans s.interior_gt))
  apply Fin.strictMono_iff_lt_succ.mpr
  intro k
  fin_cases k <;> dsimp [vertexPhase] <;> linarith

theorem fitted_phases (s : Solution b i τ) :
    ∃ c : Fin 3 → Charges, AnchoredFit.Realizes (partition s) τ (fun k => AnchoredFit.vertexFree k*τ) c ∧
      (∀ k side, FittedMarks.placed (partition s) midpoint c k side side =
        vertexPhase b i τ (if side then k.succ else k.castSucc)) ∧
      ∀ k, (c k).score true false = (c k).score false true := by
  obtain ⟨c,fit,mids⟩ := AnchoredFit.attain _ τ (phase_gaps s).2.1.le (fun k => (filled s k).le)
  refine ⟨c,fit,?_,mids⟩
  have vals (k : Fin 4) : Real.logb 2 ((partition s).vertex k) + AnchoredFit.vertexFree k*τ =
      vertexPhase b i τ k := by
    fin_cases k <;> norm_num [partition, AnchoredFit.vertexFree, vertexPhase, Fin.ext_iff,
      Real.logb_self_eq_one (by norm_num : (1:ℝ)<2)]
  exact fun k side => (AnchoredFit.placed_vertex fit k side).trans (vals _)

theorem every_optimal_reading (s : Solution b i τ) {e c} (fit : AnchoredFit.Realizes (partition s) τ e c)
    (j : Fin 3) :
    (∀ side, FittedMarks.placed (partition s) midpoint c j side side =
      vertexPhase b i τ (if side then j.succ else j.castSucc)) ∧
    (∀ u, FittedMarks.placed (partition s) midpoint c j u (!u) =
      (vertexPhase b i τ j.castSucc + vertexPhase b i τ j.succ)/2) := by
  obtain ⟨left,right,m1,m2⟩ := AnchoredFit.tight_cell fit j (filled s j)
  have vals (k : Fin 4) : Real.logb 2 ((partition s).vertex k) + AnchoredFit.vertexFree k*τ =
      vertexPhase b i τ k := by
    fin_cases k <;> norm_num [partition, AnchoredFit.vertexFree, vertexPhase, Fin.ext_iff,
      Real.logb_self_eq_one (by norm_num : (1:ℝ)<2)]
  have ends (side : Bool) := AnchoredFit.placed_vertex fit j side
  have hl := (ends false).trans (left ▸ vals j.castSucc)
  have hr := (ends true).trans (right ▸ vals j.succ)
  have eq : (c j).score true false = (c j).score false true := by
    have same : AnchoredFit.target (partition s) j true false = AnchoredFit.target (partition s) j false true := by
      simp [AnchoredFit.target,Probes.target,Probes.sample,midpoint]
    linarith
  have avg := AnchoredFit.placed_midpoint ((partition s).vertex j.castSucc) ((partition s).vertex j.succ) (c j) eq
  change FittedMarks.placed _ _ _ _ _ _ = (FittedMarks.placed _ _ _ _ _ _ + FittedMarks.placed _ _ _ _ _ _)/2 at avg
  rw [hl,hr] at avg
  refine ⟨fun side => ?_, fun u => ?_⟩
  · cases side <;> assumption
  · cases u
    · change FittedMarks.reading _ _ _ _ false true = _
      rw [← avg]
      unfold FittedMarks.placed FittedMarks.reading
      simp [Probes.sample,midpoint,eq]
    · exact avg

theorem unequal_outer_arcs (s : Solution b i τ) :
    vertexPhase b i τ 3 - vertexPhase b i τ 2 < vertexPhase b i τ 1 - vertexPhase b i τ 0 := by
  obtain ⟨eq,pos,_⟩ := phase_gaps s
  change 1-(Real.logb 2 (b*i)+τ) < Real.logb 2 b+τ-0
  linarith

noncomputable def rationalPartition : Partition 3 where
  vertex := ![1,5/4,8/5,2]
  first := rfl
  last := rfl
  increasing := Fin.strictMono_iff_lt_succ.mpr (by intro j; fin_cases j <;> dsimp <;> norm_num)

theorem rational_beats_geometric :
    let t := Real.logb 2 (81/80) / 3
    Admits rationalPartition t ∧ ¬ Admits (Partition.geometric 3 (by decide)) t := by
  dsimp only
  let L := Real.logb 2 (81/80)
  have pos : 0<L := Real.logb_pos (by norm_num) (by norm_num)
  have mid : Real.logb 2 (3249/3200) ≤ 4*(L/3) := by
    have h := Real.logb_lt_logb (by norm_num : (1:ℝ)<2) (by positivity : 0<(3249/3200:ℝ)^3)
      (by norm_num : (3249/3200:ℝ)^3<(81/80:ℝ)^4)
    rw [Real.logb_pow, Real.logb_pow] at h
    dsimp [L]
    push_cast at h
    linarith
  have outer : D (5/4)=L := by norm_num [D,L]
  constructor
  · obtain ⟨c,ok,_⟩ := AnchoredFit.attain rationalPartition (L/3) (by positivity) (by
      intro k
      rw [AnchoredFit.capacity_eq (by decide)]
      fin_cases k
      · change D ((5/4)/1) ≤ 3*(L/3)
        rw [div_one,outer]; linarith
      · change D ((8/5)/(5/4)) ≤ 4*(L/3)
        convert mid using 1; norm_num [D]
      · change D (2/(8/5)) ≤ 3*(L/3)
        rw [show (2/(8/5):ℝ)=5/4 by norm_num,outer]; linarith)
    exact ⟨_,c,ok⟩
  · intro h
    have b := AnchoredFit.necessary h 0
    rw [Partition.geometric_ratio, AnchoredFit.capacity_eq (by decide)] at b
    norm_num at b
    have cube : Partition.commonRatio 3 ^ 3 = 2 := by rw [Partition.commonRatio_pow]; norm_num
    have lt : 5/4 < Partition.commonRatio 3 := by
      by_contra! small
      have hp := pow_le_pow_left₀ (zero_lt_one.trans (Partition.commonRatio_gt_one (by decide : 0<3))).le small 3
      linarith
    have larger := D_increasing (by norm_num : (5/4:ℝ) ∈ Set.Ici 1)
      (Partition.commonRatio_gt_one (by decide : 0<3)).le lt
    rw [outer] at larger
    dsimp [L] at larger
    linarith

end Landfall.ThreeCellClock
