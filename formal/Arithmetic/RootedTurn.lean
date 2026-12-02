import Arithmetic.MarkedLayers

/-! The logarithmic rule is prescribed at the root. The turned observer has the edge
endpoints, the preferred end 0 and the transported second ideal point P. -/
namespace Landfall.RootedTurn

open DepartureMass (boundary geometry mass weight)
open TurnedMarks (turn)

noncomputable def crossRatio (P Q U V : ℝ) : ℝ := ((V-P)*(U-Q)) / ((U-P)*(V-Q))

/-- The pole, native denominator, transformed denominator, and logarithm are regular
throughout the experiment. Both factors of the transformed denominator are negative. -/
theorem inversion_domain {p u v : ℝ} (hp : p < 0) (hu : 0 < u) (huv : u < v) :
    0 < -1/p ∧ -1/u < -1/v ∧ -1/v < 0 ∧ 0 < u-p ∧
      0 < ((-1/u)-(-1/p)) * ((-1/v)-0) ∧ 1 < (v-p)/(u-p) := by
  have hv := hu.trans huv
  have hP : 0 < -1/p := div_pos_of_neg_of_neg (by norm_num) hp
  have hV : -1/v < 0 := div_neg_of_neg_of_pos (by norm_num) hv
  have order : -1/u < -1/v := (div_lt_div_iff₀ hu hv).2 (by linarith)
  have den : 0 < u-p := by linarith
  exact ⟨hP, order, hV, den, mul_pos_of_neg_of_neg (by linarith) (by linarith),
    (one_lt_div den).2 (by linarith)⟩

theorem inversion_ratio {p u v : ℝ} (hp : p < 0) (hu : 0 < u) (huv : u < v) :
    crossRatio (-1/p) 0 (-1/u) (-1/v) = (v-p)/(u-p) := by
  obtain ⟨_, _, _, den, turnedDen, _⟩ := inversion_domain hp hu huv
  unfold crossRatio
  apply (div_eq_div_iff turnedDen.ne' den.ne').2
  field_simp [hp.ne, hu.ne', (hu.trans huv).ne']
  ring

/-- Other ideal endpoint of the semicircle through w with endpoint 0.
Its real center c satisfies 2*c*w.re = normSq w. -/
noncomputable def beta (w : ℂ) : ℝ := Complex.normSq w / w.re

theorem beta_semicircle (w : ℂ) (hw : w.re ≠ 0) :
    (w.re-beta w/2)^2 + w.im^2 = (beta w/2)^2 := by
  unfold beta
  rw [Complex.normSq_apply]
  field_simp
  ring

theorem beta_turn {u h : ℝ} (hu : 0 < u) (hh : 0 < h) :
    (turn ⟨u,h⟩).re < 0 ∧ beta (turn ⟨u,h⟩) = -1/u := by
  have hn : 0 < Complex.normSq ⟨u,h⟩ := by
    rw [Complex.normSq_apply]
    dsimp
    positivity
  constructor
  · simpa [turn, Complex.inv_re] using div_pos hu hn
  · simp only [beta, turn, Complex.normSq_neg, Complex.normSq_inv, Complex.neg_re, Complex.inv_re]
    field_simp

/-- Scale-normalized extension; its logarithm uses the ratio of 1+(t-a)/H at the
endpoints. The height-one specialization is the existing DepartureMass.mass. -/
noncomputable def scaledMass (a H u v : ℝ) := Real.logb 2 ((H+v-a)/(H+u-a))

theorem scaled_coordinate {a H u v : ℝ} (hH : 0 < H) (hu : a-H < u) (hv : u < v) :
    1 < (v-(a-H))/(u-(a-H)) ∧
    (1+(v-a)/H)/(1+(u-a)/H) = (v-(a-H))/(u-(a-H)) ∧
    scaledMass a H u v = Real.logb 2 ((v-(a-H))/(u-(a-H))) := by
  have den : 0 < u-(a-H) := by linarith
  refine ⟨(one_lt_div den).2 (by linarith), ?_, ?_⟩
  · have scaled : 0 < 1+(u-a)/H := by
      rw [show 1+(u-a)/H = (H+u-a)/H by field_simp; ring]
      exact div_pos (by linarith) hH
    apply (div_eq_div_iff scaled.ne' den.ne').2
    field_simp
    ring
  · simp only [scaledMass, show H+v-a = v-(a-H) by ring, show H+u-a = u-(a-H) by ring]

theorem height_one (s : Bool) (u v : ℝ) :
    scaledMass (Departure.offset s) 1 u v = mass s u v := rfl

noncomputable def rootPoint (s : Bool) : ℝ := Departure.offset s - 1
noncomputable def turnedRoot (s : Bool) : ℝ := -1 / rootPoint s

theorem root_values : turnedRoot false = 1 ∧ turnedRoot true = 2 := by
  norm_num [turnedRoot, rootPoint, Departure.offset]

private theorem root_neg (s : Bool) : rootPoint s < 0 := by
  cases s <;> norm_num [rootPoint, Departure.offset]

private theorem boundary_pos (n k : ℕ) : 0 < boundary n k := by unfold boundary; positivity

private theorem boundary_lt (n k : ℕ) : boundary n k < boundary n (k+1) := by
  simp [boundary, div_lt_div_iff_of_pos_right (by positivity : (0:ℝ) < 2^(n+1))]

theorem observed_endpoints (s : Bool) (n : ℕ) (k : Fin (2^n)) :
    beta (geometry s n k).1 = -1/boundary n k ∧
    beta (geometry s n k).2 = -1/boundary n (k+1) := by
  rw [geometry, DepartureMass.edge_coordinates]
  exact ⟨(beta_turn (boundary_pos ..) (by positivity)).2,
    (beta_turn (boundary_pos ..) (by positivity)).2⟩

noncomputable def edgeRatio (P : ℝ) (e : ℂ × ℂ) := crossRatio P 0 (beta e.1) (beta e.2)

theorem observed_ratio (s : Bool) (n : ℕ) (k : Fin (2^n)) :
    edgeRatio (turnedRoot s) (geometry s n k) =
      (boundary n (k+1) - rootPoint s) / (boundary n k - rootPoint s) := by
  rw [edgeRatio, (observed_endpoints s n k).1, (observed_endpoints s n k).2]
  exact inversion_ratio (root_neg s) (boundary_pos ..) (boundary_lt ..)

theorem observed_mass (s : Bool) (n : ℕ) (k : Fin (2^n)) :
    Real.logb 2 (edgeRatio (turnedRoot s) (geometry s n k)) =
      mass s (boundary n k) (boundary n (k+1)) := by
  rw [observed_ratio, rootPoint, mass]
  congr 2 <;> ring

/-- Heights and both endpoints come from the same geometry table used by the
unweighted observer. At local depth zero its only edge is J. -/
noncomputable def turnedWeight (P : ℝ) (G : DepartureMass.Geometry) (n : ℕ) (k : Fin (2^n)) :=
  Real.logb 2 (edgeRatio P (G n k)) / Real.logb 2 (edgeRatio P (G 0 0))

theorem normalizer_pos (s : Bool) : 0 < Real.logb 2 (edgeRatio (turnedRoot s) (geometry s 0 0)) := by
  rw [observed_ratio]
  exact Real.logb_pos (by norm_num) (inversion_domain (root_neg s) (boundary_pos ..) (boundary_lt ..)).2.2.2.2.2

theorem turned_weight_eq (s : Bool) (n : ℕ) (k : Fin (2^n)) :
    turnedWeight (turnedRoot s) (geometry s) n k = weight s n k := by
  rw [turnedWeight, observed_mass, observed_mass, weight]
  norm_num [boundary]

/-- Compare both transported points on one and the same observed subtree. -/
theorem four_ratios :
    let G := geometry false
    edgeRatio 1 (G 1 0) = 7/6 ∧ edgeRatio 1 (G 0 0) = 4/3 ∧
    edgeRatio 2 (G 1 0) = 5/4 ∧ edgeRatio 2 (G 0 0) = 3/2 := by
  dsimp only
  rw [← root_values.1, ← root_values.2, observed_ratio, observed_ratio,
    MarkedLayers.shared_observation, observed_ratio, observed_ratio]
  norm_num [turnedRoot, rootPoint, Departure.offset, boundary]

/-- Keeping just one physical subtree still permits the two separated assignments. -/
theorem shared_left_weights :
    turnedWeight 1 (geometry false) 1 0 < 6/11 ∧
    6/11 < turnedWeight 2 (geometry false) 1 0 := by
  constructor
  · rw [← root_values.1, turned_weight_eq]
    change weight false 1 0 < 6/11
    rw [(DepartureMass.split_weights false).1]
    exact DepartureMass.share_separation.1
  · rw [← root_values.2, MarkedLayers.shared_observation, turned_weight_eq]
    change 6/11 < weight true 1 0
    rw [(DepartureMass.split_weights true).1]
    exact DepartureMass.share_separation.2

/-- Finite-event bookkeeping after computing the individual turned weights. -/
theorem rooted_event_mass (s : Bool) (n : ℕ) (hit : ℂ × ℂ → Bool) :
    WindowLaw.eventMass (turnedWeight (turnedRoot s) (geometry s) n)
      (fun k => hit (Prod.map turn turn (geometry s n k))) =
    WindowLaw.eventMass (fun k : Fin (2^n) => weight s n k) (fun k => hit (DepartureMass.edge s n k)) :=
  DepartureMass.turned_event_mass s n _ (turned_weight_eq s n) hit

end Landfall.RootedTurn
