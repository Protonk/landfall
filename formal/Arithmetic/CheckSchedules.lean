import Arithmetic.DenseChecks
import Mathlib.Topology.GDelta.Basic

/-! Completed binary schedules in the product topology. A true bit calls a
single move of the fixed reading. -/
namespace Landfall.CheckSchedules

open DenseChecks Filter Set

/-- A block of `len` consecutive calls occurs somewhere in the schedule. -/
def HasRun (len : ℕ) (s : ℕ → Bool) : Prop :=
  ∃ i, ∀ j : Fin len, s (i + j) = true

/-- A finite prefix can witness a run, and every finite restriction can be
extended by calls beyond its last coordinate. -/
theorem open_dense_hasRun (len : ℕ) : IsOpen {s | HasRun len s} ∧ Dense {s | HasRun len s} := by
  constructor
  · have cylinders : {s | HasRun len s} =
        ⋃ i : ℕ, ⋂ j : Fin len, (fun s : ℕ → Bool => s (i + j)) ⁻¹' {true} := by
      ext s
      simp [HasRun]
    rw [cylinders]
    exact isOpen_iUnion fun i => isOpen_iInter_of_finite fun j =>
      (isOpen_discrete ({true} : Set Bool)).preimage (continuous_apply (i + (j : ℕ)))
  · apply dense_iff_inter_open.mpr
    intro U hU ⟨s, hs⟩
    obtain ⟨I, u, mem, sub⟩ := isOpen_pi_iff.mp hU s hs
    let t (n : ℕ) := if n ∈ I then s n else true
    refine ⟨t, sub (fun n hn => ?_), ⟨I.sup id + 1, fun j => ?_⟩⟩
    · change n ∈ I at hn
      simpa only [t, if_pos hn] using (mem n hn).2
    · apply if_neg
      intro h
      have := Finset.le_sup (f := id) h
      simp only [id_eq] at this
      omega

/-- Arbitrarily long scheduled runs recognize one rooted nondecreasing scale
at any irrational stride. The start of a run can depend on its length. -/
theorem recognizes_of_long_runs {m : ℝ} (hm : m ∈ Ico 1 2) (irr : Irrational (Real.logb 2 m))
    {s : ℕ → Bool} (runs : ∀ len, HasRun len s) : Recognizes m {n | s n = true} := by
  apply (recognizes_iff_dense hm irr _).mpr
  apply spaced_runs_dense hm irr one_ne_zero
  intro len
  obtain ⟨i, run⟩ := runs len
  exact ⟨i, fun j hj => by simpa using run ⟨j, hj⟩⟩

/-- The recognizing completed schedules are comeagre. -/
theorem recognizing_residual {m : ℝ} (hm : m ∈ Ico 1 2) (irr : Irrational (Real.logb 2 m)) :
    {s : ℕ → Bool | Recognizes m {n | s n = true}} ∈ residual (ℕ → Bool) := by
  have runs : ∀ᶠ s in residual (ℕ → Bool), ∀ len, HasRun len s :=
    eventually_countable_forall.mpr fun len =>
      residual_of_dense_open (open_dense_hasRun len).1 (open_dense_hasRun len).2
  exact runs.mono fun _ => recognizes_of_long_runs hm irr

end Landfall.CheckSchedules
