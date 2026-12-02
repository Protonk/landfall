import Arithmetic

/-! Loopback audit of `a02d4ca`: checks on `Arithmetic/DepartureMass.lean`.
Run from `formal/` of a built checkout with `lake env lean ../audits/loopback/DepartureMassChecks.lean`.
These checks are outside the `Arithmetic` library, its audit inventory and its kernel replay. -/

open Landfall Landfall.DepartureMass
open Landfall.TurnedMarks (turn)
open Landfall.Departure (offset translatedMark departureBit departureMark)

namespace LoopbackAudit

/-- (1a) Before any turn, the two tables are the same function. -/
theorem edge_same : edge false = edge true := by
  funext n k
  simp only [edge_coordinates]

/-- (1b) `no_geometry_decoder` is logically equivalent to `share false ≠ share true`. -/
theorem decoder_iff_ne :
    (¬ ∃ read : Geometry → ℝ, ∀ s, read (geometry s) = share s) ↔ share false ≠ share true := by
  constructor
  · intro h eq
    exact h ⟨fun _ => share false, fun s => by cases s <;> simp [eq]⟩
  · rintro ne ⟨read, correct⟩
    apply ne
    have a := correct false
    rw [same_geometry] at a
    exact a.symm.trans (correct true)

/-- (1b') The same conclusion for any observation type and any observation that does not
    depend on the departure, e.g. the empty observation `Unit`. -/
theorem any_constant_observation {α : Type*} (obs : Bool → α) (same : obs false = obs true) :
    ¬ ∃ read : α → ℝ, ∀ s, read (obs s) = share s := by
  rintro ⟨read, correct⟩
  have a := correct false
  rw [same] at a
  exact (share_separation.1.trans share_separation.2).ne (a.symm.trans (correct true))

example : ¬ ∃ read : Unit → ℝ, ∀ s, read () = share s :=
  any_constant_observation (fun _ => ()) rfl

/-- (1c) `turned_event_mass` without the matching hypothesis, for arbitrary real weights
    (not necessarily positive, normalized, or logarithmic). -/
theorem turned_any_weights (s : Bool) (n : ℕ) (later : Fin (2^n) → ℝ) (hit : ℂ × ℂ → Bool) :
    WindowLaw.eventMass later (fun k => hit (Prod.map turn turn (geometry s n k))) =
      WindowLaw.eventMass later (fun k => hit (edge s n k)) := by
  have undo (e : ℂ × ℂ) : Prod.map turn turn (Prod.map turn turn e) = e := by
    obtain ⟨u, v⟩ := e
    simp [turn]
  simp only [geometry, undo]

/-- (1c') The audited statement follows from (1c) by substituting the hypothesis. -/
example (s : Bool) (n : ℕ) (later : Fin (2^n) → ℝ)
    (matched : ∀ k, later k = weight s n k) (hit : ℂ × ℂ → Bool) :
    WindowLaw.eventMass later (fun k => hit (Prod.map turn turn (geometry s n k))) =
      WindowLaw.eventMass (fun k : Fin (2^n) => weight s n k) (fun k => hit (edge s n k)) := by
  rw [turned_any_weights]
  exact congrArg (fun w => WindowLaw.eventMass w _) (funext matched)

/-- (1c'') Both sides of the theorem evaluate the test on the same un-turned edge, and that
    edge does not depend on the departure. Only the supplied weights carry `s`. -/
example (n : ℕ) (k : Fin (2^n)) :
    Prod.map turn turn (geometry false n k) = edge true n k := by
  have undo (e : ℂ × ℂ) : Prod.map turn turn (Prod.map turn turn e) = e := by
    obtain ⟨u, v⟩ := e
    simp [turn]
  rw [geometry, undo, edge_same]

/-- (1d) `parent_bit_share` holds for every function of the bit, not just `share`. -/
example {α : Type*} (f : Bool → α) (s : Bool) : f (departureBit (departureMark s)) = f s :=
  congrArg f (Departure.departureBit_eq s)

/-- (1e) The same edges in each departure's own coordinates (subtract the offset). -/
noncomputable def chartEdge (s : Bool) (n k : ℕ) : ℂ × ℂ :=
  let j := (!s).toNat * 2^n + k
  (translatedMark 0 (n+1) j, translatedMark 0 (n+1) (j+1))

/-- In departure-relative coordinates one real number from the J edge decodes the share. -/
theorem chart_decoder : ∃ read : ((n : ℕ) → Fin (2^n) → ℂ × ℂ) → ℝ,
    ∀ s, read (fun n k => chartEdge s n k) = share s := by
  refine ⟨fun G => if (G 0 0).1.re = 0 then share true else share false, fun s => ?_⟩
  cases s <;> norm_num [chartEdge, translatedMark, TurnedMarks.mark]

/-- (1f) The first-level weights are the shares; the conditional law on J is a function
    of the bit alone. -/
example (s : Bool) : weight s 1 0 = share s := (split_weights s).1

end LoopbackAudit

#print axioms LoopbackAudit.edge_same
#print axioms LoopbackAudit.decoder_iff_ne
#print axioms LoopbackAudit.turned_any_weights
#print axioms LoopbackAudit.chart_decoder
