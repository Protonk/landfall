import Arithmetic.ReleaseReuse

namespace Landfall.InternalEndpoints

open DepartureMass (latest gate charge)

noncomputable def changed {σ : Type} (w : Reader.Charge σ) : Reader.Charge σ :=
  fun i s b => if i = 0 ∧ b = false then w i s b + 1/2 else w i s b

theorem all_releases {σ : Type} (M : SixBit.Machine σ) (g : Release.Gate σ) (w : Reader.Charge σ)
    (bits : List Bool) : Release.run M g (changed w) bits = Release.run M g w bits := by
  simp only [Release.run_eq_scan, changed, Bool.true_eq_false, and_false, if_false]

theorem all_right_increments {σ : Type} (M : SixBit.Machine σ) (w : Reader.Charge σ) (p : List Bool) :
    Pulse.segment M (changed w) p = Pulse.segment M w p := by
  simp [Pulse.segment_charge, changed]

theorem two_actual_records :
    Release.endpoints latest gate charge 0 latest.start 0 [false,true] = some ⟨0, 3/8, 2⟩ ∧
    Release.endpoints latest gate (changed charge) 0 latest.start 0 [false,true] = some ⟨1/2,7/8,2⟩ ∧
    Release.endpoints latest gate (changed charge) 0 latest.start 0 [true,true] =
    Release.endpoints latest gate charge 0 latest.start 0 [true,true] := by
  have record (w : Reader.Charge Bool) (b : Bool) :
      Release.endpoints latest gate w 0 latest.start 0 [b,true] =
      some ⟨Pulse.logEstimate latest w [b], Pulse.logEstimate latest w [b,true], 2⟩ := by
    have live : Release.Live latest gate [b] := Release.live_at_layer latest _ [b] 1 (by simp)
    exact Release.armed_endpoints w live (by rfl)
  simp only [record, Option.some.injEq, Release.EndpointRecord.mk.injEq]
  norm_num [Pulse.logEstimate, ReadingPair.mark, SquareCarry.edge, Reader.address,
    Reader.run, latest, charge, changed, Bool.toNat, List.foldl]

theorem shared_native_point :
    ReadingPair.mark [false] = ReadingPair.mark [] ∧
    Pulse.logEstimate latest (changed charge) [] = 0 ∧
    Pulse.logEstimate latest (changed charge) [false] = 1/2 := by
  norm_num [Pulse.logEstimate, latest, changed, charge, ReadingPair.mark, Reader.address,
    SquareCarry.edge, Reader.run, List.foldl, Bool.toNat]

theorem native_deliveries (first : Bool) :
    Release.run latest gate (changed (ReleaseReuse.install ReleaseReuse.x ReleaseReuse.y)) [first,true] =
      some ((if first then ReleaseReuse.x else ReleaseReuse.y), 2) := by
  rw [all_releases, ReleaseReuse.installed_release]

end Landfall.InternalEndpoints
