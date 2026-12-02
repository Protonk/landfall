import Arithmetic.CoordinateReading
import Arithmetic.FittedMarks

namespace Landfall.ReadingControls

open CoordinateReading (zeroFalse)
open DepartureMass (latest)

noncomputable def falseCharge : Reader.Charge Bool := fun layer _ b =>
  if layer=1 ∧ b=false then LastBit.residual [true,false]
  else if layer=2 ∧ b=true then LastBit.residual [true,false,true]-LastBit.residual [true,false] else 0

theorem accuracy_changes :
    ReadingPair.Accurate latest falseCharge [true,false] 0 0 ∧
    ¬ ReadingPair.Accurate latest (zeroFalse falseCharge) [true,false] 0 0 := by
  have log := (Pulse.powers_lt_iff 3 2 2 1 (by decide) (by decide)).1 (by decide)
  have pos : 0 < LastBit.residual [true,false] := by
    norm_num [LastBit.residual,correction,SquareCarry.edge,Reader.address,List.foldl,Bool.toNat]
    norm_num at log
    linarith
  constructor
  · simp [ReadingPair.Accurate,ReadingPair.readingPair,Reader.run,falseCharge]
  · intro h
    have a := h.1
    simp [ReadingPair.readingPair,Reader.run,falseCharge,zeroFalse] at a
    linarith

private def twoCharges (c : Charges) : Reader.Charge Unit :=
  fun i _ b => if i=0 then c.row b else c.col b

def readTwo (w : Reader.Charge Unit) : Table :=
  fun u v => Reader.run (fun _ _ _ => ()) w 0 () [u,v]

/-- The ordinary two ticks implement the supplied row and column. Removing charges on
    incoming zeros then makes the origin score zero, which excludes every sharp fit here. -/
theorem probe_fit_changes :
    let p := FittedMarks.midpoint
    let τ := p.loss (2/1-1)
    ∃ w : Reader.Charge Unit, Fits (p.target 1 2) (readTwo w) τ ∧
      ¬ Fits (p.target 1 2) (readTwo (zeroFalse w)) τ := by
  dsimp only
  let p := FittedMarks.midpoint
  obtain ⟨c, fit⟩ := (p.canFit_cell_iff (a := 1) (b := 2) (by norm_num) (by norm_num) _).2 le_rfl
  refine ⟨twoCharges c, ?_, ?_⟩
  · simpa [readTwo,Reader.run,twoCharges,Charges.score,Fits] using fit
  · intro norm
    let c' : Charges := ⟨fun u => if u then c.row true else 0,fun v => if v then c.col true else 0⟩
    have equal : readTwo (zeroFalse (twoCharges c)) = c'.score := by
      funext u v; cases u <;> cases v <;> simp [readTwo,Reader.run,zeroFalse,twoCharges,c',Charges.score]
    rw [equal] at norm
    have e := FittedMarks.cell_errors p (a := 1) (b := 2) (by norm_num) (by norm_num) c' norm false false
    have pos := p.discrepancy_pos (a := 1) (b := 2) (by norm_num) (by norm_num)
    rw [p.discrepancy_target (by norm_num) (by norm_num)] at pos
    simp [FittedMarks.reading,Probes.sample,c',Charges.score,Probes.loss] at e
    norm_num at pos
    linarith

end Landfall.ReadingControls
