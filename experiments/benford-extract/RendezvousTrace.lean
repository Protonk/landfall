import RefinedTravel

open Landfall.AfterRelease Landfall.Rendezvous

#print axioms Landfall.RefinedTravel.continue_issued
#print axioms Landfall.RefinedTravel.frozen_refinements_budget
#print axioms Landfall.RefinedTravel.all_refinements_budget
#print axioms Landfall.RefinedTravel.one_bit_insufficient

private def bits (w : List Bool) : String :=
  String.ofList (w.map fun b => if b then '1' else '0')

def main : IO Unit := do
  let some wire := wire3 (oldEnd/C0) | throw (IO.userError "issued register is outside the binade")
  let some t := receive wire | throw (IO.userError "wire does not identify the left half")
  IO.println s!"issued 01: root={C0}, endpoint={oldEnd}, scale-four release={t.original}, wire={bits wire}"
  IO.println s!"parent ratio={t.parent}, outer peg={peg t} at scale four"
  for law in [Travel.fittedHalf, Travel.physicalRatio] do
    let name := match law with | .fittedHalf => "fitted half" | .physicalRatio => "physical ratio"
    let r := rightPower t.parent law
    let early := sail t law [.pulse,.insertMidpoint] []
    let late := sail t law [.pulse] [.insertMidpoint]
    IO.println s!"{name}: right={r}, pulse against issued piece={belowReference r t.original}"
    IO.println s!"  insertion before departure: {early.departure} -> {early.arrival}"
    IO.println s!"  insertion after departure:  {late.departure} -> {late.arrival}"
    IO.println s!"  final desk words={bits early.finalDesk.word}, {bits late.finalDesk.word}"
    let gross := grossPower t law
    let bit := belowReference gross ((peg t)^2)
    let trim := trimFromPulse t bit
    IO.println s!"  scale eight: depart {halfwayPower t}, arrive {gross}, below peg={bit}, multiply by {trim}, finish {gross*trim}"
  let step := nextRatio [false,true] true
  IO.println s!"next input 1: coordinate={coordinate [false,true,true]}, motion ratio={step}"
  IO.println s!"  frozen arrival={t.original*step^4}, corrected={corrected t*step^4}, target={(coordinate [false,true,true])^4}"
