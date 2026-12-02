import FeedbackRegisters

open Landfall Landfall.FeedbackRegisters

#print axioms FeedbackRange.attained_gaps
#print axioms FeedbackRange.no_finite_report
#print axioms ReportDeadline.open_loop_five
#print axioms ReportDeadline.no_open_loop_six
#print axioms PulseFeedback.clearance
#print axioms PulseFeedback.every_refinement
#print axioms FeedbackRegisters.issued_protocol
#print axioms FeedbackRegisters.score_order

private def bits (w : List Bool) := String.ofList (w.map fun b => if b then '1' else '0')

def main : IO Unit := do
  let p := prepare 6
  IO.println s!"issued power {p.piece.power}, doubled peg {p.peg.power}, target {bits (PulseFeedback.targetWord 6)}, feedback depth {p.reportDepth}"
  for t in [FeedbackRange.rationalKnot 0,FeedbackRange.rationalKnot 1,5/4] do
    let trip := fly p (motion t) .corrected
    IO.println s!"t={t}, report {bits trip.report}, rotate {Reader.address trip.report}/{trip.correction.scale}, score {bits trip.scored}"
  let early := fly p (motion (5/4)) .arrival
  IO.println s!"same midpoint motion scored before correction: {bits early.scored}"
