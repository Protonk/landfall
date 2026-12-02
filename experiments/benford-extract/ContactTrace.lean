import SymbolicMotion
import PrefixContact
import ActuatorContact

open Landfall Landfall.FeedbackRegisters Landfall.SymbolicMotion

#print axioms ContactCriterion.allowed_translations
#print axioms ContactCriterion.forward_factorization
#print axioms ContactCriterion.sweep_at_peg
#print axioms ContactCriterion.sweep_endpoints
#print axioms ContactCriterion.no_common_sweep_tick
#print axioms ContactCriterion.brake_behavior
#print axioms ContactCriterion.braked_endpoint
#print axioms SymbolicMotion.delivered
#print axioms SymbolicMotion.terminal_run
#print axioms SymbolicMotion.recovers_arrival
#print axioms SymbolicMotion.unbounded_wire
#print axioms PrefixContact.no_terminating_pulse_policy
#print axioms PrefixContact.finite_family_depth
#print axioms ActuatorContact.no_finite_dyadic_contact

private def bits (w : List Bool) := String.ofList (w.map fun b => if b then '1' else '0')

def main : IO Unit := do
  let peg := makePeg issued
  let budget := translate ⟨5/4,5/4⟩
  for t in ([1,9/8,5/4] : List ℚ) do
    let f := travel {t,3/2}
    let packet := frame f.wire
    let some (u,atEnd,[]) := fromStream f.arrival packet | throw (IO.userError "invalid frame")
    IO.println s!"t={t}, payload={f.wire}, bits={packet.length}, adjustment={u.power} at scale {u.scale}, terminal={sameValue atEnd peg}, sweep final={sameValue (append f.arrival budget) peg}"
  for t in ([1,65/64] : List ℚ) do
    let f := travel {t,3/2}
    IO.println s!"t={t}, ordinary gap prefix={bits (readWord 8 f.correction)}, positive={decide (1 < f.correction.power)}"
