import Arithmetic

open Landfall

-- Run with `lake env lean Audit.lean` to see the model assumptions and the axiom reports.
#check canFit_iff
#check Reader.canFit_sixBits_iff
#check sixBit_optimum
#check Reader.tagged_sixBits_exact
#check three_hit_control
#check Probes.discrepancy_target
#check Partition.minimax
#check Partition.admits_optimum_iff
#check Partition.geometric_vertex
#check Partition.two_cell_split
#check sixBit_same_routing

#print axioms canFit_iff
#print axioms Reader.prefix_merge
#print axioms sixBit_optimum
#print axioms Reader.tagged_sixBits_exact
#print axioms three_hit_control
#print axioms Probes.discrepancy_pos
#print axioms Partition.minimax
#print axioms Partition.admits_optimum_iff
#print axioms Partition.geometric_vertex
#print axioms Partition.two_cell_split
#print axioms sixBit_same_routing
