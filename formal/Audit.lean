import Arithmetic

open Landfall

-- Inspect with `lake env lean Audit.lean`. Replay the project with `lake env leanchecker -v Arithmetic`.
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

-- Eve's input, its delivery interfaces, the stopping criterion, and the rational boundary.
open Landfall.Eve

#check carry_eq_route
#check carry_iff_square
#check prefix_certificate
#check all_suffixes
#check wordCarry_eq
#check terminal_zero
#check early_exact
#check late_iff
#check late_optimum
#check late_with_last_bit
#check midpoint_exact
#check probe91
#check impostor_six
#check probe181
#check signal_iff_all
#check signal_after_two_bits
#check signal_iff_native
#check unique_undecided
#check undecided_mantissa
#check wrong_at_each_precision
#check fixed_cut_iff
#check routing_iff_optimal_split
#check target48
#check target48_irrational
#check rational_fit_iff
#check rational_infimum

#print axioms carry_eq_route
#print axioms carry_iff_square
#print axioms prefix_certificate
#print axioms all_suffixes
#print axioms wordCarry_eq
#print axioms terminal_zero
#print axioms early_exact
#print axioms late_iff
#print axioms late_optimum
#print axioms late_with_last_bit
#print axioms midpoint_exact
#print axioms probe91
#print axioms impostor_six
#print axioms probe181
#print axioms signal_iff_all
#print axioms signal_after_two_bits
#print axioms signal_iff_native
#print axioms unique_undecided
#print axioms undecided_mantissa
#print axioms wrong_at_each_precision
#print axioms fixed_cut_iff
#print axioms routing_iff_optimal_split
#print axioms target48
#print axioms target48_irrational
#print axioms rational_fit_iff
#print axioms rational_infimum
