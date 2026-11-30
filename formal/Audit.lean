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

-- One step, two quotient timings, the depth-two certificate, and finite reassembly.
open Landfall.Division

#check step_spec
#check step_residue
#check current_absorbed
#check current_ignores_wire
#check current_optimum
#check read_before_overwrite
#check repeated_timing
#check delayed_exact
#check prefix_rows
#check quotient_routes
#check correct_on_repeated
#check wrong_iff
#check wrong_on_ten
#check wrong_at_midpoint
#check encoding_injective
#check four_states_required
#check four_reachable_suffice
#check quotient_length
#check final_residue
#check reassembly
#check quotient_and_remainder
#check transcript_injective

#print axioms step_spec
#print axioms step_residue
#print axioms current_absorbed
#print axioms current_ignores_wire
#print axioms current_optimum
#print axioms read_before_overwrite
#print axioms repeated_timing
#print axioms delayed_exact
#print axioms prefix_rows
#print axioms quotient_routes
#print axioms correct_on_repeated
#print axioms wrong_iff
#print axioms wrong_on_ten
#print axioms wrong_at_midpoint
#print axioms encoding_injective
#print axioms four_states_required
#print axioms four_reachable_suffice
#print axioms quotient_length
#print axioms final_residue
#print axioms reassembly
#print axioms quotient_and_remainder
#print axioms transcript_injective

-- The last native bit, the overwritten or held quotient, and the depth-five state counts.
open Landfall.LastBit

#check Reader.run_snoc
#check Reader.address_snoc
#check Reader.address_injective_at_length
#check residual_increment
#check increment_strictAnti
#check score_increment
#check merged_increment_bound
#check exact_states_injective
#check exact_state_count
#check exact_recovers_quotient
#check word_address
#check lower_on_continuations
#check overwrite_trace
#check overwrite_split
#check overwrite_tables
#check target_discrepancy
#check increment_gap
#check overwrite_optimum
#check overwrite_not_exact
#check held_at_cut
#check hold_exact
#check five_signal
#check five_certificate_image
#check seven_certificate_states
#check seven_states_suffice
#check seven_states_required
#check exact_five_needs_32

#print axioms Reader.run_snoc
#print axioms Reader.address_snoc
#print axioms Reader.address_injective_at_length
#print axioms residual_increment
#print axioms increment_strictAnti
#print axioms score_increment
#print axioms merged_increment_bound
#print axioms exact_states_injective
#print axioms exact_state_count
#print axioms exact_recovers_quotient
#print axioms word_address
#print axioms lower_on_continuations
#print axioms overwrite_trace
#print axioms overwrite_split
#print axioms overwrite_tables
#print axioms target_discrepancy
#print axioms increment_gap
#print axioms overwrite_optimum
#print axioms overwrite_not_exact
#print axioms held_at_cut
#print axioms hold_exact
#print axioms five_signal
#print axioms five_certificate_image
#print axioms seven_certificate_states
#print axioms seven_states_suffice
#print axioms seven_states_required
#print axioms exact_five_needs_32

-- Full-grid prices, signed errors at the origin, and the two certificate observers.
#check SixBit.bits_address
#check SixBit.covers_six_bits
#check SixBit.target_residual
#check SixBit.target_zero
#check SixBit.target_zero_iff
#check SixBit.origin_merge
#check SixBit.observer_states
#check SixBit.common_five_labels
#check SixBit.origin_balance
#check SixBit.origin_gap
#check SixBit.forced_errors
#check SixBit.uniform_held_optimum
#check SixBit.exact_origin_optimum
#check SixBit.exact_origin_errors
#check SixBit.marked_words
#check SixBit.marked_table_exact
#check SixBit.marked_balance
#check SixBit.exact_marks_optimum
#check SixBit.first_two_exact_optimum
#check SixBit.uniform_overwrite_optimum
#check SixBit.final_labels_optimum
#check SixBit.every_label_optimum
#check SixBit.hundredth_between
#check SixBit.hundredth_tradeoff

#print axioms SixBit.bits_address
#print axioms SixBit.covers_six_bits
#print axioms SixBit.target_residual
#print axioms SixBit.target_zero
#print axioms SixBit.target_zero_iff
#print axioms SixBit.origin_merge
#print axioms SixBit.observer_states
#print axioms SixBit.common_five_labels
#print axioms SixBit.origin_balance
#print axioms SixBit.origin_gap
#print axioms SixBit.forced_errors
#print axioms SixBit.uniform_held_optimum
#print axioms SixBit.exact_origin_optimum
#print axioms SixBit.exact_origin_errors
#print axioms SixBit.marked_words
#print axioms SixBit.marked_table_exact
#print axioms SixBit.marked_balance
#print axioms SixBit.exact_marks_optimum
#print axioms SixBit.first_two_exact_optimum
#print axioms SixBit.uniform_overwrite_optimum
#print axioms SixBit.final_labels_optimum
#print axioms SixBit.every_label_optimum
#print axioms SixBit.hundredth_between
#print axioms SixBit.hundredth_tradeoff

-- Existing endpoint and density lemmas used by the chronological and sign proofs.
#check LastBit.edge_snoc
#check Eve.edge_strict
#check Eve.native_between

#print axioms LastBit.edge_snoc
#print axioms Eve.edge_strict
#print axioms Eve.native_between

-- Chronological readings and their sharp prices.
#check Voyage.mark_zero
#check Voyage.taken_increment
#check Voyage.next_reading
#check Voyage.merged_readings
#check Voyage.exact_states_injective
#check Voyage.exact_state_count
#check Voyage.voyage_marks
#check Voyage.realized_readings
#check Voyage.final_only_exact
#check Voyage.binding_common_iff
#check Voyage.binding_pinned_iff
#check Voyage.hold_exact
#check Voyage.exact_voyage_witnesses

#print axioms Voyage.mark_zero
#print axioms Voyage.taken_increment
#print axioms Voyage.next_reading
#print axioms Voyage.merged_readings
#print axioms Voyage.exact_states_injective
#print axioms Voyage.exact_state_count
#print axioms Voyage.voyage_marks
#print axioms Voyage.realized_readings
#print axioms Voyage.final_only_exact
#print axioms Voyage.binding_common_iff
#print axioms Voyage.binding_pinned_iff
#print axioms Voyage.hold_exact
#print axioms Voyage.exact_voyage_witnesses

-- Partial fidelity at the origin and quotes along the all-zero voyage.
#check OriginBudget.origin_floor
#check OriginBudget.intermediate_attained
#check OriginBudget.budget_optimum
#check OriginBudget.least_at_hundredth
#check OriginBudget.normalize_zero_voyage
#check OriginBudget.all_zero_quotes_optimum

#print axioms OriginBudget.origin_floor
#print axioms OriginBudget.intermediate_attained
#print axioms OriginBudget.budget_optimum
#print axioms OriginBudget.least_at_hundredth
#print axioms OriginBudget.normalize_zero_voyage
#print axioms OriginBudget.all_zero_quotes_optimum

-- Finite sign names, dyadic values, and simplest midpoints.
#check SignName.eq_of_initial
#check SignName.natIndex_cast
#check SignName.prefix_self
#check SignName.prefix_snoc
#check SignName.initial_of_prefix
#check SignName.compare_parent
#check SignName.vertex_even
#check SignName.vertex_odd
#check SignName.node_even
#check SignName.node_odd
#check SignName.bracket_iff
#check SignName.simplest_midpoint
#check SignName.endpoint_ancestry
#check SignName.node_at_word
#check SignName.sibling_names
#check SignName.zero_extensions
#check SignName.node_length
#check SignName.value_node
#check SignName.value_vertex
#check SignName.native_bracket

#print axioms SignName.eq_of_initial
#print axioms SignName.natIndex_cast
#print axioms SignName.prefix_self
#print axioms SignName.prefix_snoc
#print axioms SignName.initial_of_prefix
#print axioms SignName.compare_parent
#print axioms SignName.vertex_even
#print axioms SignName.vertex_odd
#print axioms SignName.node_even
#print axioms SignName.node_odd
#print axioms SignName.bracket_iff
#print axioms SignName.simplest_midpoint
#print axioms SignName.endpoint_ancestry
#print axioms SignName.node_at_word
#print axioms SignName.sibling_names
#print axioms SignName.zero_extensions
#print axioms SignName.node_length
#print axioms SignName.value_node
#print axioms SignName.value_vertex
#print axioms SignName.native_bracket

-- The square-generated sign path and the ordered-field experiment.
#check SurrealCut.square_walk_brackets
#check SurrealCut.plus_extends_root
#check SurrealCut.root_lt_plus
#check SurrealCut.finite_comparisons
#check SurrealCut.root_matches
#check SurrealCut.plus_matches
#check SurrealCut.vertices_order
#check SurrealCut.root_simplest
#check SurrealCut.unique_at_omega
#check SurrealCut.fixed_wrong_sign_name
#check SurrealCut.infinitesimal_square

#print axioms SurrealCut.square_walk_brackets
#print axioms SurrealCut.plus_extends_root
#print axioms SurrealCut.root_lt_plus
#print axioms SurrealCut.finite_comparisons
#print axioms SurrealCut.root_matches
#print axioms SurrealCut.plus_matches
#print axioms SurrealCut.vertices_order
#print axioms SurrealCut.root_simplest
#print axioms SurrealCut.unique_at_omega
#print axioms SurrealCut.fixed_wrong_sign_name
#print axioms SurrealCut.infinitesimal_square
