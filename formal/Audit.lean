import Arithmetic

open Landfall

-- Inspect with `lake env lean Audit.lean`. Replay the project with `lake env leanchecker -v Arithmetic`.
#check canFit_iff
#check tagged_exact
#check Reader.prefix_merge
#check Reader.canFit_sixBits_iff
#check sixBit_optimum
#check Reader.tagged_sixBits_exact
#check three_hit_control
#check Probes.discrepancy_target
#check Probes.loss_strictMono
#check Probes.discrepancy_pos
#check Partition.minimax
#check Partition.admits_optimum_iff
#check Partition.geometric_vertex
#check Partition.two_cell_split
#check sixBit_same_cutBit

#print axioms canFit_iff
#print axioms tagged_exact
#print axioms Reader.prefix_merge
#print axioms Reader.canFit_sixBits_iff
#print axioms sixBit_optimum
#print axioms Reader.tagged_sixBits_exact
#print axioms three_hit_control
#print axioms Probes.discrepancy_target
#print axioms Probes.loss_strictMono
#print axioms Probes.discrepancy_pos
#print axioms Partition.minimax
#print axioms Partition.admits_optimum_iff
#print axioms Partition.geometric_vertex
#print axioms Partition.two_cell_split
#print axioms sixBit_same_cutBit

-- The square carry, the two times at which it is supplied, the stopping criterion, and the rational boundary.
open Landfall.SquareCarry

#check carry_eq_cutBit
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
#check rational_cut_six
#check probe181
#check signal_iff_all
#check signal_after_two_bits
#check signal_iff_native
#check unique_undecided
#check undecided_mantissa
#check wrong_at_each_precision
#check fixed_cut_iff
#check cut_iff_optimal_split
#check target48
#check target48_irrational
#check rational_fit_iff
#check rational_infimum

#print axioms carry_eq_cutBit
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
#print axioms rational_cut_six
#print axioms probe181
#print axioms signal_iff_all
#print axioms signal_after_two_bits
#print axioms signal_iff_native
#print axioms unique_undecided
#print axioms undecided_mantissa
#print axioms wrong_at_each_precision
#print axioms fixed_cut_iff
#print axioms cut_iff_optimal_split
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
#check quotient_eq_cutBit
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
#print axioms quotient_eq_cutBit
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

-- Full-grid optima, signed errors at the origin, and the two certificate observers.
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
#check SquareCarry.edge_strict
#check SquareCarry.native_between

#print axioms LastBit.edge_snoc
#print axioms SquareCarry.edge_strict
#print axioms SquareCarry.native_between

-- Readings before and after an incoming 1, and their sharp error bounds.
#check ReadingPair.mark_zero
#check ReadingPair.taken_increment
#check ReadingPair.next_reading
#check ReadingPair.merged_readings
#check ReadingPair.exact_states_injective
#check ReadingPair.exact_state_count
#check ReadingPair.named_marks
#check ReadingPair.realized_readings
#check ReadingPair.final_only_exact
#check ReadingPair.binding_common_iff
#check ReadingPair.binding_pinned_iff
#check ReadingPair.hold_exact
#check ReadingPair.exact_named_witnesses

#print axioms ReadingPair.mark_zero
#print axioms ReadingPair.taken_increment
#print axioms ReadingPair.next_reading
#print axioms ReadingPair.merged_readings
#print axioms ReadingPair.exact_states_injective
#print axioms ReadingPair.exact_state_count
#print axioms ReadingPair.named_marks
#print axioms ReadingPair.realized_readings
#print axioms ReadingPair.final_only_exact
#print axioms ReadingPair.binding_common_iff
#print axioms ReadingPair.binding_pinned_iff
#print axioms ReadingPair.hold_exact
#print axioms ReadingPair.exact_named_witnesses

-- Partial fidelity at the origin and readings along the all-zero path.
#check OriginBudget.origin_floor
#check OriginBudget.intermediate_attained
#check OriginBudget.budget_optimum
#check OriginBudget.least_at_hundredth
#check OriginBudget.normalize_zero_path
#check OriginBudget.all_zero_readings_optimum

#print axioms OriginBudget.origin_floor
#print axioms OriginBudget.intermediate_attained
#print axioms OriginBudget.budget_optimum
#print axioms OriginBudget.least_at_hundredth
#print axioms OriginBudget.normalize_zero_path
#print axioms OriginBudget.all_zero_readings_optimum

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

-- Log estimates and their differences, squaring, doubling, and the binary address of a pulse word.
#check Pulse.segment_readingPair
#check Pulse.segment_charge
#check Pulse.merged_segment
#check Pulse.translated_segment
#check Pulse.word_length
#check Pulse.take_word
#check Pulse.square_normalized
#check Pulse.double_normalized
#check Pulse.log_normalized
#check Pulse.log_step
#check Pulse.square_word_eq_double
#check Pulse.word_floor
#check Pulse.phaseWord_normalized
#check Pulse.phaseWord_by_squaring
#check Pulse.phaseWord_of_interval
#check Pulse.ratio_at_marks
#check Pulse.ratio_normalized
#check Pulse.reference_log
#check Pulse.agrees_shorter
#check Pulse.powers_le_iff
#check Pulse.powers_lt_iff
#check Pulse.square_word_of_powers

#print axioms Pulse.segment_readingPair
#print axioms Pulse.segment_charge
#print axioms Pulse.merged_segment
#print axioms Pulse.translated_segment
#print axioms Pulse.word_length
#print axioms Pulse.take_word
#print axioms Pulse.square_normalized
#print axioms Pulse.double_normalized
#print axioms Pulse.log_normalized
#print axioms Pulse.log_step
#print axioms Pulse.square_word_eq_double
#print axioms Pulse.word_floor
#print axioms Pulse.phaseWord_normalized
#print axioms Pulse.phaseWord_by_squaring
#print axioms Pulse.phaseWord_of_interval
#print axioms Pulse.ratio_at_marks
#print axioms Pulse.ratio_normalized
#print axioms Pulse.reference_log
#print axioms Pulse.agrees_shorter
#print axioms Pulse.powers_le_iff
#print axioms Pulse.powers_lt_iff
#print axioms Pulse.square_word_of_powers

-- The two named five-bit prefixes and the first missed pulse of each dyadic substitute.
#check NamedRuns.named_ratios
#check NamedRuns.native_eight
#check NamedRuns.overwrite_seven
#check NamedRuns.overwrite_eight
#check NamedRuns.overwrite_horizon
#check NamedRuns.held_tick_six
#check NamedRuns.held_segments
#check NamedRuns.held_first_misses
#check NamedRuns.held_eight
#check NamedRuns.overwrite_can_match_either
#check NamedRuns.held_wrong_lengths

#print axioms NamedRuns.named_ratios
#print axioms NamedRuns.native_eight
#print axioms NamedRuns.overwrite_seven
#print axioms NamedRuns.overwrite_eight
#print axioms NamedRuns.overwrite_horizon
#print axioms NamedRuns.held_tick_six
#print axioms NamedRuns.held_segments
#print axioms NamedRuns.held_first_misses
#print axioms NamedRuns.held_eight
#print axioms NamedRuns.overwrite_can_match_either
#print axioms NamedRuns.held_wrong_lengths

-- State-dependent weights and the first horizon that distinguishes all prefixes.
#check PulseHorizon.reference_bucket
#check PulseHorizon.agrees_iff_bucket
#check PulseHorizon.weighting_iff
#check PulseHorizon.log_ratio_lt_mesh
#check PulseHorizon.bucket_lt_half
#check PulseHorizon.adjacent_ratio
#check PulseHorizon.adjacent_gap
#check PulseHorizon.separates_iff_words
#check PulseHorizon.upper_separates
#check PulseHorizon.first_is_least
#check PulseHorizon.separates_iff_horizon
#check PulseHorizon.horizon_zero
#check PulseHorizon.horizon_bounds
#check PulseHorizon.distinct_states
#check PulseHorizon.states_at_horizon

#print axioms PulseHorizon.reference_bucket
#print axioms PulseHorizon.agrees_iff_bucket
#print axioms PulseHorizon.weighting_iff
#print axioms PulseHorizon.log_ratio_lt_mesh
#print axioms PulseHorizon.bucket_lt_half
#print axioms PulseHorizon.adjacent_ratio
#print axioms PulseHorizon.adjacent_gap
#print axioms PulseHorizon.separates_iff_words
#print axioms PulseHorizon.upper_separates
#print axioms PulseHorizon.first_is_least
#print axioms PulseHorizon.separates_iff_horizon
#print axioms PulseHorizon.horizon_zero
#print axioms PulseHorizon.horizon_bounds
#print axioms PulseHorizon.distinct_states
#print axioms PulseHorizon.states_at_horizon

-- The absolute estimate at the origin and a fixed positive infinitesimal under repeated squaring.
#check PulseControls.origin_estimate_eq
#check PulseControls.origin_bounds
#check PulseControls.origin_words
#check PulseControls.square_above_one
#check PulseControls.above_one_word
#check PulseControls.first_normalization
#check PulseControls.infinitesimal_carries

#print axioms PulseControls.origin_estimate_eq
#print axioms PulseControls.origin_bounds
#print axioms PulseControls.origin_words
#print axioms PulseControls.square_above_one
#print axioms PulseControls.above_one_word
#print axioms PulseControls.first_normalization
#print axioms PulseControls.infinitesimal_carries

-- Arming before the input, the two endpoint estimates, first release, and sound horizons.
#check Release.run_eq_scan
#check Release.scan_append
#check Release.armed_release
#check Release.armed_endpoints
#check Release.ends_snoc
#check Release.first_release_prefix_free
#check Release.installed_sound_iff
#check Release.sound_release
#check Release.design_iff_common
#check Release.one_weighting_iff
#check Release.commonLength_greatest
#check Release.live_at_layer

#print axioms Release.run_eq_scan
#print axioms Release.scan_append
#print axioms Release.armed_release
#print axioms Release.armed_endpoints
#print axioms Release.ends_snoc
#print axioms Release.first_release_prefix_free
#print axioms Release.installed_sound_iff
#print axioms Release.sound_release
#print axioms Release.design_iff_common
#print axioms Release.one_weighting_iff
#print axioms Release.commonLength_greatest
#print axioms Release.live_at_layer

-- The first variable carry, its integer test, and the two outer cylinders.
#check Rising.reference_phase
#check Rising.phase_at_edge
#check Rising.bit_iff
#check Rising.bit_residual
#check Rising.bit_at_prefix
#check Rising.bit_cut
#check Rising.zero_address
#check Rising.waiting_zeros
#check Rising.next_word
#check Rising.depth_five
#check Rising.depth_six_probe
#check Rising.outer_bits

#print axioms Rising.reference_phase
#print axioms Rising.phase_at_edge
#print axioms Rising.bit_iff
#print axioms Rising.bit_residual
#print axioms Rising.bit_at_prefix
#print axioms Rising.bit_cut
#print axioms Rising.zero_address
#print axioms Rising.waiting_zeros
#print axioms Rising.next_word
#print axioms Rising.depth_five
#print axioms Rising.depth_six_probe
#print axioms Rising.outer_bits

-- Full and restricted live populations under the two register schedules.
#check ReleaseRegister.five_then_six
#check ReleaseRegister.all_six_straddle
#check ReleaseRegister.full_gate_sound
#check ReleaseRegister.full_population_bound
#check ReleaseRegister.named_overwrite_sound
#check ReleaseRegister.named_overwrite_bound
#check ReleaseRegister.named_held_sound
#check ReleaseRegister.installed_held_limit
#check ReleaseRegister.named_held_all_horizons

#print axioms ReleaseRegister.five_then_six
#print axioms ReleaseRegister.all_six_straddle
#print axioms ReleaseRegister.full_gate_sound
#print axioms ReleaseRegister.full_population_bound
#print axioms ReleaseRegister.named_overwrite_sound
#print axioms ReleaseRegister.named_overwrite_bound
#print axioms ReleaseRegister.named_held_sound
#print axioms ReleaseRegister.installed_held_limit
#print axioms ReleaseRegister.named_held_all_horizons

-- The outer-cylinder reader, its complete release language, and the inputs it never releases.
#check OuterCylinder.waiting_length
#check OuterCylinder.retained
#check OuterCylinder.live_after_two
#check OuterCylinder.release_language
#check OuterCylinder.completed_injective
#check OuterCylinder.waiting_mark
#check OuterCylinder.outer_release
#check OuterCylinder.outer_sound
#check OuterCylinder.never_releases

#print axioms OuterCylinder.waiting_length
#print axioms OuterCylinder.retained
#print axioms OuterCylinder.live_after_two
#print axioms OuterCylinder.release_language
#print axioms OuterCylinder.completed_injective
#print axioms OuterCylinder.waiting_mark
#print axioms OuterCylinder.outer_release
#print axioms OuterCylinder.outer_sound
#print axioms OuterCylinder.never_releases

-- Fair and logarithmic cylinder weights, their partial sums and limits.
#check ReleaseMass.completed_cylinder
#check ReleaseMass.outer_rooted_total
#check ReleaseMass.fair_partial
#check ReleaseMass.rooted_partial
#check ReleaseMass.rooted_tail_vanishes
#check ReleaseMass.fair_kraft_mass
#check ReleaseMass.rooted_cylinder_mass

#print axioms ReleaseMass.completed_cylinder
#print axioms ReleaseMass.outer_rooted_total
#print axioms ReleaseMass.fair_partial
#print axioms ReleaseMass.rooted_partial
#print axioms ReleaseMass.rooted_tail_vanishes
#print axioms ReleaseMass.fair_kraft_mass
#print axioms ReleaseMass.rooted_cylinder_mass

-- A dyadic shift selected after release and the named one-pulse probes.
#check Registered.address_mod
#check Registered.registered_iff
#check Registered.named_shift_one
#check Registered.overwrite_shift_failure
#check Registered.seven_shifts_agree
#check Registered.held_all_eight_shifts

#print axioms Registered.address_mod
#print axioms Registered.registered_iff
#print axioms Registered.named_shift_one
#print axioms Registered.overwrite_shift_failure
#print axioms Registered.seven_shifts_agree
#print axioms Registered.held_all_eight_shifts

-- Independent pulse-word completions, half-open sum cells, and the carry across the join.
#check Join.phaseWord_iff_cell
#check Join.sums_fill
#check Join.possible_phases
#check Join.certifies_iff_cell
#check Join.can_certify_iff
#check Join.refine_certificate
#check Join.address_add

#print axioms Join.phaseWord_iff_cell
#print axioms Join.sums_fill
#print axioms Join.possible_phases
#print axioms Join.certifies_iff_cell
#print axioms Join.can_certify_iff
#print axioms Join.refine_certificate
#print axioms Join.address_add

-- Calibration on one held release, followed by the two actual releases being spliced.
#check Splice.held_release
#check Splice.held_release_value
#check Splice.calibration_run
#check Splice.calibrated_phase
#check Splice.calibration_ceiling
#check Splice.calibration_control
#check Splice.c_input
#check Splice.c_length
#check Splice.outer_piece
#check Splice.splice_lengths
#check Splice.product_phase
#check Splice.product_phaseWord
#check Splice.product_eight
#check Splice.delivered_eight
#check Splice.component_addresses
#check Splice.joined_addresses
#check Splice.splice_geometry
#check Splice.registered_splices
#check Splice.certified_splice_fails

#print axioms Splice.held_release
#print axioms Splice.held_release_value
#print axioms Splice.calibration_run
#print axioms Splice.calibrated_phase
#print axioms Splice.calibration_ceiling
#print axioms Splice.calibration_control
#print axioms Splice.c_input
#print axioms Splice.c_length
#print axioms Splice.outer_piece
#print axioms Splice.splice_lengths
#print axioms Splice.product_phase
#print axioms Splice.product_phaseWord
#print axioms Splice.product_eight
#print axioms Splice.delivered_eight
#print axioms Splice.component_addresses
#print axioms Splice.joined_addresses
#print axioms Splice.splice_geometry
#print axioms Splice.registered_splices
#print axioms Splice.certified_splice_fails

-- The first common native observation precision certifying the depth-eight splice word.
#check SplicePrecision.input_addresses
#check SplicePrecision.input_intervals
#check SplicePrecision.fourteen_ambiguous
#check SplicePrecision.fifteen_certifies
#check SplicePrecision.first_common_precision
#check SplicePrecision.component_horizons_insufficient
#check SplicePrecision.carries_at_join

#print axioms SplicePrecision.input_addresses
#print axioms SplicePrecision.input_intervals
#print axioms SplicePrecision.fourteen_ambiguous
#print axioms SplicePrecision.fifteen_certifies
#print axioms SplicePrecision.first_common_precision
#print axioms SplicePrecision.component_horizons_insufficient
#print axioms SplicePrecision.carries_at_join

-- Online carry decisions and the paired B+C control.
#check CarryStop.waiting_iff
#check CarryStop.scan_snoc
#check CarryStop.scan_bounds
#check CarryStop.phaseWord_append
#check CarryStop.phaseWord_prefix
#check CarryStop.scan_sound
#check CarryStop.mixed_completions
#check CarryStop.stopping_iff
#check CarryStop.control_words
#check CarryStop.control_stops
#check CarryStop.control_releases

#print axioms CarryStop.waiting_iff
#print axioms CarryStop.scan_snoc
#print axioms CarryStop.scan_bounds
#print axioms CarryStop.phaseWord_append
#print axioms CarryStop.phaseWord_prefix
#print axioms CarryStop.scan_sound
#print axioms CarryStop.mixed_completions
#print axioms CarryStop.stopping_iff
#print axioms CarryStop.control_words
#print axioms CarryStop.control_stops
#print axioms CarryStop.control_releases

-- Reversal on the two wires and the record that this piece was reversed.
#check Reversal.reverse_held_release
#check Reversal.recorded_sum
#check Reversal.native_phase
#check Reversal.native_off_grid
#check Reversal.complement_address
#check Reversal.native_complement
#check Reversal.complementary_interval
#check Reversal.native_sum_interval
#check Reversal.native_never
#check Reversal.native_waits
#check Reversal.delivered_phases
#check Reversal.reversal_addresses
#check Reversal.ninth_pair
#check Reversal.delivered_interval
#check Reversal.delivered_wrap
#check Reversal.delivered_certifies_zero
#check Reversal.ninth_pulse

#print axioms Reversal.reverse_held_release
#print axioms Reversal.recorded_sum
#print axioms Reversal.native_phase
#print axioms Reversal.native_off_grid
#print axioms Reversal.complement_address
#print axioms Reversal.native_complement
#print axioms Reversal.complementary_interval
#print axioms Reversal.native_sum_interval
#print axioms Reversal.native_never
#print axioms Reversal.native_waits
#print axioms Reversal.delivered_phases
#print axioms Reversal.reversal_addresses
#print axioms Reversal.ninth_pair
#print axioms Reversal.delivered_interval
#print axioms Reversal.delivered_wrap
#print axioms Reversal.delivered_certifies_zero
#print axioms Reversal.ninth_pulse

-- Waiting probabilities and whole-word marginals under both finite laws.
#check WaitingLaw.waiting_iff_complement
#check WaitingLaw.independent_counts
#check WaitingLaw.coupled_waits
#check WaitingLaw.waiting_fractions
#check WaitingLaw.wire_marginals

#print axioms WaitingLaw.waiting_iff_complement
#print axioms WaitingLaw.independent_counts
#print axioms WaitingLaw.coupled_waits
#print axioms WaitingLaw.waiting_fractions
#print axioms WaitingLaw.wire_marginals

-- Two bit orders, the one-bit verdict register, and the verdict reread from the turned marks.
#check SixBit.target_gap
#check TwoOrders.layer_law
#check TwoOrders.score_mean
#check TwoOrders.summed_mean
#check TwoOrders.target_mean_gap
#check TwoOrders.summed_error_lower_bound
#check TwoOrders.original_forward
#check TwoOrders.original_odd_counterexample
#check TwoOrders.verdict_eq_event
#check TwoOrders.verdict_probabilities
#check TwoOrders.wire_marginals
#check TwoOrders.phase_from_marks
#check TwoOrders.phase_means
#check TurnedMarks.turn_coordinate
#check TurnedMarks.turn_mark_index
#check TurnedMarks.readBit_turnedMark
#check TurnedMarks.rereads_event
#check TurnedMarks.fromRegister_eq_compareMarks
#check TurnedMarks.matched_probability
#check TurnedMarks.turned_probabilities
#check TurnedMarks.same_wire_reports
#check TurnedMarks.wire_reports_insufficient

#print axioms SixBit.target_gap
#print axioms TwoOrders.layer_law
#print axioms TwoOrders.score_mean
#print axioms TwoOrders.summed_mean
#print axioms TwoOrders.target_mean_gap
#print axioms TwoOrders.summed_error_lower_bound
#print axioms TwoOrders.original_forward
#print axioms TwoOrders.original_odd_counterexample
#print axioms TwoOrders.verdict_eq_event
#print axioms TwoOrders.verdict_probabilities
#print axioms TwoOrders.wire_marginals
#print axioms TwoOrders.phase_from_marks
#print axioms TwoOrders.phase_means
#print axioms TurnedMarks.turn_coordinate
#print axioms TurnedMarks.turn_mark_index
#print axioms TurnedMarks.readBit_turnedMark
#print axioms TurnedMarks.rereads_event
#print axioms TurnedMarks.fromRegister_eq_compareMarks
#print axioms TurnedMarks.matched_probability
#print axioms TurnedMarks.turned_probabilities
#print axioms TurnedMarks.same_wire_reports
#print axioms TurnedMarks.wire_reports_insufficient

-- Two translated departures, the joint law of exact marks, and the observed root bit.
#check Departure.zero_observation
#check Departure.chart_coordinate
#check Departure.relative_index
#check Departure.known_root_address
#check Departure.known_root_verdict
#check Departure.witness_words
#check Departure.witness_marks
#check Departure.collision
#check Departure.no_pair_decoder
#check Departure.children_bijective
#check Departure.fresh_bits
#check Departure.fresh_addresses
#check Departure.fresh_pairs
#check Departure.fresh_events
#check Departure.same_joint_law
#check Departure.fresh_atom
#check Departure.independent_agreement
#check Departure.fresh_probabilities
#check Departure.joint_law_insufficient
#check Departure.departure_coordinate
#check Departure.departureBit_eq
#check Departure.departureBit_verdict
#check Departure.must_distinguish

#print axioms Departure.zero_observation
#print axioms Departure.chart_coordinate
#print axioms Departure.relative_index
#print axioms Departure.known_root_address
#print axioms Departure.known_root_verdict
#print axioms Departure.witness_words
#print axioms Departure.witness_marks
#print axioms Departure.collision
#print axioms Departure.no_pair_decoder
#print axioms Departure.children_bijective
#print axioms Departure.fresh_bits
#print axioms Departure.fresh_addresses
#print axioms Departure.fresh_pairs
#print axioms Departure.fresh_events
#print axioms Departure.same_joint_law
#print axioms Departure.fresh_atom
#print axioms Departure.independent_agreement
#print axioms Departure.fresh_probabilities
#print axioms Departure.joint_law_insufficient
#print axioms Departure.departure_coordinate
#print axioms Departure.departureBit_eq
#print axioms Departure.departureBit_verdict
#print axioms Departure.must_distinguish

-- Known depths, arbitrary translated departures, event masses under finite laws and the saved parity bit.
#check Pulse.address_cons
#check PulseHorizon.index_bijective
#check Suffix.leadingBit_pack
#check Suffix.address_cases
#check Suffix.observe_word
#check Suffix.realized_word
#check Suffix.observe_six
#check Suffix.coordinates
#check Suffix.suffix_coordinate
#check Suffix.reads_suffix
#check Suffix.collision
#check Suffix.mark_fiber
#check Suffix.decidedByMarks_iff
#check Suffix.six_bit_events
#check Suffix.eventMass_of_mark_law
#check Suffix.point_mass_counterexample
#check Suffix.endpoint_coordinate
#check Suffix.departure_parity
#check Suffix.opposite_departure_parity
#check Suffix.first_floor
#check Suffix.recovers_address
#check Suffix.record_necessary
#check Suffix.eventMass_with_parity

#print axioms Pulse.address_cons
#print axioms PulseHorizon.index_bijective
#print axioms Suffix.leadingBit_pack
#print axioms Suffix.address_cases
#print axioms Suffix.observe_word
#print axioms Suffix.realized_word
#print axioms Suffix.observe_six
#print axioms Suffix.coordinates
#print axioms Suffix.suffix_coordinate
#print axioms Suffix.reads_suffix
#print axioms Suffix.collision
#print axioms Suffix.mark_fiber
#print axioms Suffix.decidedByMarks_iff
#print axioms Suffix.six_bit_events
#print axioms Suffix.eventMass_of_mark_law
#print axioms Suffix.point_mass_counterexample
#print axioms Suffix.endpoint_coordinate
#print axioms Suffix.departure_parity
#print axioms Suffix.opposite_departure_parity
#print axioms Suffix.first_floor
#print axioms Suffix.recovers_address
#print axioms Suffix.record_necessary
#print axioms Suffix.eventMass_with_parity

-- Sharp uniform corrections computed from the ordered pair, including the forced value at zero.
#check SuffixResidual.residual_formula
#check SuffixResidual.six_bit_residual
#check SuffixResidual.paired_gap
#check SuffixResidual.gap_decreases
#check SuffixResidual.tolerance_pos
#check SuffixResidual.gap_endpoints
#check SuffixResidual.midpoint_chord_defect
#check SuffixResidual.gap_bound
#check SuffixResidual.midpoint_fits
#check SuffixResidual.origin_targets
#check SuffixResidual.attainable_iff
#check SuffixResidual.forced_origin
#check SuffixResidual.exact_with_parity

#print axioms SuffixResidual.residual_formula
#print axioms SuffixResidual.six_bit_residual
#print axioms SuffixResidual.paired_gap
#print axioms SuffixResidual.gap_decreases
#print axioms SuffixResidual.tolerance_pos
#print axioms SuffixResidual.gap_endpoints
#print axioms SuffixResidual.midpoint_chord_defect
#print axioms SuffixResidual.gap_bound
#print axioms SuffixResidual.midpoint_fits
#print axioms SuffixResidual.origin_targets
#print axioms SuffixResidual.attainable_iff
#print axioms SuffixResidual.forced_origin
#print axioms SuffixResidual.exact_with_parity

-- One-shift window masses, two tests on the same phase, and the depth-d cell law.
#check Registered.read_from_word
#check WindowLaw.windowShift_involutive
#check WindowLaw.phase_cell_iff
#check WindowLaw.cell_at_gridPhase
#check WindowLaw.read_window
#check WindowLaw.read_yes_iff
#check WindowLaw.answer_window
#check WindowLaw.vector_iff
#check WindowLaw.opposite_window
#check WindowLaw.leaves_window
#check WindowLaw.cellTest_eq
#check WindowLaw.yesThenNo_from_word
#check WindowLaw.adjacent_windowMass
#check WindowLaw.opposite_windowMass
#check WindowLaw.windowMass_iff
#check WindowLaw.total_cell_mass
#check WindowLaw.registered_eventMass
#check WindowLaw.source_single_iff
#check WindowLaw.cellTest_mass
#check WindowLaw.cellTest_masses_iff
#check WindowLaw.cellTest_law_iff

#print axioms Registered.read_from_word
#print axioms WindowLaw.windowShift_involutive
#print axioms WindowLaw.phase_cell_iff
#print axioms WindowLaw.cell_at_gridPhase
#print axioms WindowLaw.read_window
#print axioms WindowLaw.read_yes_iff
#print axioms WindowLaw.answer_window
#print axioms WindowLaw.vector_iff
#print axioms WindowLaw.opposite_window
#print axioms WindowLaw.leaves_window
#print axioms WindowLaw.cellTest_eq
#print axioms WindowLaw.yesThenNo_from_word
#print axioms WindowLaw.adjacent_windowMass
#print axioms WindowLaw.opposite_windowMass
#print axioms WindowLaw.windowMass_iff
#print axioms WindowLaw.total_cell_mass
#print axioms WindowLaw.registered_eventMass
#print axioms WindowLaw.source_single_iff
#print axioms WindowLaw.cellTest_mass
#print axioms WindowLaw.cellTest_masses_iff
#print axioms WindowLaw.cellTest_law_iff

-- Four-cell controls on independent draws and on the same draw, calibrated shifts and named releases.
#check CellTests.four_cell_masses
#check CellTests.four_single_masses
#check CellTests.four_independent
#check CellTests.four_same_draw_masses
#check CellTests.calibrated_shifts
#check CellTests.cell_four_shifts
#check CellTests.calibrated_cell_four
#check CellTests.testRelease_from_word
#check CellTests.named_readings
#check CellTests.named_test

#print axioms CellTests.four_cell_masses
#print axioms CellTests.four_single_masses
#print axioms CellTests.four_independent
#print axioms CellTests.four_same_draw_masses
#print axioms CellTests.calibrated_shifts
#print axioms CellTests.cell_four_shifts
#print axioms CellTests.calibrated_cell_four
#print axioms CellTests.testRelease_from_word
#print axioms CellTests.named_readings
#print axioms CellTests.named_test

-- Eight-pulse reports and the last two ordinary bits.
#check Registered.read_address
#check WindowLaw.eventMass_pushforward
#check ClockReports.ordinary_word
#check ClockReports.registered_word
#check ClockReports.pulse_at
#check ClockReports.three_reports
#check ClockReports.named_publication
#check ClockReports.pair_reconstruction
#check ClockReports.control_masses
#check ClockReports.control_reports
#check ClockReports.control_last_three

#print axioms Registered.read_address
#print axioms WindowLaw.eventMass_pushforward
#print axioms ClockReports.ordinary_word
#print axioms ClockReports.registered_word
#print axioms ClockReports.pulse_at
#print axioms ClockReports.three_reports
#print axioms ClockReports.named_publication
#print axioms ClockReports.pair_reconstruction
#print axioms ClockReports.control_masses
#print axioms ClockReports.control_reports
#print axioms ClockReports.control_last_three

-- Doubling, finite reconstruction and the suffix on a physical pulse-driven walk.
#check ClockFold.clock_word
#check ClockFold.clock_address
#check ClockFold.fold_pack
#check ClockFold.doubling_fold
#check ClockFold.registered_tail
#check ClockFold.initial_shift_index
#check ClockFold.registered_drop
#check ClockFold.doubled_mass
#check ClockFold.reconstruct_step
#check ClockFold.levels_reconstruct
#check ClockFold.walk_observation
#check ClockFold.turned_fold
#check ClockFold.log_walk

#print axioms ClockFold.clock_word
#print axioms ClockFold.clock_address
#print axioms ClockFold.fold_pack
#print axioms ClockFold.doubling_fold
#print axioms ClockFold.registered_tail
#print axioms ClockFold.initial_shift_index
#print axioms ClockFold.registered_drop
#print axioms ClockFold.doubled_mass
#print axioms ClockFold.reconstruct_step
#print axioms ClockFold.levels_reconstruct
#print axioms ClockFold.walk_observation
#print axioms ClockFold.turned_fold
#print axioms ClockFold.log_walk

-- The local child rule, probabilities before the draw, and the event read from the two marks afterwards.
#check FreshDraw.shared_edge_charts
#check FreshDraw.child_image
#check FreshDraw.child_reading
#check FreshDraw.local_image
#check FreshDraw.local_fold
#check FreshDraw.sampler_walk
#check FreshDraw.selected_children
#check FreshDraw.seed_probability
#check FreshDraw.word_weights
#check FreshDraw.four_fair_reports
#check FreshDraw.fresh_probability
#check FreshDraw.fair_transport
#check FreshDraw.cell_one_probabilities
#check FreshDraw.actual_prefix
#check FreshDraw.cell_one_from_rule
#check FreshDraw.path_weight_sound
#check FreshDraw.ruleProbability_sound
#check FreshDraw.samplers_govern
#check FreshDraw.second_child_rule
#check FreshDraw.second_given_first
#check FreshDraw.rule_probabilities
#check FreshDraw.transport_from_rule
#check FreshDraw.folded_injective
#check FreshDraw.possible_suffixes
#check FreshDraw.same_preDraw
#check FreshDraw.preDraw_insufficient
#check FreshDraw.first_child_control

#print axioms FreshDraw.shared_edge_charts
#print axioms FreshDraw.child_image
#print axioms FreshDraw.child_reading
#print axioms FreshDraw.local_image
#print axioms FreshDraw.local_fold
#print axioms FreshDraw.sampler_walk
#print axioms FreshDraw.selected_children
#print axioms FreshDraw.seed_probability
#print axioms FreshDraw.word_weights
#print axioms FreshDraw.four_fair_reports
#print axioms FreshDraw.fresh_probability
#print axioms FreshDraw.fair_transport
#print axioms FreshDraw.cell_one_probabilities
#print axioms FreshDraw.actual_prefix
#print axioms FreshDraw.cell_one_from_rule
#print axioms FreshDraw.path_weight_sound
#print axioms FreshDraw.ruleProbability_sound
#print axioms FreshDraw.samplers_govern
#print axioms FreshDraw.second_child_rule
#print axioms FreshDraw.second_given_first
#print axioms FreshDraw.rule_probabilities
#print axioms FreshDraw.transport_from_rule
#print axioms FreshDraw.folded_injective
#print axioms FreshDraw.possible_suffixes
#print axioms FreshDraw.same_preDraw
#print axioms FreshDraw.preDraw_insufficient
#print axioms FreshDraw.first_child_control

-- One logarithmic rule at two departures, through measurement and reuse.
#check FreshDraw.descend_image
#check DepartureMass.departure_total
#check DepartureMass.rooted_intervals
#check DepartureMass.interval_masses
#check DepartureMass.ordinary_share
#check DepartureMass.share_logs
#check DepartureMass.share_separation
#check DepartureMass.subtree_mark
#check DepartureMass.edge_coordinates
#check DepartureMass.same_geometry
#check DepartureMass.geometry_child
#check DepartureMass.descend_geometry
#check DepartureMass.record_distinguishes
#check DepartureMass.no_geometry_decoder
#check DepartureMass.parent_marks
#check DepartureMass.parent_bit_share
#check DepartureMass.native_mass_lt
#check DepartureMass.weight_pos
#check DepartureMass.weights_sum
#check DepartureMass.weight_refinement
#check DepartureMass.split_weights
#check DepartureMass.turned_event_mass
#check DepartureMass.turned_left_probability
#check DepartureMass.reference_mass
#check DepartureMass.reference_two
#check DepartureMass.gate_sound
#check DepartureMass.measured_release
#check DepartureMass.splice_release
#check DepartureMass.merged_two
#check DepartureMass.forgotten_release
#check DepartureMass.zero_charge_one

#print axioms FreshDraw.descend_image
#print axioms DepartureMass.departure_total
#print axioms DepartureMass.rooted_intervals
#print axioms DepartureMass.interval_masses
#print axioms DepartureMass.ordinary_share
#print axioms DepartureMass.share_logs
#print axioms DepartureMass.share_separation
#print axioms DepartureMass.subtree_mark
#print axioms DepartureMass.edge_coordinates
#print axioms DepartureMass.same_geometry
#print axioms DepartureMass.geometry_child
#print axioms DepartureMass.descend_geometry
#print axioms DepartureMass.record_distinguishes
#print axioms DepartureMass.no_geometry_decoder
#print axioms DepartureMass.parent_marks
#print axioms DepartureMass.parent_bit_share
#print axioms DepartureMass.native_mass_lt
#print axioms DepartureMass.weight_pos
#print axioms DepartureMass.weights_sum
#print axioms DepartureMass.weight_refinement
#print axioms DepartureMass.split_weights
#print axioms DepartureMass.turned_event_mass
#print axioms DepartureMass.turned_left_probability
#print axioms DepartureMass.reference_mass
#print axioms DepartureMass.reference_two
#print axioms DepartureMass.gate_sound
#print axioms DepartureMass.measured_release
#print axioms DepartureMass.splice_release
#print axioms DepartureMass.merged_two
#print axioms DepartureMass.forgotten_release
#print axioms DepartureMass.zero_charge_one

-- Exact ratio records, actual releases, and the finite reuse budgets.
#check Registered.lift_gridPhase
#check DepartureMass.gate_sound_of_singletons
#check RatioRecord.initial_share
#check RatioRecord.halves
#check RatioRecord.recover_index
#check RatioRecord.cell_ratio
#check RatioRecord.child_index
#check RatioRecord.indexed_child
#check RatioRecord.native_left
#check RatioRecord.shared_ratios
#check RatioRecord.share_from_record
#check RatioRecord.read_ratio
#check RatioRecord.product_pulses
#check RatioRecord.two_native_01
#check ReleaseReuse.native_sum
#check ReleaseReuse.native_rows
#check ReleaseReuse.pair_grid
#check ReleaseReuse.triple_grid
#check ReleaseReuse.pair_reuse
#check ReleaseReuse.triple_reuse
#check ReleaseReuse.least_pair_precision
#check ReleaseReuse.least_triple_precision
#check ReleaseReuse.installed_release
#check ReleaseReuse.sound_of_reuse
#check ReleaseReuse.pair_installation
#check ReleaseReuse.triple_installation
#check ReleaseReuse.repair_charges
#check ReleaseReuse.sum_runs
#check ReleaseReuse.power_certificates
#check ReleaseReuse.native_products
#check ReleaseReuse.original_splice
#check ReleaseReuse.original_pairs
#check ReleaseReuse.pair_fails_three
#check ReleaseReuse.equal_pair_witnesses
#check ReleaseReuse.words_do_not_certify
#check ReleaseReuse.exact_real_table

#print axioms Registered.lift_gridPhase
#print axioms DepartureMass.gate_sound_of_singletons
#print axioms RatioRecord.initial_share
#print axioms RatioRecord.halves
#print axioms RatioRecord.recover_index
#print axioms RatioRecord.cell_ratio
#print axioms RatioRecord.child_index
#print axioms RatioRecord.indexed_child
#print axioms RatioRecord.native_left
#print axioms RatioRecord.shared_ratios
#print axioms RatioRecord.share_from_record
#print axioms RatioRecord.read_ratio
#print axioms RatioRecord.product_pulses
#print axioms RatioRecord.two_native_01
#print axioms ReleaseReuse.native_sum
#print axioms ReleaseReuse.native_rows
#print axioms ReleaseReuse.pair_grid
#print axioms ReleaseReuse.triple_grid
#print axioms ReleaseReuse.pair_reuse
#print axioms ReleaseReuse.triple_reuse
#print axioms ReleaseReuse.least_pair_precision
#print axioms ReleaseReuse.least_triple_precision
#print axioms ReleaseReuse.installed_release
#print axioms ReleaseReuse.sound_of_reuse
#print axioms ReleaseReuse.pair_installation
#print axioms ReleaseReuse.triple_installation
#print axioms ReleaseReuse.repair_charges
#print axioms ReleaseReuse.sum_runs
#print axioms ReleaseReuse.power_certificates
#print axioms ReleaseReuse.native_products
#print axioms ReleaseReuse.original_splice
#print axioms ReleaseReuse.original_pairs
#print axioms ReleaseReuse.pair_fails_three
#print axioms ReleaseReuse.equal_pair_witnesses
#print axioms ReleaseReuse.words_do_not_certify
#print axioms ReleaseReuse.exact_real_table

-- Native reference pulses from the words and a fixed source catalogue.
#check SourceCatalogue.word_of_sound
#check SourceCatalogue.singleton_entry
#check SourceCatalogue.singleton_word
#check SourceCatalogue.lookup_release
#check SourceCatalogue.installed_lookups
#check SourceCatalogue.read_pair
#check SourceCatalogue.original_two_01
#check SourceCatalogue.counted_pulses
#check SourceCatalogue.counted_releases
#check SourceCatalogue.deep_entry
#check SourceCatalogue.deep_power_tests
#check SourceCatalogue.deep_words
#check SourceCatalogue.deep_triple
#check SourceCatalogue.deep_sound
#check SourceCatalogue.deep_release
#check SourceCatalogue.deep_word
#check SourceCatalogue.no_deep_word_decoder
#check SourceCatalogue.retained_triple

#print axioms SourceCatalogue.word_of_sound
#print axioms SourceCatalogue.singleton_entry
#print axioms SourceCatalogue.singleton_word
#print axioms SourceCatalogue.lookup_release
#print axioms SourceCatalogue.installed_lookups
#print axioms SourceCatalogue.read_pair
#print axioms SourceCatalogue.original_two_01
#print axioms SourceCatalogue.counted_pulses
#print axioms SourceCatalogue.counted_releases
#print axioms SourceCatalogue.deep_entry
#print axioms SourceCatalogue.deep_power_tests
#print axioms SourceCatalogue.deep_words
#print axioms SourceCatalogue.deep_triple
#print axioms SourceCatalogue.deep_sound
#print axioms SourceCatalogue.deep_release
#print axioms SourceCatalogue.deep_word
#print axioms SourceCatalogue.no_deep_word_decoder
#print axioms SourceCatalogue.retained_triple

#check MarkedLayers.mark_nat
#check MarkedLayers.mark_reindex
#check MarkedLayers.layer_eq_iff
#check MarkedLayers.edge_reindex
#check MarkedLayers.child_reindex
#check MarkedLayers.half_shift
#check MarkedLayers.shared_layers
#check MarkedLayers.parent_layers_differ
#check MarkedLayers.parent_attachment
#check MarkedLayers.observed_edge
#check MarkedLayers.shared_observation

#print axioms MarkedLayers.mark_nat
#print axioms MarkedLayers.mark_reindex
#print axioms MarkedLayers.layer_eq_iff
#print axioms MarkedLayers.edge_reindex
#print axioms MarkedLayers.child_reindex
#print axioms MarkedLayers.half_shift
#print axioms MarkedLayers.shared_layers
#print axioms MarkedLayers.parent_layers_differ
#print axioms MarkedLayers.parent_attachment
#print axioms MarkedLayers.observed_edge
#print axioms MarkedLayers.shared_observation

#check RootedTurn.inversion_domain
#check RootedTurn.inversion_ratio
#check RootedTurn.beta_semicircle
#check RootedTurn.beta_turn
#check RootedTurn.scaled_coordinate
#check RootedTurn.height_one
#check RootedTurn.root_values
#check RootedTurn.observed_endpoints
#check RootedTurn.observed_ratio
#check RootedTurn.observed_mass
#check RootedTurn.normalizer_pos
#check RootedTurn.turned_weight_eq
#check RootedTurn.four_ratios
#check RootedTurn.shared_left_weights
#check RootedTurn.rooted_event_mass

#print axioms RootedTurn.inversion_domain
#print axioms RootedTurn.inversion_ratio
#print axioms RootedTurn.beta_semicircle
#print axioms RootedTurn.beta_turn
#print axioms RootedTurn.scaled_coordinate
#print axioms RootedTurn.height_one
#print axioms RootedTurn.root_values
#print axioms RootedTurn.observed_endpoints
#print axioms RootedTurn.observed_ratio
#print axioms RootedTurn.observed_mass
#print axioms RootedTurn.normalizer_pos
#print axioms RootedTurn.turned_weight_eq
#print axioms RootedTurn.four_ratios
#print axioms RootedTurn.shared_left_weights
#print axioms RootedTurn.rooted_event_mass

#check BoundaryLaw.measurable_translate
#check BoundaryLaw.measurable_double
#check BoundaryLaw.measurable_turn
#check BoundaryLaw.cell_mass_eq
#check BoundaryLaw.real_line_null
#check BoundaryLaw.translate_eq_dirac
#check BoundaryLaw.turn_dirac_infinity
#check BoundaryLaw.no_common_invariant
#check BoundaryLaw.no_equivariant_probability
#check BoundaryLaw.two_atoms_probability
#check BoundaryLaw.doubling_turn_control

#print axioms BoundaryLaw.measurable_translate
#print axioms BoundaryLaw.measurable_double
#print axioms BoundaryLaw.measurable_turn
#print axioms BoundaryLaw.cell_mass_eq
#print axioms BoundaryLaw.real_line_null
#print axioms BoundaryLaw.translate_eq_dirac
#print axioms BoundaryLaw.turn_dirac_infinity
#print axioms BoundaryLaw.no_common_invariant
#print axioms BoundaryLaw.no_equivariant_probability
#print axioms BoundaryLaw.two_atoms_probability
#print axioms BoundaryLaw.doubling_turn_control

#check CatalogueControls.deep_segment_any
#check CatalogueControls.layer_two_entry
#check CatalogueControls.layer_two_words
#check CatalogueControls.deep_sound_unrestricted
#check CatalogueControls.layer_two_triple
#check CatalogueControls.retained_triple_fails_on_10
#check CatalogueControls.no_table_retains_on_latest
#check CatalogueControls.zero_deep_sound
#check CatalogueControls.zero_deep_triple_fails
#check CatalogueControls.reference_one
#check CatalogueControls.gate_one_sound
#check CatalogueControls.one_pulse_word
#check CatalogueControls.pair_first_pulse
#check CatalogueControls.no_one_pulse_decoder
#check CatalogueControls.five_segment
#check CatalogueControls.five_reference
#check CatalogueControls.five_sound
#check CatalogueControls.five_words_differ
#check CatalogueControls.mixed_triple_fails
#check CatalogueControls.mixed_release
#check CatalogueControls.mixed_sound
#check CatalogueControls.mixed_triples

#print axioms CatalogueControls.deep_segment_any
#print axioms CatalogueControls.layer_two_entry
#print axioms CatalogueControls.layer_two_words
#print axioms CatalogueControls.deep_sound_unrestricted
#print axioms CatalogueControls.layer_two_triple
#print axioms CatalogueControls.retained_triple_fails_on_10
#print axioms CatalogueControls.no_table_retains_on_latest
#print axioms CatalogueControls.zero_deep_sound
#print axioms CatalogueControls.zero_deep_triple_fails
#print axioms CatalogueControls.reference_one
#print axioms CatalogueControls.gate_one_sound
#print axioms CatalogueControls.one_pulse_word
#print axioms CatalogueControls.pair_first_pulse
#print axioms CatalogueControls.no_one_pulse_decoder
#print axioms CatalogueControls.five_segment
#print axioms CatalogueControls.five_reference
#print axioms CatalogueControls.five_sound
#print axioms CatalogueControls.five_words_differ
#print axioms CatalogueControls.mixed_triple_fails
#print axioms CatalogueControls.mixed_release
#print axioms CatalogueControls.mixed_sound
#print axioms CatalogueControls.mixed_triples

-- Rooted readings, fitted vertices, and the registered marginal observer.
#check CoordinateReading.same_releases
#check CoordinateReading.same_soundness
#check CoordinateReading.zero_step
#check CoordinateReading.zero_padding
#check CoordinateReading.same_mark_iff_padding
#check CoordinateReading.consistent_iff_padding
#check CoordinateReading.lifted_iff
#check CoordinateReading.phase_iff
#check CoordinateReading.consistent_installation
#check CoordinateReading.evaluate_dyadic
#check CoordinateReading.finite_mark_range
#check CoordinateReading.moveFirst_consistent
#check CoordinateReading.unarmed_initial
#check CoordinateReading.moved_tie
#check FittedMarks.saturated
#check FittedMarks.cell_errors
#check FittedMarks.midpoint_loss
#check FittedMarks.midpoint_discrepancy
#check FittedMarks.diagonal_sample
#check FittedMarks.uncovered_right
#check FittedMarks.optimal_errors
#check FittedMarks.vertex_readings
#check FittedMarks.relative_vertices
#check FittedMarks.relative_midpoints
#check ReadingControls.accuracy_changes
#check ReadingControls.probe_fit_changes
#check AnchoredFit.midpoint_mean
#check AnchoredFit.midpoint_labels_can_differ
#check AnchoredFit.capacity_eq
#check AnchoredFit.necessary
#check AnchoredFit.tight_cell
#check AnchoredFit.attain
#check AnchoredFit.admits_iff
#check AnchoredFit.least_tolerance
#check AnchoredFit.placed_vertex
#check AnchoredFit.placed_midpoint
#check ThreeCellClock.D_increasing
#check ThreeCellClock.solution_exists
#check ThreeCellClock.ratios
#check ThreeCellClock.unique_partition
#check ThreeCellClock.minimax
#check ThreeCellClock.solution_unique
#check ThreeCellClock.increasing_fitted_vertices
#check ThreeCellClock.fitted_phases
#check ThreeCellClock.every_optimal_reading
#check ThreeCellClock.unequal_outer_arcs
#check ThreeCellClock.rational_beats_geometric
#check ClockIdentification.normalized
#check ClockIdentification.increasing
#check ClockIdentification.negated_error
#check ClockIdentification.negated_fit
#check ClockIdentification.same_partition_tolerances
#check ClockIdentification.reflected_anchors
#check ClockIdentification.reflected_vertices
#check ClockIdentification.halfway
#check ClockIdentification.signed_grid
#check ClockIdentification.signed_identifies
#check HalfGrid.twice_half
#check HalfGrid.upper_pack
#check HalfGrid.opposite_answer
#check HalfGrid.supplies_levels
#check HalfGrid.reconstructs
#check HalfGrid.first_designated
#check HalfGrid.initial_registration
#check HalfGrid.starting_reports_reconstruct
#check HalfGrid.settings_count
#check HalfGrid.distinct_pegs
#check HalfGrid.complete_word_at_peg
#check PegWitness.antipodal_tail
#check PegWitness.first_report
#check PegWitness.later_reports
#check PegWitness.omitted_pair
#check PegWitness.two_cell_laws
#check PegWitness.peg_lower_bound
#check PegWitness.different_laws
#check PegWitness.reconstruction_lower_bound
#print axioms CoordinateReading.same_releases
#print axioms CoordinateReading.same_soundness
#print axioms CoordinateReading.zero_step
#print axioms CoordinateReading.zero_padding
#print axioms CoordinateReading.same_mark_iff_padding
#print axioms CoordinateReading.consistent_iff_padding
#print axioms CoordinateReading.lifted_iff
#print axioms CoordinateReading.phase_iff
#print axioms CoordinateReading.consistent_installation
#print axioms CoordinateReading.evaluate_dyadic
#print axioms CoordinateReading.finite_mark_range
#print axioms CoordinateReading.moveFirst_consistent
#print axioms CoordinateReading.unarmed_initial
#print axioms CoordinateReading.moved_tie
#print axioms FittedMarks.saturated
#print axioms FittedMarks.cell_errors
#print axioms FittedMarks.midpoint_loss
#print axioms FittedMarks.midpoint_discrepancy
#print axioms FittedMarks.diagonal_sample
#print axioms FittedMarks.uncovered_right
#print axioms FittedMarks.optimal_errors
#print axioms FittedMarks.vertex_readings
#print axioms FittedMarks.relative_vertices
#print axioms FittedMarks.relative_midpoints
#print axioms ReadingControls.accuracy_changes
#print axioms ReadingControls.probe_fit_changes
#print axioms AnchoredFit.midpoint_mean
#print axioms AnchoredFit.midpoint_labels_can_differ
#print axioms AnchoredFit.capacity_eq
#print axioms AnchoredFit.necessary
#print axioms AnchoredFit.tight_cell
#print axioms AnchoredFit.attain
#print axioms AnchoredFit.admits_iff
#print axioms AnchoredFit.least_tolerance
#print axioms AnchoredFit.placed_vertex
#print axioms AnchoredFit.placed_midpoint
#print axioms ThreeCellClock.D_increasing
#print axioms ThreeCellClock.solution_exists
#print axioms ThreeCellClock.ratios
#print axioms ThreeCellClock.unique_partition
#print axioms ThreeCellClock.minimax
#print axioms ThreeCellClock.solution_unique
#print axioms ThreeCellClock.increasing_fitted_vertices
#print axioms ThreeCellClock.fitted_phases
#print axioms ThreeCellClock.every_optimal_reading
#print axioms ThreeCellClock.unequal_outer_arcs
#print axioms ThreeCellClock.rational_beats_geometric
#print axioms ClockIdentification.normalized
#print axioms ClockIdentification.increasing
#print axioms ClockIdentification.negated_error
#print axioms ClockIdentification.negated_fit
#print axioms ClockIdentification.same_partition_tolerances
#print axioms ClockIdentification.reflected_anchors
#print axioms ClockIdentification.reflected_vertices
#print axioms ClockIdentification.halfway
#print axioms ClockIdentification.signed_grid
#print axioms ClockIdentification.signed_identifies
#print axioms HalfGrid.twice_half
#print axioms HalfGrid.upper_pack
#print axioms HalfGrid.opposite_answer
#print axioms HalfGrid.supplies_levels
#print axioms HalfGrid.reconstructs
#print axioms HalfGrid.first_designated
#print axioms HalfGrid.initial_registration
#print axioms HalfGrid.starting_reports_reconstruct
#print axioms HalfGrid.settings_count
#print axioms HalfGrid.distinct_pegs
#print axioms HalfGrid.complete_word_at_peg
#print axioms PegWitness.antipodal_tail
#print axioms PegWitness.first_report
#print axioms PegWitness.later_reports
#print axioms PegWitness.omitted_pair
#print axioms PegWitness.two_cell_laws
#print axioms PegWitness.peg_lower_bound
#print axioms PegWitness.different_laws
#print axioms PegWitness.reconstruction_lower_bound

-- Rational grid endpoints, signed command counts, forward travel, and dyadic approximation.
#check RotationGrid.turn
#check RotationGrid.grid
#check RotationGrid.mem_iff_residue
#check RotationGrid.mem_iff_integer
#check RotationGrid.card_grid
#check RotationGrid.mem_iff_nsmul
#check RotationGrid.mem_iff_den_dvd
#check RotationGrid.grid_le_iff
#check RotationGrid.grid_inf
#check RotationGrid.signedCounts
#check RotationGrid.signed_lift
#check RotationGrid.grid_sup
#check RotationGrid.grid_add
#check RotationGrid.union_grid
#check RotationGrid.mem_union_iff_rational
#check RotationGrid.inverse_by_repetition
#check RotationGrid.eighths_twelfths
#check RotationGrid.twenty_fourth_outside
#check RotationGrid.signed_example
#check RotationGrid.forward_example
#check RotationGrid.third_not_dyadic
#check RotationGrid.thirds
#check RotationGrid.dyadic_approximation

#print axioms RotationGrid.turn
#print axioms RotationGrid.grid
#print axioms RotationGrid.mem_iff_residue
#print axioms RotationGrid.mem_iff_integer
#print axioms RotationGrid.card_grid
#print axioms RotationGrid.mem_iff_nsmul
#print axioms RotationGrid.mem_iff_den_dvd
#print axioms RotationGrid.grid_le_iff
#print axioms RotationGrid.grid_inf
#print axioms RotationGrid.signedCounts
#print axioms RotationGrid.signed_lift
#print axioms RotationGrid.grid_sup
#print axioms RotationGrid.grid_add
#print axioms RotationGrid.union_grid
#print axioms RotationGrid.mem_union_iff_rational
#print axioms RotationGrid.inverse_by_repetition
#print axioms RotationGrid.eighths_twelfths
#print axioms RotationGrid.twenty_fourth_outside
#print axioms RotationGrid.signed_example
#print axioms RotationGrid.forward_example
#print axioms RotationGrid.third_not_dyadic
#print axioms RotationGrid.thirds
#print axioms RotationGrid.dyadic_approximation

-- A multiplicative walk, its counted halvings, and readings with equal strides.
#check CarryClock.step
#check CarryClock.carry
#check CarryClock.orbit
#check CarryClock.turns
#check CarryClock.stride
#check CarryClock.Rooted
#check CarryClock.step_mem
#check CarryClock.orbit_mem
#check CarryClock.step_carry
#check CarryClock.orbit_pow
#check CarryClock.log_mem
#check CarryClock.log_orbit
#check CarryClock.turns_floor
#check CarryClock.turns_eq
#check CarryClock.sum_stride
#check CarryClock.log_stride
#check CarryClock.spread
#check CarryClock.energy
#check CarryClock.energy_eq_iff
#check CarryClock.rate_unique
#check CarryClock.log_passes
#check CarryClock.counted_bound
#check CarryClock.log_energy
#check CarryClock.window
#check CarryClock.equal_strides
#check CarryClock.wrong_figure_exposed
#check CarryClock.rational_factor
#check CarryClock.dense_orbit
#check CarryClock.monotone_reading
#check CarryClock.clock_identified
#check CarryClock.any_rational_figure
#check CarryClock.first_strides
#check CarryClock.two_ticks
#check CarryClock.affine_unequal
#check CarryClock.log_nine_eighths
#check CarryClock.reflected_unequal
#check CarryClock.chord_unequal
#check CarryClock.twelve_ticks
#check CarryClock.seven_twelfths_fails
#check CarryClock.dyadic_marks_force_affine
#check CarryClock.relation_closes
#check CarryClock.never_returns
#check CarryClock.turns_add
#check CarryClock.periodic_carries
#check CarryClock.finite_machine_merges

#print axioms CarryClock.step
#print axioms CarryClock.carry
#print axioms CarryClock.orbit
#print axioms CarryClock.turns
#print axioms CarryClock.stride
#print axioms CarryClock.Rooted
#print axioms CarryClock.step_mem
#print axioms CarryClock.orbit_mem
#print axioms CarryClock.step_carry
#print axioms CarryClock.orbit_pow
#print axioms CarryClock.log_mem
#print axioms CarryClock.log_orbit
#print axioms CarryClock.turns_floor
#print axioms CarryClock.turns_eq
#print axioms CarryClock.sum_stride
#print axioms CarryClock.log_stride
#print axioms CarryClock.spread
#print axioms CarryClock.energy
#print axioms CarryClock.energy_eq_iff
#print axioms CarryClock.rate_unique
#print axioms CarryClock.log_passes
#print axioms CarryClock.counted_bound
#print axioms CarryClock.log_energy
#print axioms CarryClock.window
#print axioms CarryClock.equal_strides
#print axioms CarryClock.wrong_figure_exposed
#print axioms CarryClock.rational_factor
#print axioms CarryClock.dense_orbit
#print axioms CarryClock.monotone_reading
#print axioms CarryClock.clock_identified
#print axioms CarryClock.any_rational_figure
#print axioms CarryClock.first_strides
#print axioms CarryClock.two_ticks
#print axioms CarryClock.affine_unequal
#print axioms CarryClock.log_nine_eighths
#print axioms CarryClock.reflected_unequal
#print axioms CarryClock.chord_unequal
#print axioms CarryClock.twelve_ticks
#print axioms CarryClock.seven_twelfths_fails
#print axioms CarryClock.dyadic_marks_force_affine
#print axioms CarryClock.relation_closes
#print axioms CarryClock.never_returns
#print axioms CarryClock.turns_add
#print axioms CarryClock.periodic_carries
#print axioms CarryClock.finite_machine_merges

#check StrideVariance.mean
#check StrideVariance.variance
#check StrideVariance.variance_nonneg
#check StrideVariance.variance_eq_zero_iff
#check StrideVariance.sqrt_variance_stable
#check StrideVariance.endpoint_cell_bound
#check StrideVariance.cells_certify_positive

#print axioms StrideVariance.mean
#print axioms StrideVariance.variance
#print axioms StrideVariance.variance_nonneg
#print axioms StrideVariance.variance_eq_zero_iff
#print axioms StrideVariance.sqrt_variance_stable
#print axioms StrideVariance.endpoint_cell_bound
#print axioms StrideVariance.cells_certify_positive

-- Fixed-precision point and displacement readings, with their executable dyadic update.
#check AffinePower.matching_difference_iff
#check AffinePower.reading
#check AffinePower.reading_one
#check AffinePower.all_pairs
#check AffinePower.mark
#check AffinePower.mark_eq_reading
#check AffinePower.mark_displacement
#check AffinePower.native_step
#check AffinePower.advance
#check AffinePower.apply_advance
#check AffinePower.advance_zero
#check AffinePower.inexact_at_three_halves

#print axioms AffinePower.matching_difference_iff
#print axioms AffinePower.reading
#print axioms AffinePower.reading_one
#print axioms AffinePower.all_pairs
#print axioms AffinePower.mark
#print axioms AffinePower.mark_eq_reading
#print axioms AffinePower.mark_displacement
#print axioms AffinePower.native_step
#print axioms AffinePower.advance
#print axioms AffinePower.apply_advance
#print axioms AffinePower.advance_zero
#print axioms AffinePower.inexact_at_three_halves

#check SternBrocot.root
#check SternBrocot.Cell.child
#check SternBrocot.Cell.descend
#check SternBrocot.cell
#check SternBrocot.Cell.left
#check SternBrocot.Cell.right
#check SternBrocot.Cell.mediant
#check SternBrocot.Cell.Unimodular
#check SternBrocot.cell_snoc
#check SternBrocot.Cell.Unimodular.child
#check SternBrocot.Cell.Unimodular.descend
#check SternBrocot.unimodular
#check SternBrocot.det
#check SternBrocot.pos
#check SternBrocot.Cell.Unimodular.width
#check SternBrocot.Cell.Unimodular.mediant_mem
#check SternBrocot.Cell.child_ends
#check SternBrocot.Cell.Unimodular.nested
#check SternBrocot.width
#check SternBrocot.mediant_mem
#check SternBrocot.child_ends
#check SternBrocot.left_mem
#check SternBrocot.right_mem
#check SternBrocot.one_sided
#check SternBrocot.EqualChildren
#check SternBrocot.timed_equality_iff
#check SternBrocot.equal_children_force_dyadic
#check SternBrocot.cell_arc
#check SternBrocot.native_mark
#check SternBrocot.cover
#check SternBrocot.equal_children_unique
#check SternBrocot.value
#check SternBrocot.value_cons
#check SternBrocot.value_snoc
#check SternBrocot.value_mem
#check SternBrocot.value_le_of_left_le
#check SternBrocot.questionMark
#check SternBrocot.questionMark_left
#check SternBrocot.questionMark_monotone
#check SternBrocot.questionMark_right
#check SternBrocot.questionMark_equal_children
#check SternBrocot.questionMark_unique
#check SternBrocot.one_sided_lengths
#check SternBrocot.point_and_continuation
#check SternBrocot.log_first_cut
#check SternBrocot.log_not_equal_children
#check SternBrocot.affine_not_equal_children
#check SternBrocot.length_share
#check SternBrocot.count_share
#check SternBrocot.log_share
#check SternBrocot.log_weight
#check SternBrocot.fair_weight
#check SternBrocot.rooted_weight
#check SternBrocot.log_weight_mass
#check SternBrocot.three_weights
#check SternBrocot.farey
#check SternBrocot.tent
#check SternBrocot.farey_iterate
#check SternBrocot.tent_iterate
#check SternBrocot.unit_fraction_counts
#check SternBrocot.Cell.shear
#check SternBrocot.Cell.flip
#check SternBrocot.Cell.shear_child
#check SternBrocot.Cell.flip_child
#check SternBrocot.Cell.shear_descend
#check SternBrocot.Cell.flip_descend
#check SternBrocot.cell_false
#check SternBrocot.cell_true
#check SternBrocot.Cell.shear_ends
#check SternBrocot.Cell.flip_ends
#check SternBrocot.questionMark_shear
#check SternBrocot.questionMark_flip
#check SternBrocot.farey_mem
#check SternBrocot.questionMark_farey
#check SternBrocot.questionMark_farey_iterate
#check SternBrocot.questionMark_unit_fraction
#check SternBrocot.questionMark_gauss
#check SternBrocot.equal_children_fail_carry_clock
#check SternBrocot.questionMark_strides
#check SternBrocot.reciprocalFarey
#check SternBrocot.reciprocalFarey_eq
#check SternBrocot.two_branches
#check SternBrocot.haar_preimages

#print axioms SternBrocot.root
#print axioms SternBrocot.Cell.child
#print axioms SternBrocot.Cell.descend
#print axioms SternBrocot.cell
#print axioms SternBrocot.Cell.left
#print axioms SternBrocot.Cell.right
#print axioms SternBrocot.Cell.mediant
#print axioms SternBrocot.Cell.Unimodular
#print axioms SternBrocot.cell_snoc
#print axioms SternBrocot.Cell.Unimodular.child
#print axioms SternBrocot.Cell.Unimodular.descend
#print axioms SternBrocot.unimodular
#print axioms SternBrocot.det
#print axioms SternBrocot.pos
#print axioms SternBrocot.Cell.Unimodular.width
#print axioms SternBrocot.Cell.Unimodular.mediant_mem
#print axioms SternBrocot.Cell.child_ends
#print axioms SternBrocot.Cell.Unimodular.nested
#print axioms SternBrocot.width
#print axioms SternBrocot.mediant_mem
#print axioms SternBrocot.child_ends
#print axioms SternBrocot.left_mem
#print axioms SternBrocot.right_mem
#print axioms SternBrocot.one_sided
#print axioms SternBrocot.EqualChildren
#print axioms SternBrocot.timed_equality_iff
#print axioms SternBrocot.equal_children_force_dyadic
#print axioms SternBrocot.cell_arc
#print axioms SternBrocot.native_mark
#print axioms SternBrocot.cover
#print axioms SternBrocot.equal_children_unique
#print axioms SternBrocot.value
#print axioms SternBrocot.value_cons
#print axioms SternBrocot.value_snoc
#print axioms SternBrocot.value_mem
#print axioms SternBrocot.value_le_of_left_le
#print axioms SternBrocot.questionMark
#print axioms SternBrocot.questionMark_left
#print axioms SternBrocot.questionMark_monotone
#print axioms SternBrocot.questionMark_right
#print axioms SternBrocot.questionMark_equal_children
#print axioms SternBrocot.questionMark_unique
#print axioms SternBrocot.one_sided_lengths
#print axioms SternBrocot.point_and_continuation
#print axioms SternBrocot.log_first_cut
#print axioms SternBrocot.log_not_equal_children
#print axioms SternBrocot.affine_not_equal_children
#print axioms SternBrocot.length_share
#print axioms SternBrocot.count_share
#print axioms SternBrocot.log_share
#print axioms SternBrocot.log_weight
#print axioms SternBrocot.fair_weight
#print axioms SternBrocot.rooted_weight
#print axioms SternBrocot.log_weight_mass
#print axioms SternBrocot.three_weights
#print axioms SternBrocot.farey
#print axioms SternBrocot.tent
#print axioms SternBrocot.farey_iterate
#print axioms SternBrocot.tent_iterate
#print axioms SternBrocot.unit_fraction_counts
#print axioms SternBrocot.Cell.shear
#print axioms SternBrocot.Cell.flip
#print axioms SternBrocot.Cell.shear_child
#print axioms SternBrocot.Cell.flip_child
#print axioms SternBrocot.Cell.shear_descend
#print axioms SternBrocot.Cell.flip_descend
#print axioms SternBrocot.cell_false
#print axioms SternBrocot.cell_true
#print axioms SternBrocot.Cell.shear_ends
#print axioms SternBrocot.Cell.flip_ends
#print axioms SternBrocot.questionMark_shear
#print axioms SternBrocot.questionMark_flip
#print axioms SternBrocot.farey_mem
#print axioms SternBrocot.questionMark_farey
#print axioms SternBrocot.questionMark_farey_iterate
#print axioms SternBrocot.questionMark_unit_fraction
#print axioms SternBrocot.questionMark_gauss
#print axioms SternBrocot.equal_children_fail_carry_clock
#print axioms SternBrocot.questionMark_strides
#print axioms SternBrocot.reciprocalFarey
#print axioms SternBrocot.reciprocalFarey_eq
#print axioms SternBrocot.two_branches
#print axioms SternBrocot.haar_preimages

-- A rate cell inferred from observed carries.
#check CarryCells.denominator_bound
#check CarryCells.slab
#check CarryCells.endpoint_counts
#check CarryCells.Produces
#check CarryCells.update
#check CarryCells.read
#check CarryCells.threshold_direction
#check CarryCells.read_cell
#check CarryCells.arrival
#check CarryCells.arrival_produces
#check CarryCells.Fits
#check CarryCells.Reproduces
#check CarryCells.extrema
#check CarryCells.candidates
#check CarryCells.interior
#check CarryCells.silent_bit
#check CarryCells.Between
#check CarryCells.exposure_iff
#check CarryCells.first_exposure
#check CarryCells.mediant_first

#print axioms CarryCells.denominator_bound
#print axioms CarryCells.slab
#print axioms CarryCells.endpoint_counts
#print axioms CarryCells.Produces
#print axioms CarryCells.update
#print axioms CarryCells.read
#print axioms CarryCells.threshold_direction
#print axioms CarryCells.read_cell
#print axioms CarryCells.arrival
#print axioms CarryCells.arrival_produces
#print axioms CarryCells.Fits
#print axioms CarryCells.Reproduces
#print axioms CarryCells.extrema
#print axioms CarryCells.candidates
#print axioms CarryCells.interior
#print axioms CarryCells.silent_bit
#print axioms CarryCells.Between
#print axioms CarryCells.exposure_iff
#print axioms CarryCells.first_exposure
#print axioms CarryCells.mediant_first

#check CarryCells.reduced
#check CarryCells.wait
#check CarryCells.refine
#check CarryCells.questionMark_strict
#check CarryCells.qmf_enclosure
#check CarryCells.qmf_prefix
#check CarryCells.prefix_by
#check CarryCells.count
#check CarryCells.count_eq_floor
#check CarryCells.read_of_cell
#check CarryCells.floorBit
#check CarryCells.floorBit_produces
#check CarryCells.either_direction
#check CarryCells.qmf_not_dyadic

#print axioms CarryCells.reduced
#print axioms CarryCells.wait
#print axioms CarryCells.refine
#print axioms CarryCells.questionMark_strict
#print axioms CarryCells.qmf_enclosure
#print axioms CarryCells.qmf_prefix
#print axioms CarryCells.prefix_by
#print axioms CarryCells.count
#print axioms CarryCells.count_eq_floor
#print axioms CarryCells.read_of_cell
#print axioms CarryCells.floorBit
#print axioms CarryCells.floorBit_produces
#print axioms CarryCells.either_direction
#print axioms CarryCells.qmf_not_dyadic

#check CarryRateDigits.run_cell
#check CarryRateDigits.open_run_length
#check CarryRateDigits.withTail
#check CarryRateDigits.nextTail
#check CarryRateDigits.Stage
#check CarryRateDigits.Stage.Valid
#check CarryRateDigits.first
#check CarryRateDigits.Stage.next
#check CarryRateDigits.first_valid
#check CarryRateDigits.Stage.Valid.next
#check CarryRateDigits.stage
#check CarryRateDigits.stage_valid
#check CarryRateDigits.digit_closure
#check CarryRateDigits.convergent_exposure
#check CarryRateDigits.counted_fit

#print axioms CarryRateDigits.run_cell
#print axioms CarryRateDigits.open_run_length
#print axioms CarryRateDigits.withTail
#print axioms CarryRateDigits.nextTail
#print axioms CarryRateDigits.Stage
#print axioms CarryRateDigits.Stage.Valid
#print axioms CarryRateDigits.first
#print axioms CarryRateDigits.Stage.next
#print axioms CarryRateDigits.first_valid
#print axioms CarryRateDigits.Stage.Valid.next
#print axioms CarryRateDigits.stage
#print axioms CarryRateDigits.stage_valid
#print axioms CarryRateDigits.digit_closure
#print axioms CarryRateDigits.convergent_exposure
#print axioms CarryRateDigits.counted_fit

#check CarryCells.observed_candidates
#check CarryCells.threshold_power

#print axioms CarryCells.observed_candidates
#print axioms CarryCells.threshold_power

-- Evaluating completed digit actions and the open carry record.
#check ChangeEvaluation.weight
#check ChangeEvaluation.sign
#check ChangeEvaluation.Action
#check ChangeEvaluation.Action.apply
#check ChangeEvaluation.Action.compose
#check ChangeEvaluation.identity
#check ChangeEvaluation.digit
#check ChangeEvaluation.apply_compose
#check ChangeEvaluation.compose_assoc
#check ChangeEvaluation.ofDigits
#check ChangeEvaluation.ofDigits_append
#check ChangeEvaluation.two_tests
#check ChangeEvaluation.fraction
#check ChangeEvaluation.inverse_branch
#check ChangeEvaluation.conjugate
#check ChangeEvaluation.terminal
#check ChangeEvaluation.binary
#check ChangeEvaluation.prepend
#check ChangeEvaluation.encode
#check ChangeEvaluation.encode_length
#check ChangeEvaluation.address_action
#check ChangeEvaluation.fraction_cell
#check ChangeEvaluation.open_cell
#check ChangeEvaluation.issue_digit
#check ChangeEvaluation.changeCharge
#check ChangeEvaluation.remember
#check ChangeEvaluation.total
#check ChangeEvaluation.total_snoc
#check ChangeEvaluation.total_endpoint
#check ChangeEvaluation.open_total
#check ChangeEvaluation.carry_update
#check ChangeEvaluation.carry_enclosure
#check ChangeEvaluation.ofDigits_injective
#check ChangeEvaluation.split_terminal
#check ChangeEvaluation.half_controls
#check ChangeEvaluation.truncation
#check ChangeEvaluation.CompleteAt
#check ChangeEvaluation.evaluate_report
#check ChangeEvaluation.earned_charge
#check ChangeEvaluation.weightedDigit
#check ChangeEvaluation.alternate_weight
#check ChangeEvaluation.duration_sign
#check ChangeEvaluation.origin_units
#check ChangeEvaluation.duration_of_origin
#check ChangeEvaluation.same_action_iff

#print axioms ChangeEvaluation.weight
#print axioms ChangeEvaluation.sign
#print axioms ChangeEvaluation.Action
#print axioms ChangeEvaluation.Action.apply
#print axioms ChangeEvaluation.Action.compose
#print axioms ChangeEvaluation.identity
#print axioms ChangeEvaluation.digit
#print axioms ChangeEvaluation.apply_compose
#print axioms ChangeEvaluation.compose_assoc
#print axioms ChangeEvaluation.ofDigits
#print axioms ChangeEvaluation.ofDigits_append
#print axioms ChangeEvaluation.two_tests
#print axioms ChangeEvaluation.fraction
#print axioms ChangeEvaluation.inverse_branch
#print axioms ChangeEvaluation.conjugate
#print axioms ChangeEvaluation.terminal
#print axioms ChangeEvaluation.binary
#print axioms ChangeEvaluation.prepend
#print axioms ChangeEvaluation.encode
#print axioms ChangeEvaluation.encode_length
#print axioms ChangeEvaluation.address_action
#print axioms ChangeEvaluation.fraction_cell
#print axioms ChangeEvaluation.open_cell
#print axioms ChangeEvaluation.issue_digit
#print axioms ChangeEvaluation.changeCharge
#print axioms ChangeEvaluation.remember
#print axioms ChangeEvaluation.total
#print axioms ChangeEvaluation.total_snoc
#print axioms ChangeEvaluation.total_endpoint
#print axioms ChangeEvaluation.open_total
#print axioms ChangeEvaluation.carry_update
#print axioms ChangeEvaluation.carry_enclosure
#print axioms ChangeEvaluation.ofDigits_injective
#print axioms ChangeEvaluation.split_terminal
#print axioms ChangeEvaluation.half_controls
#print axioms ChangeEvaluation.truncation
#print axioms ChangeEvaluation.CompleteAt
#print axioms ChangeEvaluation.evaluate_report
#print axioms ChangeEvaluation.earned_charge
#print axioms ChangeEvaluation.weightedDigit
#print axioms ChangeEvaluation.alternate_weight
#print axioms ChangeEvaluation.duration_sign
#print axioms ChangeEvaluation.origin_units
#print axioms ChangeEvaluation.duration_of_origin
#print axioms ChangeEvaluation.same_action_iff

#check ChangeEvaluation.fixed_precision_control
#print axioms ChangeEvaluation.fixed_precision_control

#check ChangeEvaluation.same_complete_action
#print axioms ChangeEvaluation.same_complete_action

-- Minimax reports from two extremes, the two-mark collision in those terms, and a report scored after a continued-fraction prefix.
#check MinimaxReport.Within
#check MinimaxReport.within_iff
#check MinimaxReport.attainable_iff
#check MinimaxReport.forced_report
#check MinimaxReport.pair_within_iff
#check MinimaxReport.Ico_within_iff
#check MinimaxReport.Icc_within_iff
#check MinimaxReport.residualTargets
#check MinimaxReport.residualTargets_eq
#check MinimaxReport.fits_iff_within
#check MinimaxReport.marks_within_iff
#check MinimaxReport.fits_iff_midpoint
#check MinimaxReport.origin_within_iff
#check MinimaxReport.targets_differ
#check MinimaxReport.parity_separates
#check MinimaxReport.prefixValue
#check MinimaxReport.denominator_pos
#check MinimaxReport.transport
#check MinimaxReport.representative_mem
#check MinimaxReport.value_at_representative
#check MinimaxReport.value_at_half
#check MinimaxReport.output_within_iff
#check MinimaxReport.output_representative
#check MinimaxReport.half_within_iff
#check MinimaxReport.half_optimal_iff
#check MinimaxReport.half_loss
#check MinimaxReport.reciprocal_witness

#print axioms MinimaxReport.Within
#print axioms MinimaxReport.within_iff
#print axioms MinimaxReport.attainable_iff
#print axioms MinimaxReport.forced_report
#print axioms MinimaxReport.pair_within_iff
#print axioms MinimaxReport.Ico_within_iff
#print axioms MinimaxReport.Icc_within_iff
#print axioms MinimaxReport.residualTargets
#print axioms MinimaxReport.residualTargets_eq
#print axioms MinimaxReport.fits_iff_within
#print axioms MinimaxReport.marks_within_iff
#print axioms MinimaxReport.fits_iff_midpoint
#print axioms MinimaxReport.origin_within_iff
#print axioms MinimaxReport.targets_differ
#print axioms MinimaxReport.parity_separates
#print axioms MinimaxReport.prefixValue
#print axioms MinimaxReport.denominator_pos
#print axioms MinimaxReport.transport
#print axioms MinimaxReport.representative_mem
#print axioms MinimaxReport.value_at_representative
#print axioms MinimaxReport.value_at_half
#print axioms MinimaxReport.output_within_iff
#print axioms MinimaxReport.output_representative
#print axioms MinimaxReport.half_within_iff
#print axioms MinimaxReport.half_optimal_iff
#print axioms MinimaxReport.half_loss
#print axioms MinimaxReport.reciprocal_witness

-- The midpoint of a cell as a record: decoding, the cut at the mediant, continuation from the report, and the walk by three halves handed on at tick 12.
#check CellMidpoint.decode
#check CellMidpoint.lowestTerms
#check CellMidpoint.decodeCell
#check CellMidpoint.decodeCell_eq
#check CellMidpoint.decode_spec
#check CellMidpoint.midpoint_coprime
#check CellMidpoint.midpoint_num
#check CellMidpoint.midpoint_den
#check CellMidpoint.ends_reduced
#check CellMidpoint.radius
#check CellMidpoint.decode_midpoint
#check CellMidpoint.decodeCell_ends
#check CellMidpoint.decodeCell_midpoint
#check CellMidpoint.decode_det_iff
#check CellMidpoint.midpoint_iff
#check CellMidpoint.cell_within_iff
#check CellMidpoint.denominator_inside
#check CellMidpoint.count_determined
#check CellMidpoint.count_at_mediant
#check CellMidpoint.mediant_passes_iff
#check CellMidpoint.children_det
#check CellMidpoint.children_radius
#check CellMidpoint.midpoint_sub_mediant
#check CellMidpoint.cut
#check CellMidpoint.advance
#check CellMidpoint.follow
#check CellMidpoint.report
#check CellMidpoint.nextCut
#check CellMidpoint.Settled
#check CellMidpoint.Yields
#check CellMidpoint.cut_exact
#check CellMidpoint.cut_unchanged
#check CellMidpoint.cut_children
#check CellMidpoint.advance_unchanged
#check CellMidpoint.advance_children
#check CellMidpoint.settled_cell
#check CellMidpoint.nextCut_midpoint
#check CellMidpoint.cell_prefix
#check CellMidpoint.decode_prefix
#check CellMidpoint.settled_root
#check CellMidpoint.advance_exact
#check CellMidpoint.advance_settled
#check CellMidpoint.follow_exact
#check CellMidpoint.follow_report
#check CellMidpoint.walk_yields
#check CellMidpoint.counts_three_halves
#check CellMidpoint.counts_151_hundredths
#check CellMidpoint.carries_three_halves
#check CellMidpoint.carries_151_hundredths
#check CellMidpoint.feasible_twelve
#check CellMidpoint.report_twelve
#check CellMidpoint.report_twelve_rational
#check CellMidpoint.feasible_seventeen
#check CellMidpoint.feasible_seventeen_151
#check CellMidpoint.report_seventeen
#check CellMidpoint.handoff
#check CellMidpoint.report_omits_tick
#check CellMidpoint.counts_control
#check CellMidpoint.coarser_handoffs

#print axioms CellMidpoint.decode
#print axioms CellMidpoint.lowestTerms
#print axioms CellMidpoint.decodeCell
#print axioms CellMidpoint.decodeCell_eq
#print axioms CellMidpoint.decode_spec
#print axioms CellMidpoint.midpoint_coprime
#print axioms CellMidpoint.midpoint_num
#print axioms CellMidpoint.midpoint_den
#print axioms CellMidpoint.ends_reduced
#print axioms CellMidpoint.radius
#print axioms CellMidpoint.decode_midpoint
#print axioms CellMidpoint.decodeCell_ends
#print axioms CellMidpoint.decodeCell_midpoint
#print axioms CellMidpoint.decode_det_iff
#print axioms CellMidpoint.midpoint_iff
#print axioms CellMidpoint.cell_within_iff
#print axioms CellMidpoint.denominator_inside
#print axioms CellMidpoint.count_determined
#print axioms CellMidpoint.count_at_mediant
#print axioms CellMidpoint.mediant_passes_iff
#print axioms CellMidpoint.children_det
#print axioms CellMidpoint.children_radius
#print axioms CellMidpoint.midpoint_sub_mediant
#print axioms CellMidpoint.cut
#print axioms CellMidpoint.advance
#print axioms CellMidpoint.follow
#print axioms CellMidpoint.report
#print axioms CellMidpoint.nextCut
#print axioms CellMidpoint.Settled
#print axioms CellMidpoint.Yields
#print axioms CellMidpoint.cut_exact
#print axioms CellMidpoint.cut_unchanged
#print axioms CellMidpoint.cut_children
#print axioms CellMidpoint.advance_unchanged
#print axioms CellMidpoint.advance_children
#print axioms CellMidpoint.settled_cell
#print axioms CellMidpoint.nextCut_midpoint
#print axioms CellMidpoint.cell_prefix
#print axioms CellMidpoint.decode_prefix
#print axioms CellMidpoint.settled_root
#print axioms CellMidpoint.advance_exact
#print axioms CellMidpoint.advance_settled
#print axioms CellMidpoint.follow_exact
#print axioms CellMidpoint.follow_report
#print axioms CellMidpoint.walk_yields
#print axioms CellMidpoint.counts_three_halves
#print axioms CellMidpoint.counts_151_hundredths
#print axioms CellMidpoint.carries_three_halves
#print axioms CellMidpoint.carries_151_hundredths
#print axioms CellMidpoint.feasible_twelve
#print axioms CellMidpoint.report_twelve
#print axioms CellMidpoint.report_twelve_rational
#print axioms CellMidpoint.feasible_seventeen
#print axioms CellMidpoint.feasible_seventeen_151
#print axioms CellMidpoint.report_seventeen
#print axioms CellMidpoint.handoff
#print axioms CellMidpoint.report_omits_tick
#print axioms CellMidpoint.counts_control
#print axioms CellMidpoint.coarser_handoffs

-- The midpoint of the carry receiver's cell at every tick: the forced report, the decoder, and continuation from the report.
#check CarryCellMidpoint.midpoint
#check CarryCellMidpoint.decodeCell_midpoint_read
#check CarryCellMidpoint.midpoint_within_iff
#check CarryCellMidpoint.midpoint_forced
#check CarryCellMidpoint.reproduces_add
#check CarryCellMidpoint.follow_midpoint
#check CarryCellMidpoint.walk_follow_midpoint

#print axioms CarryCellMidpoint.midpoint
#print axioms CarryCellMidpoint.decodeCell_midpoint_read
#print axioms CarryCellMidpoint.midpoint_within_iff
#print axioms CarryCellMidpoint.midpoint_forced
#print axioms CarryCellMidpoint.reproduces_add
#print axioms CarryCellMidpoint.follow_midpoint
#print axioms CarryCellMidpoint.walk_follow_midpoint

-- The forced report in a monotone reading. Mediant cuts, dyadic marks and the arrivals of the walk, each with the reading given and with the marks given. Three readings on one cell, the next cut, and completed digits.
#check MinimaxReading.reading_within_iff
#check MinimaxReading.reading_attainable_iff
#check MinimaxReading.reading_forced
#check MinimaxReading.figure_within_iff
#check MinimaxReading.timed_defect
#check MinimaxReading.arcs_le_mean_iff
#check MinimaxReading.marks_bound
#check MinimaxReading.marks_optimal_iff
#check MinimaxReading.dyadic_forced
#check MinimaxReading.forced_halvings_unique
#check MinimaxReading.lifted
#check MinimaxReading.lifted_succ
#check MinimaxReading.lifted_log
#check MinimaxReading.stride_nonneg
#check MinimaxReading.strides_optimal_iff
#check MinimaxReading.log_arrivals_optimal
#check MinimaxReading.optimal_arrivals_force_log
#check MinimaxReading.log_arrival_forced
#check MinimaxReading.forced_arrivals_force_log
#check MinimaxReading.mediant_forced_iff
#check MinimaxReading.mediant_forced_iff_timed
#check MinimaxReading.children_attainable_iff
#check MinimaxReading.equalChildren_iff
#check MinimaxReading.forced_cuts_unique
#check MinimaxReading.length_forced
#check MinimaxReading.mediant_length_within_iff
#check MinimaxReading.length_cut_forced_iff
#check MinimaxReading.questionMark_forced
#check MinimaxReading.questionMark_figure
#check MinimaxReading.logFigure
#check MinimaxReading.logFigure_reading
#check MinimaxReading.logFigure_mem
#check MinimaxReading.log_forced
#check MinimaxReading.logFigure_irrational
#check MinimaxReading.log_cut_not_forced
#check MinimaxReading.logFigure_shared
#check MinimaxReading.three_reports
#check MinimaxReading.passes_iff_forced
#check MinimaxReading.fits_forced
#check MinimaxReading.action_forced
#check MinimaxReading.composed_report
#check MinimaxReading.fraction_forced
#check MinimaxReading.fraction_mediant
#check MinimaxReading.one_digit

#print axioms MinimaxReading.reading_within_iff
#print axioms MinimaxReading.reading_attainable_iff
#print axioms MinimaxReading.reading_forced
#print axioms MinimaxReading.figure_within_iff
#print axioms MinimaxReading.timed_defect
#print axioms MinimaxReading.arcs_le_mean_iff
#print axioms MinimaxReading.marks_bound
#print axioms MinimaxReading.marks_optimal_iff
#print axioms MinimaxReading.dyadic_forced
#print axioms MinimaxReading.forced_halvings_unique
#print axioms MinimaxReading.lifted
#print axioms MinimaxReading.lifted_succ
#print axioms MinimaxReading.lifted_log
#print axioms MinimaxReading.stride_nonneg
#print axioms MinimaxReading.strides_optimal_iff
#print axioms MinimaxReading.log_arrivals_optimal
#print axioms MinimaxReading.optimal_arrivals_force_log
#print axioms MinimaxReading.log_arrival_forced
#print axioms MinimaxReading.forced_arrivals_force_log
#print axioms MinimaxReading.mediant_forced_iff
#print axioms MinimaxReading.mediant_forced_iff_timed
#print axioms MinimaxReading.children_attainable_iff
#print axioms MinimaxReading.equalChildren_iff
#print axioms MinimaxReading.forced_cuts_unique
#print axioms MinimaxReading.length_forced
#print axioms MinimaxReading.mediant_length_within_iff
#print axioms MinimaxReading.length_cut_forced_iff
#print axioms MinimaxReading.questionMark_forced
#print axioms MinimaxReading.questionMark_figure
#print axioms MinimaxReading.logFigure
#print axioms MinimaxReading.logFigure_reading
#print axioms MinimaxReading.logFigure_mem
#print axioms MinimaxReading.log_forced
#print axioms MinimaxReading.logFigure_irrational
#print axioms MinimaxReading.log_cut_not_forced
#print axioms MinimaxReading.logFigure_shared
#print axioms MinimaxReading.three_reports
#print axioms MinimaxReading.passes_iff_forced
#print axioms MinimaxReading.fits_forced
#print axioms MinimaxReading.action_forced
#print axioms MinimaxReading.composed_report
#print axioms MinimaxReading.fraction_forced
#print axioms MinimaxReading.fraction_mediant
#print axioms MinimaxReading.one_digit

#check CircuitInterface.blocks
#check CircuitInterface.digits
#check CircuitInterface.cuts
#check CircuitInterface.cuts_blocks
#check CircuitInterface.blocks_cuts
#check CircuitInterface.digit_sum
#check CircuitInterface.scaled
#check CircuitInterface.scaled_eq
#check CircuitInterface.indexWidth
#check CircuitInterface.answer
#check CircuitInterface.answer_spec
#check CircuitInterface.unused_index
#check CircuitInterface.exists_query
#check CircuitInterface.Handoff
#check CircuitInterface.Handoff.Correct
#check CircuitInterface.record_injective
#check CircuitInterface.handoff_lower
#check CircuitInterface.keepMask
#check CircuitInterface.keepMask_correct
#check CircuitInterface.two_position_controls

#print axioms CircuitInterface.blocks
#print axioms CircuitInterface.digits
#print axioms CircuitInterface.cuts
#print axioms CircuitInterface.cuts_blocks
#print axioms CircuitInterface.blocks_cuts
#print axioms CircuitInterface.digit_sum
#print axioms CircuitInterface.scaled
#print axioms CircuitInterface.scaled_eq
#print axioms CircuitInterface.indexWidth
#print axioms CircuitInterface.answer
#print axioms CircuitInterface.answer_spec
#print axioms CircuitInterface.unused_index
#print axioms CircuitInterface.exists_query
#print axioms CircuitInterface.Handoff
#print axioms CircuitInterface.Handoff.Correct
#print axioms CircuitInterface.record_injective
#print axioms CircuitInterface.handoff_lower
#print axioms CircuitInterface.keepMask
#print axioms CircuitInterface.keepMask_correct
#print axioms CircuitInterface.two_position_controls

#check PrefixParity.prefixXor
#check PrefixParity.empty_mod_eight
#check PrefixParity.selectors_adjacent
#check PrefixParity.reflected_bit
#check PrefixParity.answer_true_prefix
#check PrefixParity.answer_bit_two
#check PrefixParity.answer_bits
#check PrefixParity.queryAtGap
#check PrefixParity.first_gap_separates
#check PrefixParity.exists_gap_query
#check PrefixParity.fixed_handoff_iff
#check PrefixParity.orientation_three

#print axioms PrefixParity.prefixXor
#print axioms PrefixParity.empty_mod_eight
#print axioms PrefixParity.selectors_adjacent
#print axioms PrefixParity.reflected_bit
#print axioms PrefixParity.answer_true_prefix
#print axioms PrefixParity.answer_bit_two
#print axioms PrefixParity.answer_bits
#print axioms PrefixParity.queryAtGap
#print axioms PrefixParity.first_gap_separates
#print axioms PrefixParity.exists_gap_query
#print axioms PrefixParity.fixed_handoff_iff
#print axioms PrefixParity.orientation_three

#check ParityMenu.state
#check ParityMenu.state_zero
#check ParityMenu.state_succ
#check ParityMenu.gaps
#check ParityMenu.state_gaps
#check ParityMenu.gaps_state
#check ParityMenu.state_flip
#check ParityMenu.menu_surjective
#check ParityMenu.handoff_iff
#check ParityScan.balanced
#check ParityScan.balanced_eq_scanl
#check ContinuationMenu.answer_at_gap
#check ContinuationMenu.answer_menu_surjective
#check ContinuationMenu.answer_menu_iff
#check ContinuationMenu.empty_handoff_iff
#check ContinuationMenu.scanAnswer
#check ContinuationMenu.scanAnswer_eq_answer

#print axioms ParityMenu.state
#print axioms ParityMenu.state_zero
#print axioms ParityMenu.state_succ
#print axioms ParityMenu.gaps
#print axioms ParityMenu.state_gaps
#print axioms ParityMenu.gaps_state
#print axioms ParityMenu.state_flip
#print axioms ParityMenu.menu_surjective
#print axioms ParityMenu.handoff_iff
#print axioms ParityScan.balanced
#print axioms ParityScan.balanced_eq_scanl
#print axioms ContinuationMenu.answer_at_gap
#print axioms ContinuationMenu.answer_menu_surjective
#print axioms ContinuationMenu.answer_menu_iff
#print axioms ContinuationMenu.empty_handoff_iff
#print axioms ContinuationMenu.scanAnswer
#print axioms ContinuationMenu.scanAnswer_eq_answer

#check ExposureDeadline.factor_mem
#check ExposureDeadline.power_ne
#check ExposureDeadline.log_apart
#check ExposureDeadline.log_gap
#check ExposureDeadline.figure_gap
#check ExposureDeadline.figure_deadline
#check ExposureDeadline.passing_tick_le

#print axioms ExposureDeadline.factor_mem
#print axioms ExposureDeadline.power_ne
#print axioms ExposureDeadline.log_apart
#print axioms ExposureDeadline.log_gap
#print axioms ExposureDeadline.figure_gap
#print axioms ExposureDeadline.figure_deadline
#print axioms ExposureDeadline.passing_tick_le

#check CarryClock.orbit_phase
#check CarryClock.dense_multiples
#check ChaseWitnesses.interval_drift
#check ChaseWitnesses.long_windows_force_rate
#check ChaseWitnesses.committed_arrivals
#check ConsecutiveCopies.firstPiece
#check ConsecutiveCopies.lifted
#check ConsecutiveCopies.uniform_rotation_visit
#check ConsecutiveCopies.long_runs_force_reading
#check ConsecutiveCopies.bend
#check ConsecutiveCopies.rival
#check ConsecutiveCopies.three_arrivals
#check ConsecutiveCopies.halving_endpoint_counterexample

#print axioms CarryClock.orbit_phase
#print axioms CarryClock.dense_multiples
#print axioms ChaseWitnesses.interval_drift
#print axioms ChaseWitnesses.long_windows_force_rate
#print axioms ChaseWitnesses.committed_arrivals
#print axioms ConsecutiveCopies.firstPiece
#print axioms ConsecutiveCopies.lifted
#print axioms ConsecutiveCopies.uniform_rotation_visit
#print axioms ConsecutiveCopies.long_runs_force_reading
#print axioms ConsecutiveCopies.bend
#print axioms ConsecutiveCopies.rival
#print axioms ConsecutiveCopies.three_arrivals
#print axioms ConsecutiveCopies.halving_endpoint_counterexample

#check ConsecutiveCopies.lifted_succ
#check ConsecutiveCopies.log_lifted
#check MovePassage.copies
#check MovePassage.mem_copies
#check MovePassage.strikes
#check MovePassage.reached
#check MovePassage.reached_iff
#check MovePassage.allReached
#check MovePassage.allReached_iff
#check MovePassage.exact_span_iff
#check MovePassage.forward_lift
#check MovePassage.oneCopyPeg
#check MovePassage.moveStrikes
#check MovePassage.move_reached_iff
#check MovePassage.ArmedFromEachMark
#check MovePassage.span_settled_iff
#check MovePassage.Tag
#check MovePassage.Tag.moves
#check MovePassage.HalvingGap
#check MovePassage.ReturnRecord
#check MovePassage.ReturnRecord.SpanExact
#check MovePassage.ReturnRecord.Settles
#check MovePassage.returnRecord
#check MovePassage.return_span_iff
#check MovePassage.return_settled_iff
#check MovePassage.each_move_of_exact_H
#check MovePassage.SettledReturn
#check MovePassage.exact_of_settled_return
#check MovePassage.settled_blocks_force_reading
#check SilentPassage.upperBend
#check SilentPassage.upperReading
#check SilentPassage.upper_agrees
#check SilentPassage.upper_installed
#check SilentPassage.middle_inputs
#check SilentPassage.actual_returns
#check SilentPassage.twoCopyPeg
#check SilentPassage.finish_at_two_copy_peg
#check SilentPassage.same_span_passages
#check SilentPassage.common_return
#check SilentPassage.middle_pegs
#check SilentPassage.witnessRow
#check SilentPassage.three_rows
#check SilentPassage.no_return_decoder

#print axioms ConsecutiveCopies.lifted_succ
#print axioms ConsecutiveCopies.log_lifted
#print axioms MovePassage.copies
#print axioms MovePassage.mem_copies
#print axioms MovePassage.strikes
#print axioms MovePassage.reached
#print axioms MovePassage.reached_iff
#print axioms MovePassage.allReached
#print axioms MovePassage.allReached_iff
#print axioms MovePassage.exact_span_iff
#print axioms MovePassage.forward_lift
#print axioms MovePassage.oneCopyPeg
#print axioms MovePassage.moveStrikes
#print axioms MovePassage.move_reached_iff
#print axioms MovePassage.ArmedFromEachMark
#print axioms MovePassage.span_settled_iff
#print axioms MovePassage.Tag
#print axioms MovePassage.Tag.moves
#print axioms MovePassage.HalvingGap
#print axioms MovePassage.ReturnRecord
#print axioms MovePassage.ReturnRecord.SpanExact
#print axioms MovePassage.ReturnRecord.Settles
#print axioms MovePassage.returnRecord
#print axioms MovePassage.return_span_iff
#print axioms MovePassage.return_settled_iff
#print axioms MovePassage.each_move_of_exact_H
#print axioms MovePassage.SettledReturn
#print axioms MovePassage.exact_of_settled_return
#print axioms MovePassage.settled_blocks_force_reading
#print axioms SilentPassage.upperBend
#print axioms SilentPassage.upperReading
#print axioms SilentPassage.upper_agrees
#print axioms SilentPassage.upper_installed
#print axioms SilentPassage.middle_inputs
#print axioms SilentPassage.actual_returns
#print axioms SilentPassage.twoCopyPeg
#print axioms SilentPassage.finish_at_two_copy_peg
#print axioms SilentPassage.same_span_passages
#print axioms SilentPassage.common_return
#print axioms SilentPassage.middle_pegs
#print axioms SilentPassage.witnessRow
#print axioms SilentPassage.three_rows
#print axioms SilentPassage.no_return_decoder

#check DenseChecks.DenselyChecked
#check DenseChecks.Recognizes
#check DenseChecks.irrational_of_dense
#check DenseChecks.lifted_le
#check DenseChecks.hops_after
#check DenseChecks.hops_before
#check DenseChecks.dense_checks_force_rate
#check DenseChecks.dense_checks_force_marks
#check DenseChecks.dense_checks_force_reading
#check DenseChecks.spaced_runs_dense
#check DenseChecks.spaced_runs_force_reading
#check DenseChecks.alternate_checks_force_reading
#check DenseChecks.wrong_reading_fails_on_interval
#check DenseChecks.wrong_reading_fails_in_every_window
#check DenseChecks.tent
#check DenseChecks.tents
#check DenseChecks.tentedLog
#check DenseChecks.tentedLog_stride
#check DenseChecks.gap_admits_rival
#check DenseChecks.recognizes_iff_dense
#check DenseChecks.bounded_runs_admit_rival
#check DenseChecks.endpoint_tests_admit_rival
#check DenseChecks.halved_ends_admit_rival
#check DenseChecks.rival_pays_between_halvings
#check DenseChecks.halving_pairs_do_not_recognize

#print axioms DenseChecks.DenselyChecked
#print axioms DenseChecks.Recognizes
#print axioms DenseChecks.irrational_of_dense
#print axioms DenseChecks.lifted_le
#print axioms DenseChecks.hops_after
#print axioms DenseChecks.hops_before
#print axioms DenseChecks.dense_checks_force_rate
#print axioms DenseChecks.dense_checks_force_marks
#print axioms DenseChecks.dense_checks_force_reading
#print axioms DenseChecks.spaced_runs_dense
#print axioms DenseChecks.spaced_runs_force_reading
#print axioms DenseChecks.alternate_checks_force_reading
#print axioms DenseChecks.wrong_reading_fails_on_interval
#print axioms DenseChecks.wrong_reading_fails_in_every_window
#print axioms DenseChecks.tent
#print axioms DenseChecks.tents
#print axioms DenseChecks.tentedLog
#print axioms DenseChecks.tentedLog_stride
#print axioms DenseChecks.gap_admits_rival
#print axioms DenseChecks.recognizes_iff_dense
#print axioms DenseChecks.bounded_runs_admit_rival
#print axioms DenseChecks.endpoint_tests_admit_rival
#print axioms DenseChecks.halved_ends_admit_rival
#print axioms DenseChecks.rival_pays_between_halvings
#print axioms DenseChecks.halving_pairs_do_not_recognize

#check DenseReturns.settled_returns_force_reading
#check DenseReturns.settled_openings_force_reading

#print axioms DenseReturns.settled_returns_force_reading
#print axioms DenseReturns.settled_openings_force_reading

#check RotationVisits.uniform_rotation_visit
#check CheckSchedules.HasRun
#check CheckSchedules.open_dense_hasRun
#check CheckSchedules.recognizes_of_long_runs
#check CheckSchedules.recognizing_residual
#check HalvingVisits.spaced_openings_dense
#check DenseReturns.alternate_calls_force_reading
#check FreshWindows.FitsFresh
#check FreshWindows.fitsFresh_iff_cell

#print axioms RotationVisits.uniform_rotation_visit
#print axioms CheckSchedules.HasRun
#print axioms CheckSchedules.open_dense_hasRun
#print axioms CheckSchedules.recognizes_of_long_runs
#print axioms CheckSchedules.recognizing_residual
#print axioms HalvingVisits.spaced_openings_dense
#print axioms DenseReturns.alternate_calls_force_reading
#print axioms FreshWindows.FitsFresh
#print axioms FreshWindows.fitsFresh_iff_cell

#check DependentControl.existsUnique_multiplier
#check DependentControl.multiplier
#check DependentControl.multiplier_spec
#check DependentControl.stride_irrational
#check DependentControl.relation
#check DependentControl.polynomial_relation
#check DependentControl.recognizes_iff_dense
#check DependentControl.no_carry_predictor
#check DependentControl.multiplier_bounds
#check DayComparison.advance_difference
#check DayComparison.compare_displacement_word
#check DayComparison.carryAndAdvance
#check DayComparison.four_bit_stride
#check DayComparison.two_move_witness
#check DayComparison.no_carry_advance_judge
#check DayComparison.return_comparison
#check DayComparison.silent_decrease_of_HG
#check DayComparison.retained_decrease
#check DayComparison.peak
#check DayComparison.bracket_peak
#check DayComparison.strict_maximum
#check DayComparison.exp_half_stride

#print axioms DependentControl.existsUnique_multiplier
#print axioms DependentControl.multiplier
#print axioms DependentControl.multiplier_spec
#print axioms DependentControl.stride_irrational
#print axioms DependentControl.relation
#print axioms DependentControl.polynomial_relation
#print axioms DependentControl.recognizes_iff_dense
#print axioms DependentControl.no_carry_predictor
#print axioms DependentControl.multiplier_bounds
#print axioms DayComparison.advance_difference
#print axioms DayComparison.compare_displacement_word
#print axioms DayComparison.carryAndAdvance
#print axioms DayComparison.four_bit_stride
#print axioms DayComparison.two_move_witness
#print axioms DayComparison.no_carry_advance_judge
#print axioms DayComparison.return_comparison
#print axioms DayComparison.silent_decrease_of_HG
#print axioms DayComparison.retained_decrease
#print axioms DayComparison.peak
#print axioms DayComparison.bracket_peak
#print axioms DayComparison.strict_maximum
#print axioms DayComparison.exp_half_stride

#check BookmarkReceiver.factor
#check BookmarkReceiver.Opening
#check BookmarkReceiver.start
#check BookmarkReceiver.Opening.hear
#check BookmarkReceiver.orderedRatio
#check BookmarkReceiver.Cell
#check BookmarkReceiver.above
#check BookmarkReceiver.Cell.bisect
#check BookmarkReceiver.logCell
#check BookmarkReceiver.Pair
#check BookmarkReceiver.bookmark
#check BookmarkReceiver.Pair.hear
#check BookmarkReceiver.Verdict
#check BookmarkReceiver.Pair.verdict
#check BookmarkReceiver.Handoff
#check BookmarkReceiver.Handoff.hear
#check BookmarkReceiver.Handoff.winner
#check BookmarkReceiver.Pair.undecided_iff
#check BookmarkReceiver.above_iff
#check BookmarkReceiver.logCell_spec
#check BookmarkReceiver.signed_difference
#check HalvingBookmarks.rootAt
#check HalvingBookmarks.rootAt_cast
#check HalvingBookmarks.Halves
#check HalvingBookmarks.report
#check HalvingBookmarks.report_of_gap
#check HalvingBookmarks.moveAt
#check HalvingBookmarks.endpoint
#check HalvingBookmarks.endpoint_band
#check HalvingBookmarks.public_report
#check HalvingBookmarks.turns_at_report
#check HalvingBookmarks.later_bookmark
#check HalvingBookmarks.openingAt
#check HalvingBookmarks.opening_spec
#check HalvingBookmarks.opening_width_tendsto
#check HalvingBookmarks.pairAt
#check HalvingBookmarks.pair_record
#check HalvingBookmarks.distinct_positions
#check HalvingBookmarks.bookmarked_ratio
#check HalvingBookmarks.no_tie
#check HalvingBookmarks.verdict_sound
#check HalvingBookmarks.verdict_eventually
#check HalvingBookmarks.compare_bookmarks
#check BookmarkTrace.hg_bounds
#check BookmarkTrace.saved
#check BookmarkTrace.selectAfterGHH
#check BookmarkTrace.worked_handoff
#check BookmarkTrace.fourth_certificate
#check BookmarkTrace.publicPrefix
#check BookmarkTrace.opposite_histories

#print axioms BookmarkReceiver.factor
#print axioms BookmarkReceiver.Opening
#print axioms BookmarkReceiver.start
#print axioms BookmarkReceiver.Opening.hear
#print axioms BookmarkReceiver.orderedRatio
#print axioms BookmarkReceiver.Cell
#print axioms BookmarkReceiver.above
#print axioms BookmarkReceiver.Cell.bisect
#print axioms BookmarkReceiver.logCell
#print axioms BookmarkReceiver.Pair
#print axioms BookmarkReceiver.bookmark
#print axioms BookmarkReceiver.Pair.hear
#print axioms BookmarkReceiver.Verdict
#print axioms BookmarkReceiver.Pair.verdict
#print axioms BookmarkReceiver.Handoff
#print axioms BookmarkReceiver.Handoff.hear
#print axioms BookmarkReceiver.Handoff.winner
#print axioms BookmarkReceiver.Pair.undecided_iff
#print axioms BookmarkReceiver.above_iff
#print axioms BookmarkReceiver.logCell_spec
#print axioms BookmarkReceiver.signed_difference
#print axioms HalvingBookmarks.rootAt
#print axioms HalvingBookmarks.rootAt_cast
#print axioms HalvingBookmarks.Halves
#print axioms HalvingBookmarks.report
#print axioms HalvingBookmarks.report_of_gap
#print axioms HalvingBookmarks.moveAt
#print axioms HalvingBookmarks.endpoint
#print axioms HalvingBookmarks.endpoint_band
#print axioms HalvingBookmarks.public_report
#print axioms HalvingBookmarks.turns_at_report
#print axioms HalvingBookmarks.later_bookmark
#print axioms HalvingBookmarks.openingAt
#print axioms HalvingBookmarks.opening_spec
#print axioms HalvingBookmarks.opening_width_tendsto
#print axioms HalvingBookmarks.pairAt
#print axioms HalvingBookmarks.pair_record
#print axioms HalvingBookmarks.distinct_positions
#print axioms HalvingBookmarks.bookmarked_ratio
#print axioms HalvingBookmarks.no_tie
#print axioms HalvingBookmarks.verdict_sound
#print axioms HalvingBookmarks.verdict_eventually
#print axioms HalvingBookmarks.compare_bookmarks
#print axioms BookmarkTrace.hg_bounds
#print axioms BookmarkTrace.saved
#print axioms BookmarkTrace.selectAfterGHH
#print axioms BookmarkTrace.worked_handoff
#print axioms BookmarkTrace.fourth_certificate
#print axioms BookmarkTrace.publicPrefix
#print axioms BookmarkTrace.opposite_histories

#check BookmarkTrace.fourth_report_with_saved_log
#print axioms BookmarkTrace.fourth_report_with_saved_log

#check NativeCycle.step
#check NativeCycle.halving
#check NativeCycle.step_mem
#check NativeCycle.step_at_seam
#check NativeCycle.position
#check NativeCycle.project
#check NativeCycle.step_eq_project
#check NativeCycle.rounding_ratio
#check NativeCycle.phase_error
#check NativeCycle.below_three_halves_iff
#check NativeCycle.orbit
#check NativeCycle.repeats
#check NativeCycle.visitsBelow
#check NativeCycle.reading
#check NativeCycle.halvings
#check NativeCycle.reading_three_halves
#check NativeCycle.cycle_product
#check NativeCycle.three_halves_error
#check NativeCycle.sixteenths_lap
#check NativeCycle.sixteenths_counts
#check NativeCycle.rank_rotation
#check NativeCycle.image_lapKeys
#check NativeCycle.visitsBelow_eq_lapKeys

#print axioms NativeCycle.step
#print axioms NativeCycle.halving
#print axioms NativeCycle.step_mem
#print axioms NativeCycle.step_at_seam
#print axioms NativeCycle.position
#print axioms NativeCycle.project
#print axioms NativeCycle.step_eq_project
#print axioms NativeCycle.rounding_ratio
#print axioms NativeCycle.phase_error
#print axioms NativeCycle.below_three_halves_iff
#print axioms NativeCycle.orbit
#print axioms NativeCycle.repeats
#print axioms NativeCycle.visitsBelow
#print axioms NativeCycle.reading
#print axioms NativeCycle.halvings
#print axioms NativeCycle.reading_three_halves
#print axioms NativeCycle.cycle_product
#print axioms NativeCycle.three_halves_error
#print axioms NativeCycle.sixteenths_lap
#print axioms NativeCycle.sixteenths_counts
#print axioms NativeCycle.rank_rotation
#print axioms NativeCycle.image_lapKeys
#print axioms NativeCycle.visitsBelow_eq_lapKeys

#check Landfall.CircuitInterface.exact_cost
#print axioms Landfall.CircuitInterface.exact_cost

#check Landfall.CompleteRecord.decoder_iff_same_answers
#print axioms Landfall.CompleteRecord.decoder_iff_same_answers
#check Landfall.CompleteRecord.stopped_eq_iff_word_eq
#print axioms Landfall.CompleteRecord.stopped_eq_iff_word_eq
#check Landfall.CompleteRecord.read_stopped_correct
#print axioms Landfall.CompleteRecord.read_stopped_correct
#check Landfall.CompleteRecord.stopped_cost
#print axioms Landfall.CompleteRecord.stopped_cost
#check Landfall.PrefixParity.first_differing_gap_separates
#print axioms Landfall.PrefixParity.first_differing_gap_separates

#check Landfall.ThreeMoveReplay.alternating_record_iff
#print axioms Landfall.ThreeMoveReplay.alternating_record_iff
#check Landfall.ThreeMoveReplay.two_move_deficit
#print axioms Landfall.ThreeMoveReplay.two_move_deficit
#check Landfall.ThreeMoveReplay.first_reversal_iff
#print axioms Landfall.ThreeMoveReplay.first_reversal_iff
#check Landfall.ThreeMoveReplay.second_reversal_iff
#print axioms Landfall.ThreeMoveReplay.second_reversal_iff
#check Landfall.ThreeMoveReplay.rooted_GH
#print axioms Landfall.ThreeMoveReplay.rooted_GH
#check Landfall.ThreeMoveReplay.total_of_fits
#print axioms Landfall.ThreeMoveReplay.total_of_fits
#check Landfall.ThreeMoveReplay.rooted_realization
#print axioms Landfall.ThreeMoveReplay.rooted_realization
#check Landfall.ThreeMoveReplay.possible_hidden_marks_iff
#print axioms Landfall.ThreeMoveReplay.possible_hidden_marks_iff
#check Landfall.ThreeMoveReplay.same_record_opposite_verdicts
#print axioms Landfall.ThreeMoveReplay.same_record_opposite_verdicts
