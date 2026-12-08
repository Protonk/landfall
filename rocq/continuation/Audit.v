From Stdlib Require Import List QArith.
From Continuation Require Import HeadAction GapQueries Handoff CompleteRecord Examples.
Import ListNotations.
Local Open Scope nat_scope.

Check two_heads.
Print Assumptions two_heads.
Check bit_two.
Print Assumptions bit_two.
Check scaled_action.
Print Assumptions scaled_action.
Check padded_bit.
Print Assumptions padded_bit.
Check digits_legal.
Print Assumptions digits_legal.
Check digits_cuts.
Print Assumptions digits_cuts.
Check cuts_digits.
Print Assumptions cuts_digits.
Check appended_injective.
Print Assumptions appended_injective.
Check distinguish_correct.
Print Assumptions distinguish_correct.
Check head_separator.
Print Assumptions head_separator.
Check same_answers.
Print Assumptions same_answers.
Check record_injective.
Print Assumptions record_injective.
Check handoff_lower.
Print Assumptions handoff_lower.
Check handoff_upper.
Print Assumptions handoff_upper.
Check exact_cost.
Print Assumptions exact_cost.
Check sum_one.
Print Assumptions sum_one.
Check sum_two_query.
Print Assumptions sum_two_query.
Check sum_three_query.
Print Assumptions sum_three_query.

Check highest_differing_bit_separates.
Print Assumptions highest_differing_bit_separates.

Check decoder_iff_same_answers.
Print Assumptions decoder_iff_same_answers.
Check read_stopped_correct.
Print Assumptions read_stopped_correct.
Check stopped_cost.
Print Assumptions stopped_cost.
