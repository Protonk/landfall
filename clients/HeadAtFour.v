From Stdlib Require Import List Lia.
From Continuation Require Import HeadAction GapQueries Handoff.
Import ListNotations.

Theorem four_legal : legal 4 [2; 2] /\ legal 4 [1; 3].
Proof. unfold legal, total. repeat constructor; lia. Qed.

Theorem heads_and_query :
  highest_differing_bit_query (cuts [2; 2]) (cuts [1; 3]) = Ask AppendTwo 4 /\
  fits 4 4 /\ answer [2; 2] AppendTwo 4 = false /\ answer [1; 3] AppendTwo 4 = true.
Proof. vm_compute. repeat constructor. Qed.

Theorem widths_at_four b : (exists p, adequate 4 b p) <-> 3 <= b.
Proof. exact (exact_cost 4 b ltac:(lia)). Qed.
