From Stdlib Require Import List Arith.
From Continuation Require Import HeadAction GapQueries Handoff.

Theorem fixed_width s b (positive : 1 <= s) :
  (exists p, adequate s b p) <-> s - 1 <= b.
Proof. exact (exact_cost s b positive). Qed.

Theorem continue_apart xs ys (size : length xs = length ys) (distinct : xs <> ys) :
  let q := highest_differing_bit_query xs ys in
  index q <= S (S (length xs)) /\ fits (S (length xs)) (index q) /\
  answer (digits xs) (selector q) (index q) <> answer (digits ys) (selector q) (index q).
Proof. exact (highest_differing_bit_separates xs ys size distinct). Qed.

Theorem heads n h g (lh : legal (S n) h) (lg : legal (S n) g) :
  ((forall e j, fits (S n) j -> answer h e j = answer g e j) <-> h = g).
Proof. exact (same_answers n h g lh lg). Qed.
