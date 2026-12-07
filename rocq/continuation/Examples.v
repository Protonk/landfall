From Stdlib Require Import List QArith Lia.
From Continuation Require Import HeadAction GapQueries Handoff.
Import ListNotations.
Local Open Scope nat_scope.

(* At sum two the scale is eight. Keep both spellings of the terminal value. *)
Example two_heads :
  (8 * head_action [2%nat] (probe Stop) == 4)%Q /\
  (8 * head_action [1%nat;1%nat] (probe Stop) == 4)%Q /\
  (8 * head_action [2%nat] (probe AppendTwo) == 3)%Q /\
  (8 * head_action [1%nat;1%nat] (probe AppendTwo) == 5)%Q.
Proof. vm_compute; repeat split. Qed.

Example bit_two :
  answer [2] AppendTwo 2 = false /\ answer [1;1] AppendTwo 2 = true.
Proof. split; reflexivity. Qed.

Example sum_two_query : digits [false] = [2] /\ digits [true] = [1;1] /\
  distinguish [false] [true] = Ask AppendTwo 2.
Proof. repeat split. Qed.

(* Two gaps are enough to distinguish left-to-right mask order from the
   least-significant-first numbering of the result bits. *)
Example sum_three_query :
  appended [false;true] = 5 /\ appended [true;false] = 13 /\
  distinguish [false;true] [true;false] = Ask AppendTwo 3.
Proof. repeat split. Qed.

Example sum_one : send (keep_mask 0 0) [1] = [] /\ adequate 1 0 (keep_mask 0 0).
Proof. split; [reflexivity|apply handoff_upper; lia]. Qed.
