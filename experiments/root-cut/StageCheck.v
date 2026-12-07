From Stdlib Require Import List Bool Arith Lia.
From RootCut Require Import Root Circuit.
Import ListNotations.

Definition stage_input w q r (d : digit) i :=
  if i <? w then Nat.testbit q i else
  if i <? 2*w+1 then Nat.testbit r (i-w) else
  if i =? 2*w+1 then snd d else fst d.
Definition all_digits : list digit := [(false,false); (false,true); (true,false); (true,true)].
Definition stage_test w q r d :=
  let input := stage_input w q r d in let g := root_stage w in
  let a := advance (q*q+r) d in let root := Nat.sqrt a in
  Bool.eqb (eval input (emitted g)) (Nat.odd root) &&
  (word_value input (next_q g) =? root) &&
  (word_value input (next_r g) =? a-root*root).
Definition stage_table w :=
  forallb (fun q => forallb (fun r => forallb (stage_test w q r) all_digits)
                     (seq 0 (2*q+1))) (seq 0 (2^w)).
Lemma bounded_stages : forallb stage_table (seq 0 5) = true.
Proof. vm_compute; reflexivity. Qed.

Theorem restoring_gates w q r d : w<5 -> q<2^w -> r<=2*q ->
  let g := root_stage w in let input := stage_input w q r d in
  let a := advance (q*q+r) d in let root := Nat.sqrt a in
  eval input (emitted g) = Nat.odd root /\
  word_value input (next_q g) = root /\ word_value input (next_r g) = a-root*root.
Proof.
  intros hw hq hr. pose proof (every_below _ _ bounded_stages w hw) as table.
  unfold stage_table in table; apply every_below with (i:=q) in table; [|exact hq].
  apply every_below with (i:=r) in table; [|lia]. rewrite forallb_forall in table.
  specialize (table d ltac:(destruct d as [[] []]; cbn; auto)).
  unfold stage_test in table; rewrite !andb_true_iff, Bool.eqb_true_iff, !Nat.eqb_eq in table.
  cbv zeta; tauto.
Qed.

Example second_edge_equality :
  rising_edge 4 2 = rising_edge 5 2 /\
  read_saved (rising_edge 4 2) zero_digit = false /\
  let eq_wire := snd (next_flags (root_stage 2)) in
  let after_zero a := let s := full_edge a 2 in
    eval (stage_input 2 (full_q s) (full_r s) zero_digit) eq_wire in
  (after_zero 4, after_zero 5) = (false,true).
Proof. repeat split. Qed.
