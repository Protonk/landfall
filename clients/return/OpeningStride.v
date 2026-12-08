From Stdlib Require Import ZArith Reals Zfloor Psatz List.
From Dense Require Import Coordinates.
From Bookmark Require Import Rooted.
Import ListNotations.
Local Open Scope R_scope.

Lemma rooted_five_bits :
  map Rooted.halves [0%nat;1%nat;2%nat;3%nat;4%nat] =
  [false;true;false;true;false].
Proof. vm_compute. reflexivity. Qed.

Lemma induced_lift theta :
  1 - phase (1/theta) = -(1/theta) + IZR (Zfloor (1/theta) + 1).
Proof. unfold phase; rewrite plus_IZR; ring. Qed.

Lemma opener_stride theta s t (ticks : Z) :
  0 < theta -> t = s + IZR ticks * theta - 1 ->
  phase (t/theta) = phase (s/theta + (1-phase (1/theta))).
Proof.
  intros pos ->. rewrite induced_lift.
  replace ((s + IZR ticks * theta - 1)/theta) with
    ((s/theta - 1/theta) + IZR ticks) by (field; lra).
  replace (s/theta + (-(1/theta) + IZR (Zfloor (1/theta)+1))) with
    ((s/theta - 1/theta) + IZR (Zfloor (1/theta)+1)) by ring.
  now rewrite !phase_translate.
Qed.

Lemma certified_digits theta :
  1/2 < theta < 3/5 ->
  Zfloor (1/theta) = 1%Z /\
  Zfloor (1/(1/theta-1)) = 1%Z /\
  (2 <= Zfloor (1/(1/(1/theta-1)-1)))%Z.
Proof.
  intros bounds.
  assert (prod : forall x : R, 0 < x -> x*(1/x)=1) by (intros; field; lra).
  pose proof (prod theta ltac:(lra)).
  assert (A : 5/3 < 1/theta < 2).
  { split; nra. }
  pose proof (prod (1/theta-1) ltac:(lra)).
  assert (B : 1 < 1/(1/theta-1) < 3/2).
  { split; nra. }
  repeat split; try (apply Zfloor_eq; simpl; lra).
   pose proof (Zfloor_bound (1/(1/(1/theta-1)-1))).
  pose proof (prod (1/(1/theta-1)-1) ltac:(lra)).
  assert (2 < 1/(1/(1/theta-1)-1)) by nra.
  destruct (Z_le_gt_dec 2 (Zfloor (1/(1/(1/theta-1)-1)))) as [ge|lt].
  - exact ge.
  - assert (Zfloor (1/(1/(1/theta-1)-1)) <= 1)%Z as low by lia.
    apply IZR_le in low; simpl in *; lra.
Qed.
