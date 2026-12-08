From Stdlib Require Import Reals PeanoNat Lia Lra.
Local Open Scope R_scope.

Inductive Side := Left | Right.

Definition beyond (side : Side) (r : nat) (x : R) :=
  match side with Left => x < - INR r | Right => INR r < x end.

Definition Outside (r : nat) (x : R) := beyond Left r x \/ beyond Right r x.

Definition Eventually (p : nat -> Prop) :=
  exists N : nat, (0 < N)%nat /\ forall t, (N <= t)%nat -> p t.

Definition Escapes (x : nat -> R) := forall r, Eventually (fun t => Outside r (x t)).
Definition AtEnd (side : Side) (x : nat -> R) :=
  forall r, Eventually (fun t => beyond side r (x t)).
Definition AtFinite (a : R) (x : nat -> R) :=
  forall eps, 0 < eps -> Eventually (fun t => a - eps < x t < a + eps).

Local Lemma eventually_both (p q : nat -> Prop) :
  Eventually p -> Eventually q -> Eventually (fun t => p t /\ q t).
Proof.
  intros [i [ipos pi]] [j [_ qj]]. exists (Nat.max i j). split; [lia|].
  intros t late. split; [apply pi | apply qj]; lia.
Qed.

(* Fix the direction before asking for a cutoff. Peg zero reads the sign. *)
Theorem signed_end_iff (x : nat -> R) (escape : Escapes x) (side : Side) :
  AtEnd side x <-> Eventually (fun t => beyond side 0 (x t)).
Proof.
  split; [intro h; exact (h 0%nat)|]. intros sign r.
  destruct (eventually_both _ _ sign (escape r)) as [N [pos tail]].
  exists N. split; [exact pos|]. intros t late.
  destruct (tail t late) as [hs [hl | hr]]; destruct side;
    cbn [beyond INR] in *; pose proof (pos_INR r); lra.
Qed.

Theorem escape_excludes_finite (x : nat -> R) (escape : Escapes x) (a : R) :
  ~ AtFinite a x.
Proof.
  intro near. destruct (INR_archimed 1 (Rabs a + 1) Rlt_0_1) as [r wide].
  destruct (eventually_both _ _ (escape r) (near 1 Rlt_0_1)) as [N [_ tail]].
  pose proof (Rle_abs a). pose proof (Rle_abs (-a)) as neg. rewrite Rabs_Ropp in neg.
  destruct (tail N (Nat.le_refl N)) as [[hl | hr] [lo hi]]; unfold beyond in *; lra.
Qed.

(* Tick one reports one. The sign reverses at each subsequent tick. *)
Definition opening (t : nat) : R :=
  if Nat.eqb (t mod 2) 0 then - INR t else INR t.

Theorem opening_threshold (r t : nat) : Outside r (opening t) <-> (r < t)%nat.
Proof.
  unfold Outside, beyond, opening. pose proof (pos_INR r). pose proof (pos_INR t).
  destruct (Nat.eqb (t mod 2) 0); split.
  - intros [hl | hr]; apply INR_lt; lra.
  - intro h. left. apply lt_INR in h. lra.
  - intros [hl | hr]; apply INR_lt; lra.
  - intro h. right. now apply lt_INR.
Qed.

Example ticks_three_to_five : ~ Outside 3 (opening 3) /\
  beyond Left 3 (opening 4) /\ beyond Right 3 (opening 5).
Proof.
  change (~ (INR 3 < - INR 3 \/ INR 3 < INR 3) /\ - INR 4 < - INR 3 /\ INR 3 < INR 5).
  cbn [INR]. lra.
Qed.

Theorem opening_witness (r : nat) :
  forall t, (r + 1 <= t)%nat -> Outside r (opening t).
Proof. intros t late. apply opening_threshold. lia. Qed.

Theorem opening_escapes : Escapes opening.
Proof. intro r. exists (r + 1)%nat. split; [lia | apply opening_witness]. Qed.

Theorem opening_late_pair (r N : nat) :
  exists t, (N < t)%nat /\ beyond Left r (opening t) /\ beyond Right r (opening (t + 1)).
Proof.
  set (t := ((N + r + 1) * 2)%nat).
  assert (even : (t mod 2 = 0)%nat) by apply Nat.Div0.mod_mul.
  assert (odd : ((t + 1) mod 2 = 1)%nat) by now rewrite Nat.Div0.add_mod, even.
  exists t. split; [unfold t; lia|]. unfold beyond, opening. rewrite even, odd. split.
  - apply Ropp_lt_contravar, lt_INR. unfold t. lia.
  - apply lt_INR. unfold t. lia.
Qed.

Theorem opening_no_signed_end (side : Side) : ~ AtEnd side opening.
Proof.
  intro endpoint. destruct (endpoint 0%nat) as [N [_ sign]].
  destruct (opening_late_pair 0 N) as [t [late [hl hr]]]. destruct side.
  - specialize (sign (t + 1)%nat ltac:(lia)). cbn [beyond INR] in sign, hr. lra.
  - specialize (sign t ltac:(lia)). cbn [beyond INR] in sign, hl. lra.
Qed.
