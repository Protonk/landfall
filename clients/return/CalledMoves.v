From Stdlib Require Import Reals Lra.
From Dense Require Import Game Coordinates Forcing.
Local Open Scope R_scope.

Definition credit f m n :=
  f (step m (orbit m n)) - f (orbit m n) + turn (carry m (orbit m n)).

Theorem covered_recognition f m (called : nat -> Prop)
  (hm : 1 < m < 2) (legal : reading f) (dense : dense_starts m called)
  (records : forall n, called n ->
     credit f m n = first_piece f m \/
     exists i, (n = i \/ n = S i) /\
       first_piece f m <= credit f m i /\ first_piece f m <= credit f m (S i) /\
       credit f m i + credit f m (S i) = 2 * first_piece f m) :
  first_piece f m = log2 m /\ forall x, binade x -> f x = log2 x.
Proof.
  apply (dense_forces_reading m called f (first_piece f m) hm legal dense).
  intros n call. change (credit f m n = first_piece f m).
  destruct (records n call) as [single | [i [[-> | ->] [lo [hi total]]]]]; lra.
Qed.
