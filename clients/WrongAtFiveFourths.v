From Stdlib Require Import Reals Lra Classical_Prop.
From Dense Require Import Coordinates Forcing.
Local Open Scope R_scope.

Theorem missed_payment_at_five_fourths m called f p
  (hm : 1 < m < 2) (legal : reading f) (dense : dense_starts m called)
  (wrong : f (5/4) <> log2 (5/4)) :
  exists n, called n /\ ~ pays_at f m p (orbit m n).
Proof.
  apply NNPP. intro never.
  assert (paid : pays_on f m called p).
  { intros n chosen. apply NNPP. intro fails. apply never. now exists n. }
  destruct (dense_forces_reading m called f p hm legal dense paid) as [_ agrees].
  apply wrong. apply agrees. unfold binade. lra.
Qed.
