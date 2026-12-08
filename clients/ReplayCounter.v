From Stdlib Require Import Reals Lra PeanoNat.
From Dense Require Import Game.
From Board Require Import ThreeMoves.
Local Open Scope R_scope.

Example keeping_the_earlier_mark f :
  fits f -> f (9/8) = 4 -> f (orbit (3/2) 7) < 4.
Proof.
  intros fit earlier. rewrite <- earlier.
  destruct rooted_GH as [_ [x7 _]]. rewrite x7.
  apply (increasing f fit); lra.
Qed.

Example half_space_drawing :
  exists f, fits f /\ f (orbit (3/2) 7) = 5/2 /\ f (orbit (3/2) 8) = 33/2 /\
    reverse_after_first (board_payments f) = -13 /\ reverse_after_second (board_payments f) = 15.
Proof.
  destruct (rooted_realization (5/2) ltac:(lra) ltac:(lra)) as [f [fit [halving [silent values]]]].
  exists f. split; [exact fit|]. split; [exact halving|]. split; [rewrite silent; lra|].
  rewrite values. split; unfold reverse_after_first, reverse_after_second; cbn [first middle last]; lra.
Qed.

(* Lift the same drawing in half-spaces. Count whole notches in (start, finish]. *)
Example half_space_drawing_clicks :
  let clicks (start finish : nat) := (finish / 2 - start / 2)%nat in
  ((clicks 24 53, clicks 53 81, clicks 81 108) = (14, 14, 14))%nat.
Proof. reflexivity. Qed.

Example reversing_only_at_G : let s := Pay 14 15 13 in
  total s = 42 /\ reverse_after_first s = -14 /\ alternating s = 12 /\ ~ all_pay s 14.
Proof. cbv [total reverse_after_first alternating all_pay first middle last]; intuition lra. Qed.

Example dark_lamp_opposite_shortfalls :
  (exists f, fits f /\ board_payments f = Pay 13 14 15 /\ reverse_after_first (board_payments f) = -16) /\
  (exists f, fits f /\ board_payments f = Pay 15 14 13 /\ reverse_after_first (board_payments f) = -12).
Proof.
  split.
  - destruct (rooted_realization 1 ltac:(lra) ltac:(lra)) as [f [fit [_ [_ row]]]].
    exists f. split; [exact fit|]. rewrite row. split.
    + f_equal; lra.
    + unfold reverse_after_first. cbn [first middle last]. ring.
  - destruct same_record_opposite_verdicts as [_ [f [fit row]]].
    exists f. split; [exact fit|]. split; [exact row|].
    rewrite row. unfold reverse_after_first. cbn [first middle last]. ring.
Qed.

Example short_move_of_G_reading s p : total s = 3*p -> alternating s = p ->
  (reverse_after_first s < -p <-> first s < p) /\ (-p < reverse_after_first s <-> last s < p).
Proof.
  intros sum count. destruct (proj1 (alternating_record_iff s p) (conj sum count)) as [mid outer].
  unfold reverse_after_first. split; split; intros; lra.
Qed.

(* One verdict on the public record specified by fits, before the lamp replay. *)
Theorem board_must_wait (verdict : option bool) :
  (forall f, fits f ->
    match verdict with
    | None => True
    | Some true => all_pay (board_payments f) 14
    | Some false => ~ all_pay (board_payments f) 14
    end) -> verdict = None.
Proof.
  intro sound. destruct same_record_opposite_verdicts as [[f [F equal]] [g [G unequal]]].
  pose proof (sound f F) as yes. pose proof (sound g G) as no.
  destruct verdict as [[|]|]; [rewrite unequal in no | rewrite equal in yes | reflexivity];
    cbv [all_pay first middle last] in *; intuition lra.
Qed.
