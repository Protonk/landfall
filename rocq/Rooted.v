From Stdlib Require Import QArith Qminmax List Bool Lqa.
From Bookmark Require Import Receiver.
Import ListNotations.
Local Open Scope Q_scope.

(* All move indices and coordinates in this file belong to the verifier. *)
Definition carry x := Qle_bool 2 ((3#2) * x).
Definition move x := if carry x then Qred ((3#4) * x) else Qred ((3#2) * x).
Fixpoint position n : Q :=
  match n with O => 1 | S i => move (position i) end.
Definition halves n := carry (position n).
Definition arrival n := position (S n).

Definition next n t := match t with G => S n | H => S (S n) end.
Definition genuine n t :=
  match t with
  | G => halves (S n)
  | H => negb (halves (S n)) && halves (S (S n))
  end.

Fixpoint matches n ts :=
  match ts with
  | [] => true
  | t :: rest => genuine n t && matches (next n t) rest
  end.
Definition after n ts := fold_left next ts n.

Lemma position_band n : 1 <= position n < 2.
Proof.
  induction n as [|n IH]; [cbn [position]; split; lra|].
  cbn [position]; unfold move.
  destruct (carry (position n)) eqn:E; rewrite Qred_correct;
    unfold carry in E.
  - apply Qle_bool_iff in E. split; lra.
  - assert (~ 2 <= (3#2) * position n) by (intro Hle; apply Qle_bool_iff in Hle; congruence).
    split; lra.
Qed.

Lemma closing_band n : halves n = true -> 1 <= arrival n < 3#2.
Proof.
  intro E. pose proof (position_band n).
  unfold halves in E. unfold arrival; cbn [position]; unfold move; rewrite E, Qred_correct.
  unfold carry in E. apply Qle_bool_iff in E. split; lra.
Qed.

(* From the band, two unhalved multiplications would reach at least 9/4. *)
Theorem next_report n t : genuine n t = true <->
  t = (if halves (S n) then G else H).
Proof.
  destruct (halves (S n)) eqn:first.
  - destruct t; cbn [genuine]; rewrite first; intuition discriminate.
  - assert (last : halves (S (S n)) = true).
    { change (Qle_bool 2 ((3#2) * move (arrival n)) = true).
      unfold move. change (carry (arrival n)) with (halves (S n)).
      rewrite first. apply Qle_bool_iff. rewrite Qred_correct.
      pose proof (position_band (S n)) as band. fold (arrival n) in band. lra. }
    destruct t; cbn [genuine]; rewrite first; rewrite ?last; intuition discriminate.
Qed.

Lemma report_step n t : genuine n t = true ->
  halves (next n t) = true /\ arrival (next n t) == factor t * arrival n.
Proof.
  destruct t; cbn [genuine next factor].
  - intro E; split; [exact E|].
    change (move (arrival n) == (3#4) * arrival n).
    unfold move. change (carry (arrival n)) with (halves (S n)).
    now rewrite E, Qred_correct.
  - rewrite andb_true_iff, negb_true_iff. intros [silent last]; split; [exact last|].
    change (move (arrival (S n)) == (9#8) * arrival n).
    unfold move. change (carry (arrival (S n))) with (halves (S (S n))).
    rewrite last, Qred_correct.
    change (arrival (S n)) with (move (arrival n)).
    unfold move. change (carry (arrival n)) with (halves (S n)).
    rewrite silent, Qred_correct. ring.
Qed.

(* The multiplier locates the current closing relative to x, while both
   edges still enclose x, the very first opening. *)
Definition tracks x n w :=
  0 < live w /\ live w * x == arrival n /\ lower w <= x < upper w.

Lemma narrow_tracks x n w t :
  tracks x n w -> genuine n t = true -> tracks x (next n t) (narrow w t).
Proof.
  intros [positive [coord [lo hi]]] tag.
  destruct (report_step n t tag) as [halving step].
  pose proof (closing_band _ halving) as band.
  set (a := Qred (live w * factor t)).
  assert (apos : 0 < a).
  { unfold a; rewrite Qred_correct. apply Qmult_lt_0_compat; [assumption|destruct t; reflexivity]. }
  assert (at_close : a * x == arrival (next n t)).
  { unfold a; rewrite Qred_correct, step, <- coord. ring. }
  rewrite <- at_close in band.
  change (0 < a /\ a * x == arrival (next n t) /\
    Qmax (lower w) (/a) <= x < Qmin (upper w) (Qred ((3#2) / a))).
  repeat split; try assumption.
  - apply Q.max_lub; [assumption|]. apply Qle_shift_inv_r; [assumption|lra].
  - apply Q.min_glb_lt; [assumption|]. rewrite Qred_correct.
    apply Qlt_shift_div_l; [assumption|lra].
Qed.

Theorem opening_enclosure {A} (w : @watching A) x n ts :
  tracks x n (observed w) -> matches n ts = true ->
  tracks x (after n ts) (observed (fold_left listen ts w)).
Proof.
  revert n w. induction ts as [|t ts IH]; intros n w track tags.
  - exact track.
  - apply andb_true_iff in tags as [tag rest].
    apply IH; [exact (narrow_tracks x n (observed w) t track tag)|exact rest].
Qed.

Lemma join_tracks {A} (h : A) n : halves n = true ->
  tracks (arrival n) n (observed (join h)).
Proof.
  intro E. unfold tracks; cbn [observed join start live lower upper].
  split; [reflexivity|]. split; [ring|now apply closing_band].
Qed.

Lemma last_halves n ts : halves n = true -> matches n ts = true ->
  halves (after n ts) = true.
Proof.
  revert n. induction ts as [|t ts IH]; intros n opening tags; [exact opening|].
  apply andb_true_iff in tags as [tag rest].
  apply IH; [exact (proj1 (report_step n t tag))|exact rest].
Qed.
