From Stdlib Require Import Reals Lra List.
From Dense Require Import Game.
Import ListNotations.
Local Open Scope R_scope.

(* Only the counter changes direction. All three advances are in notch units. *)
Theorem two_move_deficit (a b : R) : 2*(a^2+b^2)-(a+b)^2 = (a-b)^2.
Proof. ring. Qed.

Record payments := Pay { first : R; middle : R; last : R }.
Definition total s := first s + middle s + last s.
Definition alternating s := first s - middle s + last s.
Definition reverse_after_first s := first s - middle s - last s.
Definition reverse_after_second s := first s + middle s - last s.
Definition all_pay s p := first s = p /\ middle s = p /\ last s = p.

Theorem alternating_record_iff s p :
  (total s = 3*p /\ alternating s = p) <-> (middle s = p /\ first s + last s = 2*p).
Proof. unfold total, alternating; split; intros [H K]; split; lra. Qed.

Theorem first_reversal_iff s p : total s = 3*p -> alternating s = p ->
  (reverse_after_first s = -p <-> all_pay s p).
Proof.
  intros H K. destruct (proj1 (alternating_record_iff s p) (conj H K)) as [M E].
  unfold reverse_after_first, all_pay; split; [intro F; repeat split; lra|intros [? [? ?]]; lra].
Qed.

Theorem second_reversal_iff s p : total s = 3*p -> alternating s = p ->
  (reverse_after_second s = p <-> all_pay s p).
Proof.
  intros H K. destruct (proj1 (alternating_record_iff s p) (conj H K)) as [M E].
  unfold reverse_after_second, all_pay; split; [intro F; repeat split; lra|intros [? [? ?]]; lra].
Qed.

Local Abbreviation X := (orbit (3/2)).
Local Lemma walk_from n a b : X n = a -> step (3/2) a = b -> X (S n) = b.
Proof. cbn [orbit]; intros ->; trivial. Qed.
Local Ltac next_position previous :=
  eapply walk_from; [exact previous|unfold step, carry; destruct Rle_dec; lra].

Theorem rooted_GH :
  X 6 = 729/512 /\ X 7 = 2187/2048 /\ X 8 = 6561/4096 /\ X 9 = 19683/16384 /\
  carry (3/2) (X 5) = true /\ carry (3/2) (X 6) = true /\
  carry (3/2) (X 7) = false /\ carry (3/2) (X 8) = true.
Proof.
  assert (h0 : X O = 1) by reflexivity.
  assert (h1 : X 1 = 3/2) by (next_position h0).
  assert (h2 : X 2 = 9/8) by (next_position h1).
  assert (h3 : X 3 = 27/16) by (next_position h2).
  assert (h4 : X 4 = 81/64) by (next_position h3).
  assert (h5 : X 5 = 243/128) by (next_position h4).
  assert (h6 : X 6 = 729/512) by (next_position h5).
  assert (h7 : X 7 = 2187/2048) by (next_position h6).
  assert (h8 : X 8 = 6561/4096) by (next_position h7).
  assert (h9 : X 9 = 19683/16384) by (next_position h8).
  repeat split; try assumption; rewrite ?h5,?h6,?h7,?h8;
    unfold carry; destruct Rle_dec; try lra; reflexivity.
Qed.

Definition payment (f : R -> R) n :=
  f (X (S n)) - f (X n) + 24 * turn (carry (3/2) (X n)).
Definition board_payments f := Pay (payment f 6) (payment f 7) (payment f 8).

(* The opening is fixed on the verifier's walk. The observer gets no
   native coordinates or interior marks. The seam is measured in spaces. *)
Record fits (f : R -> R) : Prop := {
  increasing : forall x y, 1 <= x -> x < y -> y <= 2 -> f x < f y;
  root : f 1 = 0;
  seam : f 2 = 24;
  piece : f (3/2) = 14;
  opening : f (X 6) = 12;
  closing : f (X 9) = 6;
  counter : alternating (board_payments f) = 14
}.

Theorem total_of_fits f : fits f -> total (board_payments f) = 42.
Proof.
  intros [_ _ _ _ O C _]. destruct rooted_GH as [_ [_ [_ [_ [_ [t6 [t7 t8]]]]]]].
  unfold total, board_payments; cbn [first middle last]; unfold payment.
  rewrite t6,t7,t8,O,C; cbn [turn]; ring.
Qed.

(* Linear interpolation at strictly ordered knots, with a unit-slope last tail. *)
Local Fixpoint interpolate (a u : R) (knots : list (R*R)) (x : R) : R :=
  match knots with
  | [] => u + (x-a)
  | (b,v)::rest => if Rlt_dec x b then u + (v-u)/(b-a)*(x-a) else interpolate b v rest x
  end.
Local Fixpoint rising (a u : R) (knots : list (R*R)) : Prop :=
  match knots with
  | [] => True
  | (b,v)::rest => a < b /\ u < v /\ rising b v rest
  end.

Local Lemma interpolate_spec knots : forall a u, rising a u knots ->
  (forall x y, x < y -> interpolate a u knots x < interpolate a u knots y) /\
  interpolate a u knots a = u.
Proof.
  induction knots as [|[b v] rest IH]; intros a u ordered.
  - cbn [interpolate]; split; intros; lra.
  - destruct ordered as [ab [uv tail]]. destruct (IH b v tail) as [strict at_b].
    set (d := (v-u)/(b-a)).
    assert (slope : 0 < d) by (unfold d; apply Rdiv_lt_0_compat; lra).
    assert (join : u+d*(b-a) = v) by (unfold d; field; lra).
    cbn [interpolate]; fold d. split.
    + intros x y xy. destruct (Rlt_dec x b), (Rlt_dec y b); try lra.
      * nra.
      * assert (order : v <= interpolate b v rest y).
        { destruct (Req_dec b y) as [<-|diff]; [lra|].
          specialize (strict b y ltac:(lra)); lra. }
        nra.
      * apply strict; exact xy.
    + destruct Rlt_dec; [ring|lra].
Qed.

Local Definition knots (h : R) : list (R*R) :=
  [(2187/2048,h); (19683/16384,6); (729/512,12); (3/2,14); (6561/4096,14+h); (2,24)].

Theorem rooted_realization h : 0 < h -> h < 6 ->
  exists f, fits f /\ f (X 7) = h /\ f (X 8) = 14+h /\ board_payments f = Pay (12+h) 14 (16-h).
Proof.
  intros lo hi. set (f := interpolate 1 0 (knots h)).
  assert (ord : rising 1 0 (knots h)) by (cbn [knots rising]; repeat split; lra).
  destruct (interpolate_spec _ _ _ ord) as [strict root_mark].
  destruct rooted_GH as [x6 [x7 [x8 [x9 [_ [t6 [t7 t8]]]]]]].
  assert (marks : f 2 = 24 /\ f (3/2) = 14 /\ f (X 6) = 12 /\
      f (X 7) = h /\ f (X 8) = 14+h /\ f (X 9) = 6).
  { rewrite x6,x7,x8,x9. unfold f, knots; cbn [interpolate].
    repeat split; repeat (destruct Rlt_dec; try lra); ring. }
  destruct marks as [se [pi [op [a [b cl]]]]].
  assert (values : board_payments f = Pay (12+h) 14 (16-h)).
  { unfold board_payments, payment; rewrite t6,t7,t8,op,a,b,cl; cbn [turn]; f_equal; ring. }
  exists f; split; [constructor|repeat split; assumption]; try assumption.
  - intros x y _ xy _; apply strict; exact xy.
  - rewrite values; unfold alternating; cbn [first middle last]; ring.
Qed.

Theorem possible_hidden_marks_iff a b :
  (exists f, fits f /\ f (X 7) = a /\ f (X 8) = b) <-> 0 < a /\ a < 6 /\ b = 14+a.
Proof.
  split.
  - intros [f [F [<- <-]]]. pose proof (total_of_fits f F) as T.
    destruct F as [strict at_root _ _ _ at_close C].
    destruct rooted_GH as [_ [x7 [_ [x9 [_ [_ [silent _]]]]]]].
    pose proof (strict 1 (X 7) ltac:(lra) ltac:(rewrite x7; lra) ltac:(rewrite x7; lra)).
    pose proof (strict (X 7) (X 9) ltac:(rewrite x7; lra)
      ltac:(rewrite x7,x9; lra) ltac:(rewrite x9; lra)).
    assert (M : middle (board_payments f) = 14).
    { apply (proj1 (alternating_record_iff _ 14)); split; [lra|exact C]. }
    change (payment f 7 = 14) in M. unfold payment in M; rewrite silent in M; cbn [turn] in M.
    repeat split; lra.
  - intros [lo [hi ->]]. destruct (rooted_realization a lo hi) as [f [F [A [B _]]]].
    exists f; auto.
Qed.

Theorem same_record_opposite_verdicts :
  (exists f, fits f /\ board_payments f = Pay 14 14 14) /\
  (exists f, fits f /\ board_payments f = Pay 15 14 13).
Proof.
  split.
  - destruct (rooted_realization 2 ltac:(lra) ltac:(lra)) as [f [F [_ [_ V]]]].
    exists f; split; [exact F|rewrite V; f_equal; ring].
  - destruct (rooted_realization 3 ltac:(lra) ltac:(lra)) as [f [F [_ [_ V]]]].
    exists f; split; [exact F|rewrite V; f_equal; ring].
Qed.
