From Stdlib Require Import List Bool Arith ZArith QArith Reals.
From Continuation Require Import HeadAction.
From Bookmark Require Import Receiver Rooted LogBounds Soundness Trace.
Import ListNotations.
Local Open Scope Q_scope.

(* Public sum two and the two promised heads. The encoder reads the head;
   after the edge the successor sees only a reduced value and optional sign. *)
Definition stopped (h : list nat) := Qred (head_action h (probe Stop)).
Definition rising (h : list nat) := Nat.even (length h).
Definition oriented (v : Q) (up : bool) e :=
  let displacement := probe e / lift (2^2)%nat in
  Qred (if up then v + displacement else v - displacement).
Definition continue_value v (orientation : option bool) e : option Q :=
  match orientation with
  | Some up => Some (oriented v up e)
  | None => let lo := oriented v false e in let hi := oriented v true e in
            if Qeq_bool lo hi then Some lo else None end.
Definition direct_value (h : list nat) e := Qred (head_action h (probe e)).
Definition promised_heads := [[2%nat]; [1%nat;1%nat]].
Definition worked_bit q := Qle_bool (1#2) q.

Example arithmetic_handoff :
  stopped [2%nat] = (1#2) /\ stopped [1%nat;1%nat] = (1#2) /\
  continue_value (1#2) None AppendTwo = None /\
  direct_value [2%nat] AppendTwo = (3#8) /\
  direct_value [1%nat;1%nat] AppendTwo = (5#8) /\
  forall h, In h promised_heads -> forall e,
    continue_value (stopped h) (Some (rising h)) e = Some (direct_value h e).
Proof.
  repeat split. intros h [<-|[<-|[]]] e; destruct e; reflexivity.
Qed.
Example arithmetic_reports h : In h promised_heads ->
  option_map worked_bit (continue_value (stopped h) (Some (rising h)) AppendTwo) =
  Some (answer h AppendTwo 2%nat).
Proof. intros [<-|[<-|[]]]; reflexivity. Qed.
Theorem value_only_impossible : ~exists read : Q -> continuation -> Q,
  forall h, In h promised_heads -> read (stopped h) AppendTwo = direct_value h AppendTwo.
Proof.
  intros [read H]. pose proof (H [2%nat] (or_introl eq_refl)) as low.
  pose proof (H [1%nat;1%nat] (or_intror (or_introl eq_refl))) as high.
  change (read (1#2) AppendTwo = (3#8)) in low.
  change (read (1#2) AppendTwo = (5#8)) in high. congruence.
Qed.

(* The move indices and ordering belong to the verifier. Public occurrence
   handles false/true name the opening/closing here. *)
Definition bookmark_public := winner (selected false true ghh).
Definition bookmark_examples := [(10%nat,false); (41%nat,true)].
Definition genuine_winner (w : nat * bool) :=
  let '(n,closing) := w in
  compatible false true n ghh [] (saved false true) /\
  if closing then (day (arrival n) < day (arrival (after n ghh)))%R
  else (day (arrival (after n ghh)) < day (arrival n))%R.
Theorem bookmark_control : bookmark_public = None /\ Forall genuine_winner bookmark_examples.
Proof.
  split; [unfold bookmark_public; rewrite (proj1 (worked_handoff false true));
          apply (proj2 (worked_handoff false true))|].
  destruct (opposite_histories false true) as [a [b [_ [_ [lo hi]]]]].
  constructor; [split; assumption|constructor; [split; assumption|constructor]].
Qed.
