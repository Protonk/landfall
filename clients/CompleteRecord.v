From Stdlib Require Import List Bool PeanoNat Lia.
From Continuation Require Import HeadAction GapQueries Handoff.
Import ListNotations.

Section Records.
  Context {Held : Type} (held_eq : forall x y : Held, {x = y} + {x <> y}).
  Variable held : list nat -> Held.
  Variable message : list nat -> list bool.

  Local Definition record_eq (x y : Held * list bool) : {x = y} + {x <> y}.
  Proof. decide equality; apply list_eq_dec, Bool.bool_dec. Defined.

  Local Lemma in_heads n h : In h (map digits (words n)) <-> legal (S n) h.
  Proof.
    rewrite in_map_iff. split.
    - intros [xs [<- member]]. apply word_length in member. rewrite <- member. apply digits_legal.
    - intro valid. exists (cuts h). split.
      + exact (recover_head n h valid).
      + apply word_length. exact (cuts_length n h valid).
  Qed.

  (* Scan the public catalogue for a yes row. Its attainable records are
     precisely the pairs (held h, message h) for legal heads h. *)
  Definition lookup n (record : Held * list bool) e j :=
    existsb (fun h => if record_eq (held h, message h) record then answer h e j else false)
      (map digits (words n)).

  Theorem decoder_iff_same_answers n b :
    (exists read : Held * list bool -> continuation -> nat -> bool,
      forall h, legal (S n) h -> length (message h) = b /\
        forall e j, fits (S n) j -> read (held h, message h) e j = answer h e j) <->
    (forall h, legal (S n) h -> length (message h) = b) /\
    forall h g, legal (S n) h -> legal (S n) g -> (held h, message h) = (held g, message g) ->
      forall e j, fits (S n) j -> answer h e j = answer g e j.
  Proof.
    split.
    - intros [read correct]. split; [intros h Hh; exact (proj1 (correct h Hh))|].
      intros h g Hh Hg same e j fit.
      now rewrite <- (proj2 (correct h Hh) e j fit), <- (proj2 (correct g Hg) e j fit), same.
    - intros [width agree]. exists (lookup n). intros h valid. split; [now apply width|].
      intros e j fit. unfold lookup.
      destruct (answer h e j) eqn:owed.
      + apply existsb_exists. exists h. split; [now apply in_heads|].
        destruct (record_eq _ _); congruence.
      + destruct (existsb _ _) eqn:yes; [|reflexivity].
        apply existsb_exists in yes as [g [member bit]].
        destruct (record_eq (held g, message g) (held h, message h)) as [same|]; [|discriminate].
        apply in_heads in member. now rewrite (agree g h member valid same e j fit), owed in bit.
  Qed.
End Records.

(* The stopped value is the natural scaled h Stop in the public frame. *)
Definition read_stopped (stopped : nat) (odd_divisions : bool) e j :=
  Nat.testbit (match e with
               | Stop => stopped
               | AppendTwo => if odd_divisions then pred stopped else S stopped
               end) j.

Local Lemma appended_offset h : Forall (lt 0) h ->
  if Nat.odd (length h) then S (scaled h AppendTwo) = scaled h Stop
  else scaled h AppendTwo = S (scaled h Stop).
Proof.
  intro valid. induction valid as [|a h pos valid IH]; [reflexivity|].
  cbn [length scaled]. rewrite Nat.odd_succ, <- Nat.negb_odd.
  pose proof (proj1 (scaled_bounds h Stop valid)).
  pose proof (proj1 (scaled_bounds h AppendTwo valid)).
  destruct (Nat.odd (length h)); cbn [negb] in *; lia.
Qed.

Theorem read_stopped_correct h : Forall (lt 0) h -> forall e j,
  read_stopped (scaled h Stop) (Nat.odd (length h)) e j = answer h e j.
Proof.
  intros valid [] j; [reflexivity|]. unfold read_stopped, answer. f_equal.
  pose proof (appended_offset h valid). destruct (Nat.odd (length h)); lia.
Qed.

(* At every sum n+2 these heads collide even on the numerical stopped value.
   Appending 2 and asking for the same representable bit separates them. *)
Theorem last_gap_pair n :
  let s := S (S n) in
  legal s [s] /\ legal s [S n; 1] /\
  scaled [s] Stop = scaled [S n; 1] Stop /\ fits s 2 /\
  answer [s] AppendTwo 2 = false /\ answer [S n; 1] AppendTwo 2 = true.
Proof.
  cbv zeta. assert (A : legal (S (S n)) [S (S n)]).
  { split; [apply Forall_forall; intros a [<-|[]]; lia | unfold total; cbn; lia]. }
  assert (B : legal (S (S n)) [S n; 1]).
  { split; [apply Forall_forall; intros a [<-|[<-|[]]]; lia | unfold total; cbn; lia]. }
  split; [exact A|]. split; [exact B|]. split; [reflexivity|].
  split; [apply fits_frame; lia|]. split; reflexivity.
Qed.

Theorem stopped_cost n b :
  (exists (message : list nat -> list bool) (read : nat -> list bool -> continuation -> nat -> bool),
    forall h, legal (S n) h -> length (message h) = b /\
      forall e j, fits (S n) j -> read (scaled h Stop) (message h) e j = answer h e j)
  <-> Nat.min n 1 <= b.
Proof.
  split.
  - intros [msg [read correct]]. destruct n as [|n]; [lia|]. destruct b; [|lia].
    destruct (last_gap_pair n) as [L [R [same [fit [a z]]]]].
    destruct (correct _ L) as [len left]. destruct (correct _ R) as [len' right].
    apply length_zero_iff_nil in len, len'.
    specialize (left AppendTwo 2 fit). specialize (right AppendTwo 2 fit).
    rewrite len, same, a in left. rewrite len', z in right. congruence.
  - intro width. destruct b as [|b].
    + assert (n = 0) by lia. subst n.
      exists (fun _ => []), (fun k _ => read_stopped k true). intros h valid.
      pose proof (cuts_length 0 h valid) as len. apply length_zero_iff_nil in len.
      pose proof (recover_head 0 h valid) as head. rewrite len in head. cbn in head. subst h.
      split; [reflexivity|]. intros e j _. exact (read_stopped_correct _ (proj1 valid) e j).
    + exists (fun h => Nat.odd (length h) :: repeat false b),
        (fun k msg => read_stopped k (hd true msg)).
      intros h valid. split; [cbn; now rewrite repeat_length|].
      intros e j _. exact (read_stopped_correct _ (proj1 valid) e j).
Qed.

Example lookup_at_three :
  let value h := scaled h Stop in
  let parity h := [Nat.odd (length h)] in
  let read := lookup Nat.eq_dec value parity 2 in
  (read (4, [true]) AppendTwo 2, read (4, [false]) AppendTwo 2) = (false, true).
Proof. reflexivity. Qed.
