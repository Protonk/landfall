From Stdlib Require Import List Arith Lia.
From OpenFuture Require Import Interference Knowledge.
Import ListNotations.
Local Open Scope nat_scope.

(* Some k returns the stored coherent tag on tick k+1. None keeps it forever.
   Observations stop on its first return. No other event acts on the carrier. *)
Inductive prefix := Silent (n : nat) | Back (k : nat).
Definition signals u := match u with
  | Silent n => repeat false n | Back k => repeat false k ++ [true] end.
Definition observed n (s : option nat) := match s with
  | Some k => if k <? n then Back k else Silent n | None => Silent n end.
Definition at_route n s := match observed n s with Silent _ => Withheld | Back _ => Returned end.
Definition eventual s := exists n, OpenRoute (at_route n s).
Definition legal (deadline s : option nat) := match deadline,s with
  | Some d,Some k => k < d | _,_ => True end.
Definition consistent deadline u s := legal deadline s /\ exists n, observed n s = u.

Theorem eventual_spec s : eventual s <-> exists k, s = Some k.
Proof.
  unfold eventual. destruct s as [k|].
  - split; [intro; now exists k|intro; exists (S k)].
    unfold at_route,observed. rewrite (proj2 (Nat.ltb_lt _ _) (Nat.lt_succ_diag_r k)).
    exact (proj2 (proj2 three_routes)).
  - split; [intros [n H]; exfalso; exact ((proj1 (proj2 three_routes)) H)|intros [? H]; discriminate].
Qed.
Lemma silent_prefix n s : (exists t, observed t s = Silent n) <->
  match s with Some k => n <= k | None => True end.
Proof.
  destruct s as [k|]; simpl.
  - split.
    + intros [t H]. destruct (k <? t) eqn:E; [discriminate|].
      inversion H; subst; now apply Nat.ltb_ge.
    + intro H; exists n. now rewrite (proj2 (Nat.ltb_ge _ _) H).
  - split; auto. intro; now exists n.
Qed.
Lemma returned_prefix k s : (exists t, observed t s = Back k) <-> s = Some k.
Proof.
  destruct s as [j|]; simpl.
  - split.
    + intros [t H]; destruct (j <? t); congruence.
    + intros E; inversion E; subst. exists (S k).
      now rewrite (proj2 (Nat.ltb_lt _ _) (Nat.lt_succ_diag_r k)).
  - split; [intros [t H]|intro H]; discriminate.
Qed.

Definition forecast deadline u := match u,deadline with
  | Silent _,None => Undecided
  | Silent n,Some d => if d <=? n then CertifiedClosed else Undecided
  | Back _,None => CertifiedOpen
  | Back k,Some d => if k <? d then CertifiedOpen else Unreachable end.

Theorem silent_forks deadline n :
  (match deadline with Some d => n < d | None => True end) ->
  consistent deadline (Silent n) (Some n) /\ eventual (Some n) /\
  consistent deadline (Silent n) None /\ ~eventual None.
Proof.
  intro valid. split.
  - split; [destruct deadline; exact valid|apply silent_prefix; reflexivity].
  - split; [apply eventual_spec; now exists n|]. split.
    + split; [destruct deadline; exact I|apply silent_prefix; exact I].
    + rewrite eventual_spec; intros [? H]; discriminate.
Qed.
Theorem return_witness deadline k s : consistent deadline (Back k) s -> eventual s.
Proof. intros [_ H]; apply returned_prefix in H; apply eventual_spec; now exists k. Qed.
Theorem first_no d n :
  ((forall s, consistent (Some d) (Silent n) s -> ~eventual s) <-> d <= n).
Proof.
  split.
  - intro H; destruct (le_dec d n); auto. exfalso.
    destruct (silent_forks (Some d) n ltac:(simpl; lia)) as [legal_now [yes _]].
    exact (H _ legal_now yes).
  - intros expired [k|] [limit H]; rewrite eventual_spec.
    + apply silent_prefix in H; simpl in *; lia.
    + intros [? E]; discriminate.
Qed.

(* The returned object reconnects the original marked joint state. *)
Theorem reconnect_same_state n k p : k < n ->
  deliver (at_route n (Some k)) p = switch (deliver Withheld p) ConnectTag.
Proof. intro H; unfold at_route,observed. rewrite (proj2 (Nat.ltb_lt _ _) H); reflexivity. Qed.

Definition future_possible limit u (P : option nat -> Prop) :=
  exists s, consistent limit u s /\ P s.
Theorem forecast_exact limit u :
  let yes := future_possible limit u eventual in
  let no := future_possible limit u (fun s => ~eventual s) in
  match forecast limit u with
  | CertifiedOpen => yes /\ ~no | CertifiedClosed => ~yes /\ no
  | Undecided => yes /\ no | Unreachable => ~yes /\ ~no end.
Proof.
  cbv zeta; destruct u as [n|k].
  - assert (fork : (match limit with Some d => n < d | None => True end) ->
        future_possible limit (Silent n) eventual /\
        future_possible limit (Silent n) (fun s => ~eventual s)).
    { intros ok. destruct (silent_forks limit n ok) as [a [b [c e]]].
      split; [now exists (Some n)|now exists None]. }
    destruct limit as [d|]; simpl; [|now apply fork]. destruct (d <=? n) eqn:E.
    + apply Nat.leb_le in E. split.
      * intros [s [ok yes]]; exact ((proj2 (first_no d n) E s ok) yes).
      * exists None; split; [split; [exact I|apply silent_prefix; exact I]|].
        rewrite eventual_spec; intros [? H]; discriminate.
    + apply fork, Nat.leb_gt, E.
  - assert (no : ~future_possible limit (Back k) (fun s => ~eventual s)).
    { intros [s [ok never]]; apply never; exact (return_witness _ _ _ ok). }
    assert (yes : future_possible limit (Back k) eventual <-> legal limit (Some k)).
    { split.
      - intros [s [[ok seen] _]]. apply returned_prefix in seen; now subst.
      - intro ok. exists (Some k); split; [split; [exact ok|now apply returned_prefix]|].
        apply eventual_spec; now exists k. }
    destruct limit as [d|]; simpl; [|split; [apply yes; exact I|exact no]].
    destruct (k <? d) eqn:E; split; try exact no.
    + apply yes, Nat.ltb_lt, E.
    + intro H; apply yes in H; apply Nat.ltb_ge in E; simpl in H; lia.
Qed.
