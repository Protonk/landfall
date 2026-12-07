From Stdlib Require Import List Bool Arith QArith.
From OpenFuture Require Import Interference.
Import ListNotations.
Local Open Scope nat_scope.

(* One byte (00 or 01) per binary report. The socket is always visible.
   The optional second report comes from the router's latched write-enable. *)
Definition byte (b : bool) := if b then 1 else 0.
Definition issue (m : panel) (ask : bool) : list nat :=
  byte (socket m) :: (if ask then [byte (copy_pulse m)] else []).
Definition world := (route * preparation)%type.
Definition record (w : world) ask := issue (lights (deliver (fst w) (snd w))) ask.
Definition compatible w bs := exists ask, record w ask = bs.
Definition worlds : list world := list_prod routes preps.
Definition same_bytes xs ys := if list_eq_dec Nat.eq_dec xs ys then true else false.
Definition candidates bs := filter (fun w =>
  same_bytes (record w false) bs || same_bytes (record w true) bs) worlds.

Lemma all_worlds w : In w worlds.
Proof. destruct w as [r p]. apply in_prod; [destruct r; simpl; auto|apply all_preps]. Qed.
Lemma bytes_spec xs ys : same_bytes xs ys = true <-> xs = ys.
Proof. unfold same_bytes; destruct (list_eq_dec Nat.eq_dec xs ys); intuition discriminate. Qed.
Theorem candidates_spec bs w : In w (candidates bs) <-> compatible w bs.
Proof.
  unfold candidates,compatible. rewrite filter_In, orb_true_iff, !bytes_spec.
  split; [intros [_ [H|H]]; [now exists false|now exists true]|].
  intros [[] H]; split; auto using all_worlds.
Qed.

Inductive verdict := CertifiedOpen | CertifiedClosed | Undecided | Unreachable.
Definition classify (yes no : bool) := match yes,no with
  | true,false => CertifiedOpen | false,true => CertifiedClosed
  | true,true => Undecided | false,false => Unreachable end.
Definition present bs flag := existsb (fun w => Bool.eqb (actual (fst w)) flag) (candidates bs).
Definition certify bs := classify (present bs true) (present bs false).
Definition possible_report bs c b := existsb (fun w =>
  let s := deliver (fst w) (snd w) in
  match execute s (successor (socket (lights s)) c) with
  | Some q => existsb (fun coin => match sample q coin with
              | Some y => Bool.eqb y b | None => false end) [false;true]
  | None => false end) (candidates bs).
Definition possible bs (claim : route -> Prop) := exists w, compatible w bs /\ claim (fst w).
Lemma compatible_open bs : present bs true = true <-> possible bs OpenRoute.
Proof.
  unfold present,possible; rewrite existsb_exists. split; intros [w [H V]]; exists w.
  - rewrite Bool.eqb_true_iff in V. split; [now apply candidates_spec|exact (proj1 (actual_spec _) V)].
  - split; [now apply candidates_spec|rewrite Bool.eqb_true_iff; exact (proj2 (actual_spec _) V)].
Qed.
Lemma closed_spec r : actual r = false <-> ~OpenRoute r.
Proof. rewrite <- actual_spec. destruct (actual r); intuition discriminate. Qed.
Lemma compatible_closed bs : present bs false = true <-> possible bs (fun r => ~OpenRoute r).
Proof.
  unfold present,possible; rewrite existsb_exists. split; intros [w [H V]]; exists w.
  - rewrite Bool.eqb_true_iff in V. split; [now apply candidates_spec|exact (proj1 (closed_spec _) V)].
  - split; [now apply candidates_spec|rewrite Bool.eqb_true_iff; exact (proj2 (closed_spec _) V)].
Qed.

Definition describes bs v :=
  let yes := possible bs OpenRoute in let no := possible bs (fun r => ~OpenRoute r) in
  match v with
  | CertifiedOpen => yes /\ ~no | CertifiedClosed => ~yes /\ no
  | Undecided => yes /\ no | Unreachable => ~yes /\ ~no end.
Theorem knowledge_exact bs v : certify bs = v <-> describes bs v.
Proof.
  destruct v; unfold certify,describes; rewrite <- compatible_open, <- compatible_closed;
    destruct (present bs true), (present bs false); simpl; intuition discriminate.
Qed.

Corollary certified_open_iff bs : certify bs = CertifiedOpen <->
  (exists w, compatible w bs) /\ forall w, compatible w bs -> OpenRoute (fst w).
Proof.
  rewrite knowledge_exact; unfold describes, possible. split.
  - intros [[w [reaches _]] no_closed]. split; [now exists w|].
    intros u hu. destruct (actual (fst u)) eqn:E; [now apply actual_spec|].
    exfalso; apply no_closed; exists u; split; [exact hu|now apply closed_spec].
  - intros [[w hw] all]. split; [exists w; auto|].
    intros [u [hu closed]]; exact (closed (all u hu)).
Qed.

Theorem indistinguishable_pair p :
  record (Intact,p) false = [0] /\ record (Withheld,p) false = [0] /\
  OpenRoute Intact /\ ~OpenRoute Withheld /\ certify [0] = Undecided.
Proof. destruct three_routes as [I [W _]]. repeat split; auto. Qed.
Theorem bare_impossible : ~exists f : list nat -> bool,
  forall r p, f (record (r,p) false) = actual r.
Proof.
  intros [f H]. pose proof (H Intact (Alternative false)) as i.
  pose proof (H Withheld (Alternative false)) as w.
  change (f [0] = true) in i. change (f [0] = false) in w. congruence.
Qed.
Theorem receipt_decides r p : certify (record (r,p) true) =
  if actual r then CertifiedOpen else CertifiedClosed.
Proof. destruct r; reflexivity. Qed.
Theorem certified_procedure w ask c : certify (record w ask) = CertifiedOpen ->
  let s := deliver (fst w) (snd w) in
  execute s (successor (socket (lights s)) c) = Some (reference (snd w) c).
Proof. destruct w as [r p]. destruct r,ask; intro H; try discriminate; now apply socket_procedure. Qed.

(* Every open certificate still allows each binary report with certainty
   on a compatible preparation, for either command. *)
Theorem choice_without_prediction bs c : certify bs = CertifiedOpen ->
  (forall b, possible_report bs c b = true) /\
  forall b : bool, exists w, compatible w bs /\
    let s := deliver (fst w) (snd w) in
    execute s (successor (socket (lights s)) c) = Some (if b then 1%Q else 0%Q).
Proof.
  intro opened. destruct (proj1 (certified_open_iff bs) opened) as [[[r p] [ask bytes]] _].
  subst bs; split.
  - intro b. destruct r,ask,c,b; reflexivity || discriminate.
  - intro b. set (q := match c with Read => Alternative b | Recombine => Relative b end).
    assert (same : record (r,q) ask = record (r,p) ask) by (destruct r; reflexivity).
    exists (r,q); split; [now exists ask|].
    assert (ok : certify (record (r,q) ask) = CertifiedOpen) by now rewrite same.
    cbv zeta. etransitivity; [exact (certified_procedure (r,q) ask c ok)|].
    unfold q; destruct c,b; reflexivity.
Qed.

Definition emits r p c b := exists q coin,
  execute (deliver r p) (Plan false c) = Some q /\ sample q coin = Some b.
Theorem single_report_ambiguous c b : exists p,
  record (Intact,p) false = record (Withheld,p) false /\
  emits Intact p c b /\ emits Withheld p c b.
Proof.
  exists (Alternative b). split; [reflexivity|]. split; unfold emits;
    exists (reference (Alternative b) c), b; destruct c,b; split; reflexivity.
Qed.
