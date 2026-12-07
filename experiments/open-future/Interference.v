From Stdlib Require Import List Bool ZArith QArith Lia.
Import ListNotations.
Local Open Scope Z_scope.

Inductive preparation := Alternative (b : bool) | Relative (phase : bool).
Inductive command := Read | Recombine.
Definition preps := [Alternative false; Alternative true; Relative false; Relative true].
Definition commands := [Read; Recombine].

(* Integer path coefficients share one positive normalization per preparation.
   b is the alternative and t is the tag. Initially the tag is blank. *)
Definition joint := bool -> bool -> Z.
Definition sign (b : bool) : Z := if b then -1 else 1.
Definition prepare p : joint := fun b t =>
  if t then 0 else
  match p with
  | Alternative chosen => if Bool.eqb chosen b then 1 else 0
  | Relative phase => sign (b && phase)
  end.
Definition mark (a : joint) : joint := fun b t => a b (xorb t b).
Lemma unmark a b t : mark (mark a) b t = a b t.
Proof. now destruct b,t. Qed.

(* Sum the paths ending at the SAME (y,t) before squaring. An unavailable
   tag is summed out only after the square. Recombination's common scale
   cancels when dividing by the total mass. *)
Definition amplitude c (a : joint) y t :=
  match c with Read => a y t | Recombine => a false t + sign y * a true t end.
Definition mass c a y :=
  let at_tag t := let v := amplitude c a y t in v*v in at_tag false + at_tag true.
Definition normalize (weight : bool -> Z) (y : bool) :=
  Qred (weight y # Z.to_pos (weight false + weight true)).
Definition probability c a := normalize (mass c a).
Definition reference p c := probability c (prepare p) true.

Lemma common_sign c a y :
  probability c (fun b t => - a b t) y = probability c a y.
Proof.
  assert (same : forall z, mass c (fun b t => - a b t) z = mass c a z).
  { intro z; destruct c; unfold mass, amplitude; ring. }
  unfold probability, normalize. now rewrite !same.
Qed.

Inductive route := Intact | Withheld | Returned.
Inductive event := CopyAlternative | ConnectTag.
Definition routes := [Intact; Withheld; Returned].
Definition switches r : list event :=
  match r with Intact => [] | Withheld => [CopyAlternative]
  | Returned => [CopyAlternative; ConnectTag] end.
Record panel := Panel { socket : bool; copy_pulse : bool }.
Record delivery := Delivery { carrier : joint; lights : panel }.
Definition switch (s : delivery) e :=
  match e with
  | CopyAlternative => Delivery (mark (carrier s)) (Panel (socket (lights s)) true)
  | ConnectTag => Delivery (carrier s) (Panel true (copy_pulse (lights s)))
  end.
Definition deliver r p :=
  fold_left switch (switches r) (Delivery (prepare p) (Panel false false)).
Lemma same_tag p : switch (deliver Withheld p) ConnectTag = deliver Returned p.
Proof. reflexivity. Qed.
Theorem restored_before_choice p b t :
  mark (carrier (deliver Returned p)) b t = prepare p b t.
Proof. apply unmark. Qed.

(* A program is at most one coherent inverse followed by a consuming binary
   measurement. Its code has no preparation argument. None is refusal. *)
Record procedure := Plan { inverse : bool; measure : command }.
Definition procedures := [Plan false Read; Plan false Recombine; Plan true Read; Plan true Recombine].
Definition execute s a : option Q :=
  if inverse a && negb (socket (lights s)) then None else
  let v := if inverse a then mark (carrier s) else carrier s in
  Some (probability (measure a) v true).
Definition successor (connected : bool) c := Plan connected c.
Definition OpenRoute r := forall c, exists a, forall p,
  execute (deliver r p) a = Some (reference p c).

(* Comparisons below use canonically reduced numerators and denominators. *)
Definition eq_q (x y : Q) := Z.eqb (Qnum x) (Qnum y) && Pos.eqb (Qden x) (Qden y).
Lemma eq_q_spec x y : eq_q x y = true <-> x = y.
Proof.
  destruct x,y; unfold eq_q; cbn. rewrite andb_true_iff, Z.eqb_eq, Pos.eqb_eq.
  split; [intros [-> ->]|intros E; inversion E]; auto.
Qed.
Definition agrees result wanted := match result with
  | Some q => eq_q q wanted | None => false end.
Lemma agrees_spec o q : agrees o q = true <-> o = Some q.
Proof. destruct o; cbn; [rewrite eq_q_spec; split; congruence|split; discriminate]. Qed.
Definition works r c a :=
  forallb (fun p => agrees (execute (deliver r p) a) (reference p c)) preps.
Definition actual r := forallb (fun c => existsb (works r c) procedures) commands.

Lemma all_preps p : In p preps. Proof. destruct p as [[]|[]]; simpl; auto. Qed.
Lemma all_commands c : In c commands. Proof. destruct c; simpl; auto. Qed.
Lemma all_procedures a : In a procedures. Proof. destruct a as [[] []]; simpl; auto. Qed.
Theorem actual_spec r : actual r = true <-> OpenRoute r.
Proof.
  unfold actual, OpenRoute. rewrite forallb_forall. split.
  - intros H c. specialize (H c (all_commands c)).
    apply existsb_exists in H as [a [_ H]]. exists a; intro p.
    unfold works in H; rewrite forallb_forall in H. now apply agrees_spec, H, all_preps.
  - intros H c _. destruct (H c) as [a all]. apply existsb_exists; exists a; split; [apply all_procedures|].
    unfold works; apply forallb_forall; intros p _. now apply agrees_spec.
Qed.
Theorem three_routes : OpenRoute Intact /\ ~OpenRoute Withheld /\ OpenRoute Returned.
Proof.
  repeat split; [apply actual_spec; reflexivity|intro H; apply actual_spec in H; discriminate
                |apply actual_spec; reflexivity].
Qed.
Lemma socket_procedure r c p : actual r = true ->
  execute (deliver r p) (successor (socket (lights (deliver r p))) c) = Some (reference p c).
Proof. destruct r,c,p as [[]|[]]; intro H; reflexivity || discriminate. Qed.

Lemma hidden_relative c :
  probability c (carrier (deliver Withheld (Relative false))) true =
  probability c (carrier (deliver Withheld (Relative true))) true.
Proof. destruct c; reflexivity. Qed.
Lemma normalized_routes r p undo c :
  let a := carrier (deliver r p) in let v := if undo : bool then mark a else a in
  0 < mass c v false + mass c v true /\
  (probability c v false + probability c v true == 1)%Q.
Proof. destruct r,p as [[]|[]],undo,c; vm_compute; repeat constructor. Qed.

(* Fourth control. A measured tag gives a classical bit t. Keep each
   projected branch separate even if a fresh tag with that value is provided
   for an attempted inverse. These weights also retain the classical report. *)
Definition project (a : joint) (observed : bool) : joint :=
  fun b t => if Bool.eqb observed t then a b t else 0.
Definition reported_mass p undo c t y :=
  let branch := project (mark (prepare p)) t in
  mass c (if undo : bool then mark branch else branch) y.
Definition reported_law p undo c :=
  normalize (fun y => reported_mass p undo c false y + reported_mass p undo c true y) true.
Lemma classical_tag_loses_phase undo c t y :
  reported_mass (Relative false) undo c t y = reported_mass (Relative true) undo c t y.
Proof. destruct undo,c,t,y; reflexivity. Qed.
Lemma classical_tag_law p undo c : reported_law p undo c =
  probability c (carrier (deliver Withheld p)) true.
Proof. destruct p as [[]|[]],undo,c; reflexivity. Qed.

(* A label and one private fair bit can generate the same single-use laws. *)
Definition simulate p c (coin : bool) := match p,c with
  | Alternative b, Read | Relative b, Recombine => b | _,_ => coin end.
Definition coin_law (f : bool -> bool) :=
  Qred ((Z.b2z (f false) + Z.b2z (f true)) # 2).
Theorem labelled_control p c : coin_law (simulate p c) = reference p c.
Proof. destruct p as [[]|[]],c; reflexivity. Qed.
Theorem label_free_impossible : ~exists law : command -> Q,
  forall p c, law c = reference p c.
Proof.
  intros [f exact]. pose proof (exact (Alternative false) Read).
  pose proof (exact (Alternative true) Read). change (f Read = 0%Q) in H.
  change (f Read = 1%Q) in H0; congruence.
Qed.

Definition sample (q : Q) (coin : bool) : option bool :=
  if eq_q q 0 then Some false else if eq_q q 1 then Some true
  else if eq_q q (1#2) then Some coin else None.
Lemma binary_device r p a q : execute (deliver r p) a = Some q ->
  exists f, (forall coin, sample q coin = Some (f coin)) /\ coin_law f = q.
Proof.
  destruct r,p as [[]|[]],a as [[] []]; intro H; inversion H; subst;
    first [exists (fun _ : bool => false); split; reflexivity
          |exists (fun _ : bool => true); split; reflexivity
          |exists (fun b : bool => b); split; reflexivity].
Qed.
