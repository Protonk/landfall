From Stdlib Require Import Arith PeanoNat Bool List Lia.
Import ListNotations.

(* The two input pins of a base-four digit are (high, low). *)
Definition digit := (bool * bool)%type.
Definition bit (b : bool) := if b then 1 else 0.
Definition value (d : digit) := 2 * bit (fst d) + bit (snd d).
Definition accepted A q := q*q <= A < (q+1)*(q+1).
Definition next_bit A d := Nat.odd (Nat.sqrt (4*A + value d)).
Definition flags q r := (q <? r, r =? q).
Definition receive (pins : bool * bool) (d : digit) :=
  fst pins || (snd pins && (fst d || snd d)).

Lemma value_bound d : value d < 4.
Proof. destruct d as [[] []]; cbv; auto. Qed.
Lemma accepted_remainders A q : accepted A q <->
  exists r, r <= 2*q /\ A = q*q+r.
Proof. unfold accepted; split; [intro; exists (A-q*q); split|intros [r [bound ->]]]; nia. Qed.
Lemma accepted_root A q : accepted A q -> Nat.sqrt A = q.
Proof. intros bounds; apply Nat.sqrt_unique; unfold accepted in bounds; nia. Qed.
Lemma root_accepted A : accepted A (Nat.sqrt A).
Proof. pose proof (Nat.sqrt_spec' A); unfold accepted; nia. Qed.

(* Expanding the trial square (2q+1)^2 gives this threshold. *)
Definition trial q r d := 4*q+1 <=? 4*r+value d.
Theorem root_step q r d : r <= 2*q ->
  Nat.sqrt (4*(q*q+r)+value d) = 2*q + bit (trial q r d).
Proof.
  intro bound; pose proof (value_bound d). unfold trial.
  destruct (4*q+1 <=? 4*r+value d) eqn:cmp; cbn [bit]; apply Nat.sqrt_unique.
  - apply Nat.leb_le in cmp; nia.
  - apply Nat.leb_gt in cmp; nia.
Qed.
Lemma low_bit q b : Nat.odd (2*q+bit b) = b.
Proof. rewrite Nat.odd_add, Nat.odd_mul; now destruct b. Qed.
Lemma flags_trial q r d : receive (flags q r) d = trial q r d.
Proof.
  unfold receive, flags, trial; cbn [fst snd].
  destruct (Nat.ltb_spec0 q r), (Nat.eqb_spec r q), d as [[] []];
    cbn [fst snd orb andb]; symmetry; (apply Nat.leb_le || apply Nat.leb_gt); unfold value, bit; cbn [fst snd]; lia.
Qed.
Theorem one_digit q r d : r <= 2*q ->
  receive (flags q r) d = next_bit (q*q+r) d.
Proof. intro hr; unfold next_bit; rewrite root_step by exact hr; rewrite low_bit; apply flags_trial. Qed.

Definition advance A d := 4*A + value d.
Fixpoint digits_of_root A (ds : list digit) : list bool :=
  match ds with [] => [] | d::tail => next_bit A d :: digits_of_root (advance A d) tail end.
Fixpoint extend A (ds : list digit) :=
  match ds with [] => A | d::tail => extend (advance A d) tail end.
Fixpoint pack q (bs : list bool) :=
  match bs with [] => q | b::tail => pack (2*q + bit b) tail end.

Fixpoint resume q r (ds : list digit) : list bool :=
  match ds with
  | [] => []
  | d::tail =>
    let b := receive (flags q r) d in
    let rem := if b then 4*r+value d-(4*q+1) else 4*r+value d in
    b :: resume (2*q+bit b) rem tail
  end.

Lemma update_valid q r d (hr : r <= 2*q) :
  let b := receive (flags q r) d in
  let rem := if b then 4*r+value d-(4*q+1) else 4*r+value d in
  advance (q*q+r) d = (2*q+bit b)*(2*q+bit b)+rem /\ rem <= 2*(2*q+bit b).
Proof.
  rewrite flags_trial; unfold trial, advance. pose proof (value_bound d).
  destruct (4*q+1 <=? 4*r+value d) eqn:test; cbn [bit];
    [apply Nat.leb_le in test|apply Nat.leb_gt in test]; nia.
Qed.
Theorem resume_correct ds q r : r <= 2*q -> resume q r ds = digits_of_root (q*q+r) ds.
Proof.
  revert q r; induction ds as [|d ds IH]; intros q r hr; [reflexivity|].
  cbn [resume digits_of_root]. f_equal; [now apply one_digit|].
  destruct (update_valid q r d hr) as [update bound]; rewrite update. now apply IH.
Qed.
Lemma pack_root A ds : pack (Nat.sqrt A) (digits_of_root A ds) = Nat.sqrt (extend A ds).
Proof.
  revert A; induction ds as [|d ds IH]; intro A; [reflexivity|]. cbn [pack digits_of_root extend].
  assert (step : Nat.sqrt (advance A d) = 2*Nat.sqrt A + bit (next_bit A d)).
  { remember (Nat.sqrt A) as q. pose proof (root_accepted A) as legal; rewrite <- Heqq in legal.
    apply accepted_remainders in legal as [r [hr eq]]. subst A.
    unfold advance; rewrite <- one_digit by exact hr. rewrite root_step by exact hr. now rewrite flags_trial. }
  rewrite <- step; apply IH.
Qed.

(* All integers in a bounded fibre really occur, even at a common prefix length. *)
Lemma extend_snoc A ds d : extend A (ds ++ [d]) = advance (extend A ds) d.
Proof. revert A; induction ds; intro A; [reflexivity|apply IHds]. Qed.

Theorem reachable n A : A < 4^n -> exists ds, length ds = n /\ extend 0 ds = A.
Proof.
  revert A; induction n as [|n IH]; intros A bound.
  - exists []; cbn in *; lia.
  - assert (high : A/4 < 4^n) by (apply Nat.Div0.div_lt_upper_bound; now rewrite Nat.pow_succ_r' in bound).
    destruct (IH _ high) as [pre [len val]].
    assert (low : exists d, value d = A mod 4).
    { pose proof (Nat.mod_upper_bound A 4 ltac:(lia)).
      destruct (A mod 4) as [|[|[|[|k]]]]; try lia.
      - now exists (false,false).
      - now exists (false,true).
      - now exists (true,false).
      - now exists (true,true). }
    destruct low as [d hd]; exists (pre++[d]); split.
    + rewrite length_app,len; cbn; lia.
    + rewrite extend_snoc,val; unfold advance; rewrite hd; symmetry; apply Nat.div_mod; lia.
Qed.

Definition zero_digit : digit := (false,false).
Lemma zero_extension A k : extend A (repeat zero_digit k) = A * (2^k) * (2^k).
Proof.
  revert A; induction k as [|k IH]; intro A; [cbn; lia|].
  cbn [repeat extend]. rewrite IH. change (value zero_digit) with 0.
  unfold advance; change (value zero_digit) with 0. rewrite Nat.pow_succ_r' by lia; ring.
Qed.

(* Scaling by T^2 puts the next square within reach of even the next
   radicand. The gap from u^2 to (u+1)^2 is only 2u+1. *)
Lemma scaled_separates q A B T : accepted A q -> A < B -> 2*(q+1) <= T ->
  Nat.sqrt (A*T*T) < Nat.sqrt (B*T*T).
Proof.
  intros [_ upper] lt size.
  set (u := Nat.sqrt (A*T*T)).
  assert (u < (q+1)*T).
  { unfold u. apply Nat.sqrt_lt_square. nia. }
  pose proof (Nat.sqrt_spec' (A*T*T)) as bounds; fold u in bounds.
  assert (space : 2*u+1 <= T*T) by nia.
  assert (sq : S u * S u <= B*T*T) by nia.
  pose proof (Nat.sqrt_spec' (B*T*T)); nia.
Qed.

Definition witness_length q := Nat.log2_up (2*(q+1)).
Theorem common_zeros q r s : r < s -> s <= 2*q ->
  digits_of_root (q*q+r) (repeat zero_digit (witness_length q)) <>
  digits_of_root (q*q+s) (repeat zero_digit (witness_length q)).
Proof.
  intros lt bound same.
  assert (legal : forall t, t <= 2*q -> accepted (q*q+t) q) by (unfold accepted; intros; nia).
  pose proof (pack_root (q*q+r) (repeat zero_digit (witness_length q))) as left.
  pose proof (pack_root (q*q+s) (repeat zero_digit (witness_length q))) as right.
  rewrite (accepted_root _ _ (legal r ltac:(lia))), zero_extension, same in left.
  rewrite (accepted_root _ _ (legal s bound)), zero_extension in right.
  assert (enough : 2*(q+1) <= 2^(witness_length q)).
  { unfold witness_length. apply Nat.log2_up_le_pow2; lia. }
  pose proof (scaled_separates q (q*q+r) (q*q+s) _ (legal r ltac:(lia)) ltac:(lia) enough); lia.
Qed.

Theorem flag_thresholds q r :
  (fst (flags q r) = true <-> (2*q+1)^2 < 4*(q*q+r)) /\
  (snd (flags q r) = true <-> 4*(q*q+r)+1 = (2*q+1)^2).
Proof.
  unfold flags; cbn [fst snd]; rewrite Nat.ltb_lt, Nat.eqb_eq.
  replace ((2*q+1)^2) with (4*(q*q)+4*q+1) by (cbn [Nat.pow]; ring).
  rewrite Nat.mul_add_distr_l; lia.
Qed.
