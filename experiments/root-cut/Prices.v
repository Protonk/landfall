From Stdlib Require Import List Arith PeanoNat Bool Lia.
From RootCut Require Import Root.
Import ListNotations.

(* q indexes a public, accepted fibre. A fixed-width message is an unsigned
   code less than 2^b. Only send sees r, equivalently the old A=q*q+r. *)
Definition fits {Q Y} q b (answer : nat -> Q -> Y) :=
  exists (send : nat -> nat) (read : nat -> Q -> Y),
  forall r, r <= 2*q -> send r < 2^b /\ forall x, read (send r) x = answer r x.

Definition one q r := next_bit (q*q+r).
Definition all_bits q r := digits_of_root (q*q+r).
Definition one_code q r := 2*bit (fst (flags q r)) + bit (snd (flags q r)).
Definition read_one code := receive (2 <=? code, Nat.odd code).

Lemma code_correct q r d : read_one (one_code q r) d = receive (flags q r) d.
Proof. unfold read_one, one_code. now destruct (flags q r) as [[] []]. Qed.
Lemma code_small q r : one_code q r < 4.
Proof. unfold one_code; destruct (flags q r) as [[] []]; cbv; auto. Qed.
Definition one_digit_input : digit := (false,true).

Lemma rows q : 1 <= q ->
  one q 0 one_digit_input = false /\ one q q one_digit_input = true /\
  one q 0 zero_digit = false /\ one q q zero_digit = false /\ one q (q+1) zero_digit = true.
Proof.
  intro pos; unfold one. repeat rewrite <- one_digit by lia.
  unfold receive, flags, zero_digit, one_digit_input; cbn [fst snd orb andb].
  destruct (Nat.ltb_spec0 q 0), (Nat.eqb_spec 0 q), (Nat.ltb_spec0 q q),
    (Nat.eqb_spec q q), (Nat.ltb_spec0 q (q+1)), (Nat.eqb_spec (q+1) q);
    simpl; intuition lia.
Qed.

Theorem one_price q b : 1 <= q -> (fits q b (one q) <-> 2 <= b).
Proof.
  intro pos; split.
  - intros [send [read correct]].
    pose proof (proj1 (correct 0 ltac:(lia))) as b0.
    pose proof (proj1 (correct q ltac:(lia))) as b1.
    pose proof (proj1 (correct (q+1) ltac:(lia))) as b2.
    destruct (rows q pos) as [lo [mid [lo0 [mid0 hi0]]]].
    assert (sep : forall r s d, r <= 2*q -> s <= 2*q ->
      one q r d <> one q s d -> send r <> send s).
    { intros r s d hr hs diff eq; apply diff.
      now rewrite <- (proj2 (correct r hr)), <- (proj2 (correct s hs)), eq. }
    assert (send 0 <> send q) by (apply (sep _ _ one_digit_input); lia || congruence).
    assert (send 0 <> send (q+1)) by (apply (sep _ _ zero_digit); lia || congruence).
    assert (send q <> send (q+1)) by (apply (sep _ _ zero_digit); lia || congruence).
    destruct b as [|[|b]]; cbn in *; lia.
  - intro enough; exists (one_code q), read_one; intros r hr; split.
    + eapply Nat.lt_le_trans; [apply code_small|exact (Nat.pow_le_mono_r 2 2 b ltac:(lia) enough)].
    + intro d; rewrite code_correct; now apply one_digit.
Qed.

Theorem zero_root b : fits 0 b (one 0).
Proof.
  exists (fun _ => 0), (fun _ d => fst d || snd d); intros r hr; assert (r=0) by lia; subst.
  split; [pose proof (Nat.pow_nonzero 2 b ltac:(lia)); lia|].
  intro d; unfold one; rewrite <- one_digit by lia; reflexivity.
Qed.
Theorem stop_price q : fits q 0 (fun (_ : nat) (_ : unit) => q).
Proof. exists (fun _ => 0), (fun _ _ => q); auto. Qed.

Definition early_fits q b := exists (send : nat -> digit -> nat) (read : nat -> digit -> bool),
  forall r d, r <= 2*q -> send r d < 2^b /\ read (send r d) d = one q r d.
Theorem early_price q b : 1 <= q -> (early_fits q b <-> 1 <= b).
Proof.
  intro pos; split.
  - intros [send [read correct]]. destruct b; [|lia].
    destruct (correct 0 one_digit_input ltac:(lia)) as [a lo],
      (correct q one_digit_input ltac:(lia)) as [c mid].
    cbn in a,c. assert (same : send 0 one_digit_input = send q one_digit_input) by lia.
    rewrite same in lo. destruct (rows q pos) as [low [middle _]]; congruence.
  - intro enough; exists (fun r d => bit (receive (flags q r) d)), (fun v _ => Nat.odd v).
    intros r d hr; unfold one; rewrite <- (one_digit q r d hr).
    assert (two : 2 <= 2^b) by exact (Nat.pow_le_mono_r 2 1 b ltac:(lia) enough).
    destruct (receive (flags q r) d); cbn; auto with arith.
Qed.

Theorem early_zero b : early_fits 0 b.
Proof.
  destruct (zero_root b) as [send [read correct]].
  exists (fun r _ => send r), read; intros r d hr.
  destruct (correct r hr) as [bound answers]; auto.
Qed.

(* If the early digit bus also dies, even q=0 must deliver the verdict. *)
Definition verdict_only q b := exists (send : nat -> digit -> nat) (read : nat -> bool),
  forall r d, r <= 2*q -> send r d < 2^b /\ read (send r d) = one q r d.
Theorem verdict_only_price q b : verdict_only q b <-> 1 <= b.
Proof.
  split.
  - intros [send [read correct]]. destruct b; [|lia].
    destruct (correct q zero_digit ltac:(lia)) as [a lo],
      (correct q one_digit_input ltac:(lia)) as [c hi].
    cbn in a,c. assert (send q zero_digit = send q one_digit_input) by lia.
    rewrite H, hi in lo. unfold one in lo; rewrite <- !one_digit in lo by lia.
    unfold receive, flags, zero_digit, one_digit_input in lo.
    rewrite Nat.ltb_irrefl, Nat.eqb_refl in lo; discriminate.
  - intro enough. exists (fun r d => bit (receive (flags q r) d)), Nat.odd.
    intros r d hr; unfold one; rewrite <- one_digit by exact hr.
    assert (two : 2 <= 2^b) by exact (Nat.pow_le_mono_r 2 1 b ltac:(lia) enough).
    destruct (receive (flags q r) d); cbn; auto with arith.
Qed.

Theorem suffix_price q b : fits q b (all_bits q) <-> Nat.log2_up (2*q+1) <= b.
Proof.
  rewrite <- Nat.log2_up_le_pow2 by lia; split.
  - intros [send [read correct]]. set (inputs := seq 0 (2*q+1)).
    assert (valid : forall r, In r inputs -> r <= 2*q) by (intros r h; apply in_seq in h; lia).
    assert (apart : forall r s, r < s -> s <= 2*q -> send r <> send s).
    { intros r s lt bound merge; apply (common_zeros q r s lt bound).
      apply (eq_trans (eq_sym (proj2 (correct r ltac:(lia)) _))).
      rewrite merge; apply (proj2 (correct s bound)). }
    assert (unique : NoDup (map send inputs)).
    { apply NoDup_map_NoDup_ForallPairs; [|apply seq_NoDup].
      intros r s hr hs eq; apply valid in hr, hs. destruct (Nat.lt_trichotomy r s) as [lt|[->|lt]];
        [exfalso; apply (apart _ _ lt hs)|reflexivity|exfalso; apply (apart _ _ lt hr)]; auto. }
    assert (included : incl (map send inputs) (seq 0 (2^b))).
    { intros msg [r [<- hr]]%in_map_iff; apply in_seq; pose proof (proj1 (correct r (valid _ hr))); lia. }
    pose proof (NoDup_incl_length unique included) as count.
    unfold inputs in count; now rewrite length_map, !length_seq in count.
  - intro enough; exists (fun r => r), (fun msg ds => resume q msg ds).
    intros r hr; split; [lia|intro ds; now apply resume_correct].
Qed.

(* At q=2 the first query contains d alone. Dido can remember d when e arrives. *)
Definition two_at_two r (query : digit * option digit) :=
  let '(d, later) := query in
  match later with None => next_bit (4+r) d | Some e => next_bit (advance (4+r) d) e end.
Definition finish_two (reply : digit * option digit -> bool) d e :=
  pack 2 [reply (d,None); reply (d,Some e)].
Definition two_columns reply :=
  (finish_two reply zero_digit one_digit_input, finish_two reply one_digit_input zero_digit).

Theorem two_digit_price b : fits 2 b two_at_two <-> 3 <= b.
Proof.
  split.
  - intros [send [read correct]].
    assert (distinct : NoDup (map (fun r => two_columns (two_at_two r)) (seq 0 5))).
    { change (NoDup [(8,8); (9,9); (9,10); (10,10); (11,11)]).
      repeat constructor; simpl; intuition congruence. }
    assert (seen : map (fun msg => two_columns (read msg)) (map send (seq 0 5)) =
                   map (fun r => two_columns (two_at_two r)) (seq 0 5)).
    { rewrite map_map. apply map_ext_in. intros r hr; apply in_seq in hr.
      destruct (correct r ltac:(lia)) as [_ answer]. unfold two_columns, finish_two; now rewrite !answer. }
    rewrite <- seen in distinct; apply NoDup_map_inv in distinct.
    assert (inside : incl (map send (seq 0 5)) (seq 0 (2^b))).
    { intros msg [r [<- hr]]%in_map_iff; apply in_seq in hr; apply in_seq.
      pose proof (proj1 (correct r ltac:(lia))); lia. }
    pose proof (NoDup_incl_length distinct inside) as room.
    rewrite length_map, !length_seq in room. destruct b as [|[|[|b]]]; simpl in *; lia.
  - intro enough. exists (fun r => r), two_at_two; intros r hr; split; [|reflexivity].
    assert (room : 8 <= 2^b) by exact (Nat.pow_le_mono_r 2 3 b ltac:(lia) enough). lia.
Qed.

Theorem two_digit_collision d e : exists r, r < 4 /\
  finish_two (two_at_two r) d e = finish_two (two_at_two (S r)) d e.
Proof.
  assert (collision : existsb (fun r => finish_two (two_at_two r) d e =?
                               finish_two (two_at_two (S r)) d e) (seq 0 4) = true).
  { destruct d as [[] []], e as [[] []]; reflexivity. }
  apply existsb_exists in collision as [r [within same]].
  exists r; apply in_seq in within; apply Nat.eqb_eq in same; split; [lia|exact same].
Qed.
