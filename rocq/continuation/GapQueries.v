From Stdlib Require Import List Arith PeanoNat Lia Bool.
From Continuation Require Import HeadAction.
Import ListNotations.

(* Read gaps left to right. A cut starts a new digit, an uncut gap
   extends the first digit of the remaining row by one position. *)
Definition lengthen h :=
  match h with [] => [] | a :: rest => S a :: rest end.
Fixpoint digits (mask : list bool) :=
  match mask with
  | [] => [1]
  | true :: rest => 1 :: digits rest
  | false :: rest => lengthen (digits rest)
  end.
Fixpoint cuts (h : list nat) :=
  match h with
  | [] => []
  | a :: tail => repeat false (pred a) ++
      match tail with [] => [] | _ :: _ => true :: cuts tail end
  end.

Theorem digits_legal xs : legal (S (length xs)) (digits xs).
Proof.
  induction xs as [|b xs [valid sum]].
  - split; [repeat constructor|reflexivity].
  - destruct b; cbn [digits length].
    + split; [constructor; [lia|exact valid]|].
      change (1 + total (digits xs) = S (S (length xs))). lia.
    + destruct (digits xs) as [|a rest].
      * discriminate sum.
      * cbn [lengthen]. inversion valid; subst. split; [constructor; auto with arith|].
        change (a + total rest = S (length xs)) in sum.
        change (S a + total rest = S (S (length xs))). lia.
Qed.

Lemma uncut_run k mask a tail : digits mask = a::tail ->
  digits (repeat false k ++ mask) = (k+a)::tail.
Proof. intro E. induction k; [exact E|]. cbn [repeat app digits]. now rewrite IHk. Qed.

Theorem digits_cuts h : Forall (lt 0) h -> h <> [] -> digits (cuts h) = h.
Proof.
  intro valid. induction valid as [|a tail pos valid IH]; intro nonempty; [contradiction|].
  destruct tail as [|b rest].
  - change (digits (repeat false (pred a) ++ []) = [a]).
    rewrite (uncut_run _ [] 1 [] eq_refl). f_equal; lia.
  - change (digits (repeat false (pred a) ++ true :: cuts (b::rest)) = a::b::rest).
    rewrite (uncut_run _ _ 1 (b::rest)).
    + f_equal; lia.
    + cbn [digits]. now rewrite IH by discriminate.
Qed.

Lemma cuts_length n h : legal (S n) h -> length (cuts h) = n.
Proof.
  intros [valid sum]. assert (nonempty : h <> []) by (intro E; subst; discriminate).
  pose proof (proj2 (digits_legal (cuts h))) as count.
  rewrite digits_cuts in count by assumption. lia.
Qed.

Theorem cuts_digits xs : cuts (digits xs) = xs.
Proof.
  induction xs as [|b xs IH]; [reflexivity|].
  destruct (digits_legal xs) as [valid sum].
  destruct (digits xs) as [|a tail] eqn:D; [discriminate sum|].
  pose proof (Forall_inv valid) as positive.
  destruct a as [|a]; [lia|]. destruct b; cbn [digits]; rewrite D.
  - change (true :: cuts (S a::tail) = true::xs). now rewrite IH.
  - change (false :: cuts (S a::tail) = false::xs). now rewrite IH.
Qed.

Definition appended mask := scaled (digits mask) AppendTwo.

Lemma appended_step b mask : appended (b::mask) =
  if b then 2 * frame (S (length mask)) - appended mask else appended mask.
Proof.
  unfold appended. destruct b; cbn [digits].
  - cbn [scaled]. now rewrite (proj2 (digits_legal mask)).
  - destruct (digits mask); reflexivity.
Qed.

Lemma appended_inside mask : 0 < appended mask < frame (S (length mask)).
Proof.
  destruct (digits_legal mask) as [valid sum]. rewrite <- sum.
  exact (proj2 (scaled_bounds _ AppendTwo valid) eq_refl).
Qed.

(* At digit 2 the tail is strictly interior. Prepending an uncut gap keeps
   the integer below the old frame; a cut reflects it strictly above it. *)
Theorem appended_injective xs ys : length xs = length ys ->
  appended xs = appended ys -> xs = ys.
Proof.
  revert ys. induction xs as [|b xs IH]; intros [|c ys] size equal;
    try discriminate size; [reflexivity|].
  injection size as size. rewrite !appended_step, size in equal.
  pose proof (appended_inside xs) as first. rewrite size in first.
  pose proof (appended_inside ys) as second.
  assert (b = c) by (destruct b, c; first [reflexivity|exfalso; lia]).
  subst c. f_equal. apply IH; [exact size|destruct b; lia].
Qed.

Record query := Ask { selector : continuation; index : nat }.
Definition highest_differing_bit_query xs ys :=
  Ask AppendTwo (Nat.log2 (Nat.lxor (appended xs) (appended ys))).

(* Original interface name. *)
Definition distinguish := highest_differing_bit_query.

Theorem distinguish_correct xs ys : length xs = length ys -> xs <> ys ->
  let q := distinguish xs ys in
  index q <= S (S (length xs)) /\ fits (S (length xs)) (index q) /\
  answer (digits xs) (selector q) (index q) <> answer (digits ys) (selector q) (index q).
Proof.
  intros size diff. cbn [distinguish highest_differing_bit_query index selector].
  set (z := Nat.lxor (appended xs) (appended ys)).
  assert (nonzero : z <> 0).
  { intro E. apply diff, appended_injective; [exact size|now apply Nat.lxor_eq]. }
  assert (bound : forall m, Nat.log2 (appended m) <= S (S (length m))).
  { intro m. pose proof (appended_inside m) as [_ inside].
    apply Nat.lt_le_incl, Nat.log2_le_mono in inside.
    unfold frame in inside. now rewrite Nat.log2_pow2 in inside by lia. }
  assert (legal_bit : Nat.log2 z <= S (S (length xs))).
  { unfold z. eapply Nat.le_trans; [apply Nat.log2_lxor|].
    apply Nat.max_lub; [apply bound|rewrite size; apply bound]. }
  split; [assumption|]. split; [now apply fits_frame|].
  pose proof (Nat.bit_log2 z nonzero) as top.
  change (Nat.testbit (Nat.lxor (appended xs) (appended ys)) (Nat.log2 z) = true) in top.
  rewrite Nat.lxor_spec in top. unfold answer; fold (appended xs) (appended ys).
  intro same. rewrite same, Bool.xorb_nilpotent in top. discriminate.
Qed.

Corollary highest_differing_bit_separates xs ys : length xs = length ys -> xs <> ys ->
  let q := highest_differing_bit_query xs ys in
  index q <= S (S (length xs)) /\ fits (S (length xs)) (index q) /\
  answer (digits xs) (selector q) (index q) <> answer (digits ys) (selector q) (index q).
Proof. apply distinguish_correct. Qed.
