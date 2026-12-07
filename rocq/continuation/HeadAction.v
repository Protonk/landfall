From Stdlib Require Import List Arith PeanoNat Lia ZArith QArith.
Import ListNotations.
Local Open Scope nat_scope.

Inductive continuation := Stop | AppendTwo.
Definition lift n := inject_Z (Z.of_nat n).
Definition digit a (t : Q) := ((2 - t) / lift (2^a))%Q.
Fixpoint head_action h t :=
  match h with [] => t | a :: tail => digit a (head_action tail t) end.
Definition probe e := match e with Stop => 0%Q | AppendTwo => head_action [2] 0%Q end.

(* At sum two the scale is eight. Keep both spellings of the terminal value. *)
Example two_heads :
  (8 * head_action [2%nat] (probe Stop) == 4)%Q /\
  (8 * head_action [1%nat;1%nat] (probe Stop) == 4)%Q /\
  (8 * head_action [2%nat] (probe AppendTwo) == 3)%Q /\
  (8 * head_action [1%nat;1%nat] (probe AppendTwo) == 5)%Q.
Proof. vm_compute; repeat split. Qed.

Definition total := fold_right Nat.add 0.
Definition legal s h := Forall (lt 0) h /\ total h = s.
Definition frame s := 2^(S s).

(* Multiplying H_a(t) by the new frame cancels the factor 2^a. *)
Fixpoint scaled h e :=
  match h with
  | [] => match e with Stop => 0 | AppendTwo => 1 end
  | _ :: tail => 2 * frame (total tail) - scaled tail e
  end.
Definition answer h e j := Nat.testbit (scaled h e) j.

Example bit_two :
  answer [2] AppendTwo 2 = false /\ answer [1;1] AppendTwo 2 = true.
Proof. split; reflexivity. Qed.

Lemma frame_plus a s : frame (a+s) = 2^a * frame s.
Proof. unfold frame. rewrite <- Nat.pow_add_r. f_equal; lia. Qed.

Lemma scaled_bounds h e : Forall (lt 0) h ->
  scaled h e <= frame (total h) /\
  (e = AppendTwo -> 0 < scaled h e < frame (total h)).
Proof.
  intro positive. induction positive as [|a tail ha _ [bound inside]].
  - change (frame (total [])) with 2. destruct e; cbn [scaled].
    + split; [lia|discriminate].
    + split; [lia|intro; lia].
  - change (total (a::tail)) with (a + total tail).
    cbn [scaled]. rewrite frame_plus.
    assert (two : 2 <= 2^a) by (change (2^1 <= 2^a); apply Nat.pow_le_mono_r; lia).
    assert (wide : 2 * frame (total tail) <= 2^a * frame (total tail)) by nia.
    split; [lia|intro app; specialize (inside app); lia].
Qed.

Lemma lift_mul a b : lift (a*b) = (lift a * lift b)%Q.
Proof. unfold lift. now rewrite Nat2Z.inj_mul, inject_Z_mult. Qed.

Lemma lift_sub a b : b <= a -> lift (a-b) = (lift a - lift b)%Q.
Proof.
  intro H. unfold lift. rewrite Nat2Z.inj_sub by assumption.
  unfold Z.sub, Qminus. now rewrite inject_Z_plus, inject_Z_opp.
Qed.

Theorem scaled_action h e : Forall (lt 0) h ->
  (lift (scaled h e) == lift (frame (total h)) * head_action h (probe e))%Q.
Proof.
  intro positive. induction positive as [|a tail ha valid IH].
  - destruct e; reflexivity.
  - change (total (a::tail)) with (a + total tail).
    cbn [scaled head_action]; unfold digit.
    rewrite frame_plus, lift_sub by (pose proof (proj1 (scaled_bounds tail e valid)); lia).
    rewrite !lift_mul, IH. change (lift 2) with 2%Q.
    field. change (~ (inject_Z (Z.of_nat (2^a)) == inject_Z 0)%Q).
    rewrite inject_Z_injective.
    change (Z.of_nat (2^a) <> Z.of_nat 0). intro E.
    apply Nat2Z.inj in E. exact (Nat.pow_nonzero 2 a ltac:(lia) E).
Qed.

(* A binary index on floor(log2(s+1))+1 wires. Padded addresses read zero. *)
Definition fits s j := j < 2^(S (Nat.log2 (S s))).

Lemma fits_frame s j : j <= S s -> fits s j.
Proof. intro H. unfold fits. pose proof (Nat.log2_spec (S s) ltac:(lia)). lia. Qed.

Lemma padded_bit s h e j : legal s h -> S s < j -> answer h e j = false.
Proof.
  intros [valid <-] high. unfold answer. apply Nat.bits_above_log2.
  pose proof (Nat.log2_le_mono _ _ (proj1 (scaled_bounds h e valid))) as bound.
  unfold frame in bound. rewrite Nat.log2_pow2 in bound by lia. lia.
Qed.
