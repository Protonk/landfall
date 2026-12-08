From Stdlib Require Import List QArith Qabs.
From Continuation Require Import HeadAction GapQueries.
Import ListNotations.

Section Repair.
  Context {H R A : Type} (observe : H -> R) (r : R)
    (available : A -> Prop) (right : H -> A -> Prop).

  Definition WorksAt (write : R -> A) :=
    available (write r) /\ forall h, observe h = r -> right h (write (observe h)).

  Theorem common_repair_iff :
    (exists write, WorksAt write) <->
    exists a, available a /\ forall h, observe h = r -> right h a.
  Proof.
    split.
    - intros [write [can correct]]. exists (write r). split; [exact can|].
      intros h same. rewrite <- same. now apply correct.
    - intros [a [can correct]]. exists (fun _ => a). split; assumption.
  Qed.
End Repair.

(* S = 2. The private gap encodes [2] or [1;1]. The slip gives the stopped
   integer in eighths. The appended 2, copied line and notice are public. *)
Definition stopped (gap : bool) := scaled (digits [gap]) Stop.
Definition continued (gap : bool) := head_action (digits [gap]) (probe AppendTwo).

Example ledger_values : (stopped false = 4%nat /\ stopped true = 4%nat) /\
    ((continued false == 3#8)%Q /\ (continued true == 5#8)%Q).
Proof. repeat split. Qed.

Theorem no_exact_value :
  ~ exists write, WorksAt stopped 4%nat (fun _ : Q => True)
      (fun h a => a == continued h)%Q write.
Proof.
  intros trial. destruct (proj1 (common_repair_iff _ _ _ _) trial) as [a [_ correct]].
  assert (both : (continued false == continued true)%Q).
  { transitivity a; [symmetry|]; apply correct; reflexivity. }
  discriminate both.
Qed.

Theorem magnitude_one_eighth :
  WorksAt stopped 4%nat (fun _ : Q => True)
    (fun h a => a == Qabs (continued h - head_action (digits [h]) (probe Stop)))%Q
    (fun _ => (1#8)%Q).
Proof. split; [exact I|]. intros [] _; reflexivity. Qed.
