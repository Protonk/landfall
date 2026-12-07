From Stdlib Require Import Reals Zfloor List Permutation Psatz.
From Dense Require Import Coordinates.
Local Open Scope R_scope.

(* N+1 different indices in N cells supply two distinct indices in one cell. *)
Local Lemma cell_collision (N : nat) (cell : nat -> nat)
  (fits : forall i, (cell i < N)%nat) :
  exists i j, (i < j)%nat /\ cell i = cell j.
Proof.
  assert (covered : Forall (fun i => Exists (fun v => cell i = v) (seq 0 N))
                           (seq 0 (S N))).
  { apply Forall_forall; intros i _. apply Exists_exists; exists (cell i).
    split; [apply in_seq; specialize (fits i); lia|reflexivity]. }
  destruct (Permutation_pigeonhole_rel _ covered ltac:(rewrite !length_seq; lia))
    as [i [j [rest [perm [v [_ [iv jv]]]]]]].
  pose proof (Permutation_NoDup perm (seq_NoDup _ _)) as nd.
  assert (i <> j) by (inversion nd; subst; intro; subst; simpl in *; tauto).
  destruct (Nat.lt_ge_cases i j); [exists i, j|exists j, i]; split; congruence || lia.
Qed.

(* The return may be just before or just after a whole turn. Irrationality
   rules out its being exactly a whole turn. *)
Theorem short_return theta (irr : irrational theta) eps : 0 < eps ->
  exists (k : nat) (z : Z) (w : R),
    (0 < k)%nat /\ INR k * theta = w + IZR z /\ 0 < Rabs w < eps.
Proof.
  intro tol. destruct (INR_archimed eps 1 tol) as [N fine].
  assert (size : 0 < INR N) by (pose proof (pos_INR N); nra).
  pose (s := fun i => phase (INR i * theta)).
  pose (cell := fun i => Zfloor (INR N * s i)).
  assert (bounds : forall i, (0 <= cell i < Z.of_nat N)%Z).
  { intro i; pose proof (phase_band (INR i * theta)) as hs; fold (s i) in hs.
    unfold cell. split.
    - apply Zfloor_lub. unfold unit_phase in hs; nra.
    - apply lt_IZR. rewrite <- INR_IZR_INZ. pose proof (Zfloor_bound (INR N * s i)).
      unfold unit_phase in hs; nra. }
  destruct (cell_collision N (fun i => Z.to_nat (cell i))) as [i [j [lt same]]].
  { intro i; specialize (bounds i); lia. }
  assert (eq_cell : cell i = cell j) by (pose proof (bounds i); pose proof (bounds j); lia).
  pose proof (Zfloor_bound (INR N * s i)) as bi; fold (cell i) in bi.
  pose proof (Zfloor_bound (INR N * s j)) as bj; fold (cell j) in bj.
  rewrite eq_cell in bi.
  set (w := s j - s i).
  assert (close : Rabs w < eps).
  { apply Rabs_def1; unfold w; apply (Rmult_lt_reg_l (INR N)); nra. }
  set (k := (j-i)%nat). set (z := (Zfloor (INR j*theta) - Zfloor (INR i*theta))%Z).
  assert (kpos : (0 < k)%nat) by (unfold k; lia).
  assert (displacement : INR k * theta = w + IZR z).
  { unfold k, w, s, phase, z; rewrite minus_INR by lia. rewrite minus_IZR; ring. }
  exists k, z, w; repeat split; try assumption.
  apply Rabs_pos_lt; intro zero. apply (irr z k kpos).
  apply (Rmult_eq_reg_r (INR k)); [|apply not_0_INR; lia].
  replace (IZR z / INR k * INR k) with (IZR z) by (field; apply not_0_INR; lia).
  rewrite zero in displacement; lra.
Qed.
