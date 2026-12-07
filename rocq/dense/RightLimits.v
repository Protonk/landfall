From Stdlib Require Import Reals Psatz Classical_Prop.
Local Open Scope R_scope.

Definition nondecreasing (F : R -> R) :=
  forall t u, t <= u -> F t <= F u.

Section RightLimits.
Variable F : R -> R.
Hypothesis ordered : nondecreasing F.

(* Take the supremum of the lower bounds of the values strictly to the right. *)
Definition lower_at t b := forall u, t < u -> b <= F u.
Lemma lower_bounded t : bound (lower_at t).
Proof. exists (F (t+1)). intros b lower. apply lower; lra. Qed.
Lemma lower_inhabited t : exists b, lower_at t b.
Proof. exists (F t); intros u lt; apply ordered; lra. Qed.
Definition right_value t :=
  proj1_sig (completeness _ (lower_bounded t) (lower_inhabited t)).
Lemma right_spec t : is_lub (lower_at t) (right_value t).
Proof. exact (proj2_sig (completeness _ (lower_bounded t) (lower_inhabited t))). Qed.
Lemma below_right t b : lower_at t b -> b <= right_value t.
Proof. apply (proj1 (right_spec t)). Qed.
Lemma right_below t u : t < u -> right_value t <= F u.
Proof.
  intro lt; apply (proj2 (right_spec t)); intros b lower; now apply lower.
Qed.
Lemma assigned_below_right t : F t <= right_value t.
Proof. apply below_right; intros u lt; apply ordered; lra. Qed.
Lemma right_order : nondecreasing right_value.
Proof.
  intros t u le; apply below_right; intros v lt; apply right_below; lra.
Qed.

Lemma right_limit t eps : 0 < eps -> exists v, t < v /\
  forall u, t < u <= v -> right_value t <= F u < right_value t + eps.
Proof.
  intro pos. destruct (classic (exists v, t < v /\ F v < right_value t + eps))
    as [[v [lt near]]|none].
  - exists v; split; [exact lt|]. intros u [lo hi]. split.
    + now apply right_below.
    + pose proof (ordered u v hi); lra.
  - exfalso. assert (right_value t + eps <= right_value t).
    { apply below_right. intros u lt. apply Rnot_lt_le. intro near.
      apply none; now exists u. }
    lra.
Qed.

(* A step identity on points arbitrarily close from above determines the
   infimum at both ends, even if the assigned values there differ from it. *)
Lemma right_translation d p
  (checks : forall t u, t < u -> exists v, t < v < u /\ F (v+d) = F v+p) :
  forall t, right_value (t+d) = right_value t+p.
Proof.
  intro t; apply Rle_antisym.
  - assert (right_value (t+d)-p <= right_value t).
    { apply below_right; intros u lt.
      destruct (checks t u lt) as [v [[lo hi] step]].
      pose proof (right_below (t+d) (v+d) ltac:(lra)).
      pose proof (ordered v u ltac:(lra)); lra. }
    lra.
  - apply below_right; intros u lt.
    destruct (checks t (u-d) ltac:(lra)) as [v [[lo hi] step]].
    pose proof (right_below t v lo).
    pose proof (ordered (v+d) u ltac:(lra)); lra.
Qed.

(* Once the right values lie on a line, recover the assigned value itself.
   A smaller assigned value would already be below the right value at an
   intermediate point on its left. *)
Theorem recover_assigned c (line : forall t, right_value t = t+c) :
  forall t, F t = t+c.
Proof.
  intro t. pose proof (assigned_below_right t). rewrite line in H.
  destruct (Rlt_dec (F t) (t+c)) as [lt|ge]; [|lra].
  pose proof (right_below ((F t-c+t)/2) t ltac:(lra)) as left_bound.
  rewrite line in left_bound; lra.
Qed.
End RightLimits.

Lemma iterate_translation (F : R -> R) d p (move : forall t, F (t+d) = F t+p) n :
  F (INR n*d) = F 0 + INR n*p.
Proof.
  induction n; [cbn; rewrite !Rmult_0_l; ring|].
  rewrite S_INR, Rmult_plus_distr_r, Rmult_1_l, move, IHn; ring.
Qed.

Lemma bounded_rate d p B : (forall n, -B <= INR n*(p-d) <= B) -> p = d.
Proof.
  intro bounded. destruct (Rtotal_order p d) as [less|[eq|more]]; [|exact eq|].
  - destruct (INR_archimed (d-p) B ltac:(lra)) as [n big].
    specialize (bounded n); nra.
  - destruct (INR_archimed (p-d) B ltac:(lra)) as [n big].
    specialize (bounded n); lra.
Qed.

Lemma dense_line (F : R -> R) c (ordered : nondecreasing F)
  (points : forall a b, a < b -> exists s, a < s < b /\ F s = s+c) :
  forall t, F t = t+c.
Proof.
  intro t; destruct (Rtotal_order (F t) (t+c)) as [low|[eq|high]]; [|exact eq|].
  - destruct (points (F t-c) t ltac:(lra)) as [s [[lo hi] line]].
    pose proof (ordered s t ltac:(lra)); lra.
  - destruct (points t (F t-c) ltac:(lra)) as [s [[lo hi] line]].
    pose proof (ordered t s ltac:(lra)); lra.
Qed.
