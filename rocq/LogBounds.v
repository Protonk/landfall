From Stdlib Require Import Reals QArith Qreals RMicromega Psatz.
From Bookmark Require Import Receiver.
Local Open Scope R_scope.

Definition log2 (r : Q) := ln (Q2R r) / ln 2.
Definition day (x : Q) := log2 x - (Q2R x - 1).
Definition encloses r c := Q2R (left_edge c) <= log2 r < Q2R (right_edge c).

Lemma two_real : Q2R 2 = 2.
Proof. change (2 * /1 = 2). field. Qed.

Lemma positive_real r : (0 < r)%Q -> 0 < Q2R r.
Proof. intro pos. rewrite <- Q2R_0. now apply Qlt_Rlt. Qed.

Lemma fraction_order a b c d : 0 < b -> 0 < d ->
  (a / b <= c / d <-> a * d <= c * b).
Proof.
  intros hb hd.
  replace (a*d) with (a/b * (b*d)) by (field; lra).
  replace (c*b) with (c/d * (b*d)) by (field; lra).
  split; [apply Rmult_le_compat_r|apply Rmult_le_reg_r]; nra.
Qed.

(* Clearing the rational cut uses only powers at integer exponents. The
   logarithm appears here, on the specification side of the equivalence. *)
Theorem power_cut_spec r p d : (0 < r)%Q ->
  (power_cut r p d = true <-> Q2R (p#d) <= log2 r).
Proof.
  intro pos. pose proof (positive_real _ pos) as rpos.
  unfold power_cut. rewrite Qle_bool_iff.
  assert (cast : forall a b, (a <= b)%Q <-> Q2R a <= Q2R b)
    by (intros; split; [apply Qle_Rle|apply Rle_Qle]).
  rewrite cast. rewrite !Q2RpowerRZ by
    (left; first [discriminate | exact (Qnot_eq_sym _ _ (Qlt_not_eq _ _ pos))]).
  rewrite two_real, !powerRZ_Rpower by lra.
  unfold Rpower, log2.
  change (exp (IZR p * ln 2) <= exp (IZR (Zpos d) * ln (Q2R r)) <->
    IZR p / IZR (Zpos d) <= ln (Q2R r) / ln 2).
  rewrite fraction_order by (first [apply IZR_lt; reflexivity | pose proof ln_lt_2; lra]).
  rewrite (Rmult_comm (ln (Q2R r))).
  split; intro Hle; apply Rnot_lt_le; intro Hlt.
  - apply exp_increasing in Hlt; lra.
  - apply exp_lt_inv in Hlt; lra.
Qed.

Lemma doubled_edge k d : Q2R ((2*k)%Z # xO d) = Q2R (k#d).
Proof.
  apply Qeq_eqR. unfold Qeq.
  change (2*k*Zpos d = k*(2*Zpos d))%Z. ring.
Qed.

Lemma bisect_encloses r c : (0 < r)%Q -> encloses r c -> encloses r (bisect r c).
Proof.
  destruct c as [k d]. intros pos [lo hi].
  unfold encloses, bisect, left_edge, right_edge in *; cbn [slot denominator] in *.
  destruct (power_cut r (2*k+1) (xO d)) eqn:cut.
  - split; [now apply power_cut_spec|].
    replace (2*k+1+1)%Z with (2*(k+1))%Z by ring. now rewrite doubled_edge.
  - split; [now rewrite doubled_edge|].
    apply Rnot_le_lt. intro above. apply (proj2 (power_cut_spec _ _ _ pos)) in above.
    congruence.
Qed.

Theorem grid_enclosure r bits : (1 <= r < 2)%Q -> encloses r (grid r bits).
Proof.
  intros [lo hi]. assert (pos : (0 < r)%Q) by lra.
  induction bits as [|n IH]; [|now apply bisect_encloses].
  split.
  - apply (proj1 (power_cut_spec r 0 1 pos)). now apply Qle_bool_iff.
  - apply Rnot_le_lt. intro above.
    apply (proj2 (power_cut_spec r 1 1 pos)), Qle_bool_iff in above.
    change (2 <= r)%Q in above. lra.
Qed.
