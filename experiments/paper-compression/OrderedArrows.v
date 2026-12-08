From Stdlib Require Import Reals Lra.
Local Open Scope R_scope.

Section OrderedArrows.
Variables (mark : R -> R -> Prop) (arrow : R -> R -> R -> Prop).
Variables theta h L U : R.
Hypothesis ordered : forall x v y w, mark x v -> mark y w -> x <= y -> v <= w.
Hypothesis checked : forall s a b, arrow s a b ->
  mark s a /\ mark (s + theta) b /\ L <= b - a /\ b - a <= U.
Hypothesis cover : forall x,
  (exists s a b, x - h <= s /\ s <= x /\ arrow s a b) /\
  (exists s a b, x <= s /\ s <= x + h /\ arrow s a b).

Theorem bracket_after t v (start : mark t v) n :
  (exists x y, mark x y /\ t + INR n * (theta - h) <= x /\ y <= v + INR n * U) /\
  (exists x y, mark x y /\ x <= t + INR n * (theta + h) /\ v + INR n * L <= y).
Proof.
  induction n as [|n [left_chain right_chain]].
  - split; exists t, v; split; [exact start | simpl; lra | exact start | simpl; lra].
  - destruct left_chain as (x & y & point_xy & xpos & yhi).
    destruct right_chain as (z & w & point_zw & zpos & wlo).
    destruct (proj1 (cover x)) as (s & a & b & smin & sx & first).
    destruct (proj2 (cover z)) as (r & c & d & zr & rmax & second).
    destruct (checked s a b first) as (sa & sb & _ & bhi).
    destruct (checked r c d second) as (rc & rd & dlo & _).
    pose proof (ordered s a x y sa point_xy sx).
    pose proof (ordered z w r c point_zw rc zr).
    rewrite S_INR. split.
    + exists (s + theta), b. repeat split; try assumption; nra.
    + exists (r + theta), d. repeat split; try assumption; nra.
Qed.

Theorem landmark_squeeze t v i j B G e m n
  (target : mark t v) (low_anchor : mark i i) (high_anchor : mark j j)
  (hh : 0 <= h) (he : 0 <= e) (step_lo : theta - e <= L) (step_hi : U <= theta + e)
  (hm : INR m <= B) (hn : INR n <= B)
  (low : t - B*h - G <= i + INR m*theta <= t - B*h)
  (high : t + B*h <= j + INR n*theta <= t + B*h + G) :
  Rabs (v-t) <= G + B*(h+e).
Proof.
  destruct (proj1 (bracket_after j j high_anchor n)) as (x & y & xy & xpos & yhi).
  destruct (proj2 (bracket_after i i low_anchor m)) as (z & w & zw & zpos & wlo).
  destruct high as [high_min high_max]. destruct low as [low_min low_max].
  assert (tx : t <= x) by (pose proof (Rmult_le_compat_r _ _ _ hh hn); nra).
  assert (zt : z <= t) by (pose proof (Rmult_le_compat_r _ _ _ hh hm); nra).
  apply Rabs_le. split.
  - pose proof (ordered z w t v zw target zt).
    pose proof (Rmult_le_compat_r _ _ _ he hm).
    pose proof (Rmult_le_compat_l _ _ _ (pos_INR m) step_lo). nra.
  - pose proof (ordered t v x y target xy tx).
    pose proof (Rmult_le_compat_r _ _ _ he hn).
    pose proof (Rmult_le_compat_l _ _ _ (pos_INR n) step_hi). nra.
Qed.
End OrderedArrows.
Print Assumptions landmark_squeeze.
