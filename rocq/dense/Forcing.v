From Stdlib Require Import Reals Zfloor Psatz.
From Dense Require Import Coordinates RightLimits.
Local Open Scope R_scope.

Definition lift f t := IZR (Zfloor t) + f (native (phase t)).

Lemma lift_turn f t z : lift f (t + IZR z) = lift f t + IZR z.
Proof. unfold lift; rewrite Zfloor_addz, phase_translate, plus_IZR; ring. Qed.
Lemma lift_mark f x : binade x -> lift f (log2 x) = f x.
Proof.
  intro hx; pose proof (log_band x hx) as hs.
  unfold lift; rewrite phase_unit, (Zfloor_eq 0 (log2 x)) by (unfold unit_phase in *; lra).
  rewrite native_log by (unfold binade in hx; lra). ring.
Qed.

Lemma lift_order f (legal : reading f) : nondecreasing (lift f).
Proof.
  intros t u le. pose proof (Zfloor_le t u le) as floors.
  pose proof (native_band _ (phase_band t)) as tband.
  pose proof (native_band _ (phase_band u)) as uband.
  unfold lift. destruct (Z.eq_dec (Zfloor t) (Zfloor u)) as [same|different].
  - rewrite same. apply Rplus_le_compat_l, (in_order _ legal); auto.
    apply native_order; unfold phase; rewrite same; lra.
  - assert (IZR (Zfloor t + 1) <= IZR (Zfloor u)) by (apply IZR_le; lia).
    rewrite plus_IZR in H.
    pose proof (in_range _ legal _ tband). pose proof (in_range _ legal _ uband); lra.
Qed.
Lemma lift_near f (legal : reading f) t : t-1 <= lift f t <= t+1.
Proof.
  pose proof (in_range _ legal _ (native_band _ (phase_band t))).
  unfold lift; pose proof (Zfloor_bound t); lra.
Qed.

Lemma dense_lifts m called (dense : dense_starts m called) a b : a < b ->
  exists n z, called n /\ a < log2 (orbit m n) + IZR z < b.
Proof.
  intro lt. pose proof (phase_band a) as [lo hi].
  set (endpt := Rmin 1 (phase a + (b-a))).
  assert (inside : phase a < endpt) by (unfold endpt; apply Rmin_glb_lt; lra).
  destruct (dense_phases _ _ dense _ _ lo inside (Rmin_l _ _)) as [n [call bounds]].
  exists n, (Zfloor a); split; [exact call|].
  pose proof (Rmin_r 1 (phase a + (b-a))); unfold endpt, phase in *; lra.
Qed.

Lemma checked_lift f m p x : 1 < m < 2 -> binade x -> pays_at f m p x ->
  forall z, lift f (log2 x + IZR z + log2 m) = lift f (log2 x + IZR z) + p.
Proof.
  intros hm hx pay z. pose proof (log_move m x hm hx) as move.
  replace (log2 x + IZR z + log2 m) with (log2 (step m x) + IZR (carryZ m x + z))
    by (rewrite plus_IZR, carry_real; lra).
  rewrite !lift_turn, !lift_mark by auto using step_band.
  rewrite plus_IZR, carry_real. unfold pays_at, passes in pay; lra.
Qed.

(* The promised piece may be any real. Dense passing calls already fix it. *)
Theorem dense_forces_reading m called f p (hm : 1 < m < 2)
  (legal : reading f) (dense : dense_starts m called) (pass : pays_on f m called p) :
  p = log2 m /\ forall x, binade x -> f x = log2 x.
Proof.
  pose (F := lift f). pose (order := lift_order f legal).
  pose (H := right_value F order).
  assert (piece : forall t, H (t + log2 m) = H t + p).
  { apply right_translation. intros t u lt.
    destruct (dense_lifts _ _ dense _ _ lt) as [n [z [call inside]]].
    exists (log2 (orbit m n) + IZR z); split; [exact inside|].
    apply checked_lift; auto using orbit_band. }
  assert (turns : forall z t, H (t + IZR z) = H t + IZR z).
  { intro z; apply right_translation. intros t u lt.
    exists ((t+u)/2); split; [lra|apply lift_turn]. }
  assert (near : forall t, t-1 <= H t <= t+2).
  { intro t. pose proof (assigned_below_right F order t).
    pose proof (right_below F order t (t+1) ltac:(lra)).
    pose proof (lift_near f legal t). pose proof (lift_near f legal (t+1)).
    unfold H, F in *; lra. }
  pose proof (iterate_translation H _ _ piece) as multiples.
  assert (rate : p = log2 m).
  { apply (bounded_rate _ _ 3); intro n. pose proof (near 0) as at_zero.
    specialize (near (INR n*log2 m)); rewrite multiples in near; nra. }
  split; [exact rate|]. subst p.
  assert (line : forall t, H t = t + H 0).
  { apply dense_line; [apply right_order|]. intros a b lt.
    destruct (dense_lifts _ _ dense _ _ lt) as [n [z [call inside]]].
    exists (log2 (orbit m n) + IZR z); split; [exact inside|].
    destruct (orbit_time m n hm) as [w time].
    rewrite time, !turns, multiples; ring. }
  pose proof (recover_assigned F order _ line) as assigned.
  assert (zero : H 0 = 0).
  { specialize (assigned 0); unfold F in assigned.
    rewrite <- log_root, lift_mark in assigned at 1 by (unfold binade; lra).
    rewrite (at_root _ legal) in assigned; lra. }
  intros x hx; specialize (assigned (log2 x)); unfold F in assigned.
  now rewrite lift_mark, zero, Rplus_0_r in assigned by assumption.
Qed.
