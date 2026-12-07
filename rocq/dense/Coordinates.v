From Stdlib Require Import Reals Zfloor Psatz.
From Dense Require Export Game.
Local Open Scope R_scope.

Definition log2 x := ln x / ln 2.
Definition native s := exp (s * ln 2).
Definition phase t := t - IZR (Zfloor t).
Definition unit_phase s := 0 <= s < 1.
Definition irrational t :=
  forall (p : Z) (q : nat), (0 < q)%nat -> t <> IZR p / INR q.
Definition recognizes m called :=
  forall f, reading f -> pays_on f m called (first_piece f m) ->
    forall x, binade x -> f x = log2 x.

Lemma ln2_pos : 0 < ln 2.
Proof. rewrite <- ln_1. apply ln_increasing; lra. Qed.

Lemma log_root : log2 1 = 0.
Proof. unfold log2, Rdiv; rewrite ln_1; ring. Qed.
Lemma log_top : log2 2 = 1.
Proof. unfold log2; field; pose proof ln2_pos; lra. Qed.
Lemma log_strict x y : 0 < x -> x < y -> log2 x < log2 y.
Proof.
  intros pos lt; unfold log2, Rdiv. apply Rmult_lt_compat_r.
  - apply Rinv_0_lt_compat, ln2_pos.
  - now apply ln_increasing.
Qed.
Lemma native_root : native 0 = 1.
Proof. unfold native; rewrite Rmult_0_l, exp_0; reflexivity. Qed.
Lemma native_top : native 1 = 2.
Proof. unfold native; rewrite Rmult_1_l; apply exp_ln; lra. Qed.
Lemma native_strict a b : a < b -> native a < native b.
Proof. intro lt; apply exp_increasing, Rmult_lt_compat_r; auto using ln2_pos. Qed.
Lemma native_order a b : a <= b -> native a <= native b.
Proof. intros [lt| ->]; [left; now apply native_strict|lra]. Qed.
Lemma log_native s : log2 (native s) = s.
Proof. unfold log2, native; rewrite ln_exp; field; pose proof ln2_pos; lra. Qed.
Lemma native_log x : 0 < x -> native (log2 x) = x.
Proof.
  intro pos; unfold native, log2.
  replace (ln x / ln 2 * ln 2) with (ln x) by (field; pose proof ln2_pos; lra).
  now apply exp_ln.
Qed.

Lemma native_band s : unit_phase s -> binade (native s).
Proof.
  intros [lo hi]; unfold binade. rewrite <- native_root, <- native_top.
  split; auto using native_order, native_strict.
Qed.
Lemma log_band x : binade x -> unit_phase (log2 x).
Proof.
  intros [[lt| <-] hi]; unfold unit_phase.
  - pose proof (log_strict 1 x ltac:(lra) lt).
    pose proof (log_strict x 2 ltac:(lra) hi). rewrite log_root, log_top in *; lra.
  - rewrite log_root; lra.
Qed.

Lemma step_band m x : 1 < m < 2 -> binade x -> binade (step m x).
Proof.
  intros hm hx. unfold step, carry, binade in *; destruct (Rle_dec 2 (m*x));
    split; nra.
Qed.
Lemma orbit_band m n : 1 < m < 2 -> binade (orbit m n).
Proof.
  intro hm; induction n; [cbn; unfold binade; lra|now apply step_band].
Qed.
Lemma log_move m x : 1 < m < 2 -> binade x ->
  log2 (step m x) + turn (carry m x) = log2 x + log2 m.
Proof.
  intros hm hx; unfold step, carry, log2, binade in *.
  destruct (Rle_dec 2 (m*x)); cbn [turn].
  - pose proof (ln_mult (m*x/2) 2 ltac:(nra) ltac:(lra)) as split_log.
    replace (m*x/2*2) with (m*x) in split_log by field.
    rewrite ln_mult in split_log by nra.
    pose proof ln2_pos. field_simplify; [now rewrite <- split_log, Rplus_comm|lra|lra].
  - rewrite ln_mult by nra. unfold Rdiv; ring.
Qed.

Theorem log_passes m : 1 < m < 2 ->
  reading log2 /\ forall x, binade x -> pays_at log2 m (first_piece log2 m) x.
Proof.
  intro hm; split.
  - constructor; [exact log_root| |].
    + intros x hx; pose proof (log_band x hx); unfold unit_phase in *; lra.
    + intros x y hx hy [lt| ->]; [left; apply log_strict; unfold binade in *; lra|lra].
  - intros x hx; unfold pays_at, passes, first_piece. rewrite log_root.
    pose proof (log_move m x hm hx); lra.
Qed.

Lemma phase_band t : unit_phase (phase t).
Proof. unfold phase, unit_phase; pose proof (Zfloor_bound t); lra. Qed.
Lemma phase_translate t z : phase (t + IZR z) = phase t.
Proof. unfold phase; rewrite Zfloor_addz, plus_IZR; ring. Qed.
Lemma phase_unit s : unit_phase s -> phase s = s.
Proof.
  intro hs; unfold phase; rewrite (Zfloor_eq 0 s) by (unfold unit_phase in hs; lra).
  ring.
Qed.

Definition carryZ m x : Z := if carry m x then 1%Z else 0%Z.
Lemma carry_real m x : IZR (carryZ m x) = turn (carry m x).
Proof. unfold carryZ; destruct (carry m x); reflexivity. Qed.

(* The integer offset is minus the number of halvings since the root. *)
Lemma orbit_time m n : 1 < m < 2 ->
  exists z : Z, log2 (orbit m n) = INR n * log2 m + IZR z.
Proof.
  intro hm; induction n as [|n [z before]].
  - exists 0%Z; cbn; rewrite log_root; ring.
  - exists (z - carryZ m (orbit m n))%Z. cbn [orbit]. rewrite S_INR, minus_IZR, carry_real.
    pose proof (log_move m (orbit m n) hm (orbit_band m n hm)) as move_log.
    rewrite before in move_log. apply (Rplus_eq_reg_r (turn (carry m (orbit m n)))).
    rewrite move_log; ring.
Qed.

Lemma orbit_phase m n (hm : 1 < m < 2) :
  log2 (orbit m n) = phase (INR n * log2 m).
Proof.
  rewrite <- (phase_unit _ (log_band _ (orbit_band m n hm))) at 1.
  destruct (orbit_time m n hm) as [z time]; now rewrite time, phase_translate.
Qed.

Lemma dense_phases m called : dense_starts m called ->
  forall a b, 0 <= a -> a < b -> b <= 1 ->
    exists n, called n /\ a < log2 (orbit m n) < b.
Proof.
  intros dense a b ha hab hb.
  destruct (dense (native a) (native b)) as [n [call [lo hi]]].
  - rewrite <- native_root; now apply native_order.
  - now apply native_strict.
  - rewrite <- native_top; now apply native_order.
  - assert (0 < native a) by apply exp_pos.
    pose proof (log_strict _ _ H lo). pose proof (log_strict (orbit m n) _ ltac:(lra) hi).
    rewrite !log_native in *; exists n; split; auto; lra.
Qed.
