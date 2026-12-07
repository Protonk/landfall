From Stdlib Require Import List QArith Reals Qreals Psatz.
From Bookmark Require Import Receiver Rooted LogBounds Soundness.
Import ListNotations.
Local Open Scope Q_scope.

Definition ghh := [G; H; H].
Definition saved {A} (h1 h2 : A) :=
  Save h1 h2 (Window (243#256) (4#3) (3#2)) (243#256) (Cell 19 256).

Theorem worked_handoff {A} (h1 h2 : A) :
  selected h1 h2 ghh = saved h1 h2 /\ winner (saved h1 h2) = None.
Proof. vm_compute; split; reflexivity. Qed.

Theorem fourth_report {A} (h1 h2 : A) :
  let fresh := resume (saved h1 h2) H in
  fresh = Save h1 h2 (Window (2187#2048) (4#3) (1024#729)) (243#256) (Cell 38 512) /\
  fresh = public_record h1 h2 ghh [H] /\ winner fresh = Some h1.
Proof. vm_compute; repeat split. Qed.

Lemma saved_log_lower : (Q2R (19#256) <= log2 (256#243))%R.
Proof.
  apply (proj1 (power_cut_spec (256#243) 19 256 ltac:(reflexivity))). vm_compute; reflexivity.
Qed.

Theorem fourth_with_saved_log {A} (h1 h2 : A) :
  let s := saved h1 h2 in
  let fresh := hear_tag s H in
  current fresh = Window (2187#2048) (4#3) (1024#729) /\
  frozen fresh = frozen s /\ log_cell fresh = log_cell s /\
  (1-frozen s) * upper (current s) == 39#512 /\
  (1-frozen s) * upper (current fresh) == 52#729 /\
  (52#729) < left_edge (log_cell s) /\
  (Q2R (left_edge (log_cell s)) <= log2 (ratio (frozen s)))%R /\
  winner fresh = Some h1.
Proof. repeat split; first [exact saved_log_lower | vm_compute; reflexivity]. Qed.

(* A verifier can score each genuine play independently of the next tag. *)
Lemma ghh_difference n : halves n = true -> matches n ghh = true ->
  (day (arrival n) - day (arrival (after n ghh)) =
    log2 (256#243) - Q2R ((13#256) * arrival n))%R.
Proof.
  intros half tags.
  pose proof (selection_enclosure tt tt n ghh half tags) as record.
  rewrite (proj1 (worked_handoff tt tt)) in record.
  destruct record as [_ _ _ _ coord _].
  change ((243#256) * arrival n == arrival (after n ghh)) in coord.
  assert (score : day ((243#256)*arrival n) = day (arrival (after n ghh))).
  { unfold day, log2. now rewrite (Qeq_eqR _ _ coord). }
  rewrite <- score. apply (day_falling (243#256)); [reflexivity|].
  pose proof (closing_band n half); lra.
Qed.

Theorem opposite_histories {A} (h1 h2 : A) :
  compatible h1 h2 10 ghh [] (saved h1 h2) /\
  compatible h1 h2 41 ghh [] (saved h1 h2) /\
  genuine (after 10 ghh) H = true /\ genuine (after 41 ghh) G = true /\
  (day (arrival (after 10 ghh)) < day (arrival 10))%R /\
  (day (arrival 41) < day (arrival (after 41 ghh)))%R.
Proof.
  assert (same : forall n, halves n = true -> matches n ghh = true ->
    compatible h1 h2 n ghh [] (saved h1 h2)).
  { intros n half tags. repeat split; first [assumption | apply (proj1 (worked_handoff _ _))]. }
  split; [apply same; vm_compute; reflexivity|].
  split; [apply same; vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. split.
  - pose proof (ghh_difference 10 eq_refl eq_refl) as gain.
    assert (span : (13#256) * arrival 10 < 19#256) by (vm_compute; reflexivity).
    apply Qlt_Rlt in span. pose proof saved_log_lower. lra.
  - pose proof (ghh_difference 41 eq_refl eq_refl) as gain.
    assert (span : (7#93) < (13#256) * arrival 41) by (vm_compute; reflexivity).
    assert (cut : power_cut (256#243) 7 93 = false) by (vm_compute; reflexivity).
    assert (high : (log2 (256#243) < Q2R (7#93))%R).
    { apply Rnot_le_lt. intro above.
      apply (proj2 (power_cut_spec (256#243) 7 93 ltac:(reflexivity))) in above. congruence. }
    apply Qlt_Rlt in span. lra.
Qed.
