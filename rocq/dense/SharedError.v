From Stdlib Require Import Reals Psatz.
From Dense Require Import Coordinates Tents Rival.
Local Open Scope R_scope.

(* On the 3/2 walk the first possible departure with a nonzero error is
   tick 2. Give its two endpoints the very same excess. *)
Local Definition theta := log2 (3/2).
Local Definition h := tent theta (1/32).
Definition two_tent_reading x := bent h theta 2 (log2 x).

Local Lemma location : 4/7 < theta < 3/5.
Proof.
  pose proof (ln_increasing (2^4) ((3/2)^7) ltac:(simpl; lra) ltac:(simpl; lra)) as lo.
  pose proof (ln_increasing ((3/2)^5) (2^3) ltac:(simpl; lra) ltac:(simpl; lra)) as hi.
  rewrite !ln_pow in lo, hi by lra. cbn [INR] in lo, hi.
  assert (scale : theta * ln 2 = ln (3/2)) by (unfold theta, log2; field; pose proof ln2_pos; lra).
  split; apply (Rmult_lt_reg_r (ln 2)); try apply ln2_pos; rewrite scale; lra.
Qed.

Lemma example_pays_outside x : binade x -> ~ (1/2 < log2 x < 7/8) ->
  pays_at two_tent_reading (3/2) (log2 (3/2)) x.
Proof.
  intros hx out. unfold pays_at, passes, two_tent_reading.
  rewrite (native_advance (bent h theta 2) (3/2) x ltac:(lra) hx
    (bent_turn h theta 2 (tent_turn _ _))).
  pose proof location.
  apply (advance_outside theta 2 1 (2*theta-1) (1/2) (7/8)).
  - cbn; ring.
  - lra.
  - lra.
  - now apply log_band.
  - exact out.
Qed.

Example shared_endpoint_error :
  let m := 3/2 in let f := two_tent_reading in
  reading f /\ strict_on_binade f /\ first_piece f m = log2 m /\
  (orbit m 2, orbit m 3) = (9/8, 27/16) /\
  log2 (orbit m 2) < 1/2 /\ pays_at f m (first_piece f m) (orbit m 2) /\
  f (orbit m 2) - log2 (orbit m 2) = 1/128 /\
  f (orbit m 3) - log2 (orbit m 3) = 1/128.
Proof.
  cbv zeta. pose proof location as loc. assert (hm : 1 < 3/2 < 2) by lra.
  assert (period : forall s z, h (s+IZR z) = h s) by apply tent_turn.
  destruct (reading_from_lift _ (bent_root h theta 2)
    (bent_strict h theta 2 ltac:(cbn; lra) (fun u v => tent_drop theta (1/32) u v ltac:(lra)))
    (bent_turn _ _ _ period)) as [legal inc].
  split; [exact legal|]. split; [exact inc|].
  assert (piece : first_piece two_tent_reading (3/2) = theta).
  { apply (pays_at_root _ _ _ hm), example_pays_outside; [unfold binade; lra|rewrite log_root; lra]. }
  split; [exact piece|]. split.
  { cbn [orbit]; unfold step, carry. repeat destruct Rle_dec; try lra; f_equal; lra. }
  assert (start : log2 (orbit (3/2) 2) = 2*theta-1).
  { rewrite orbit_phase by exact hm. change (phase (2*theta) = 2*theta-1).
    replace (2*theta) with ((2*theta-1)+IZR 1) at 1 by ring.
    rewrite phase_translate; apply phase_unit; unfold unit_phase; lra. }
  split; [lra|]. rewrite piece.
  assert (pay : pays_at two_tent_reading (3/2) theta (orbit (3/2) 2))
    by (apply example_pays_outside; [now apply orbit_band|lra]).
  split; [exact pay|].
  assert (off : forall t, unit_phase t -> ~ (theta-1/32 < t < theta+1/32) -> h t = 0).
  { intros t ht out. pose proof (tent_outside (theta-1/32) (theta+1/32) theta (1/32)
      0 t ltac:(lra) ltac:(lra) ltac:(lra) ltac:(lra) ht out) as zero.
    now rewrite Rminus_0_r in zero. }
  assert (peak : h theta = 1/32).
  { unfold h, tent. rewrite phase_unit by (unfold unit_phase; lra).
    rewrite Rminus_diag, Rabs_R0, Rminus_0_r, Rmax_right by lra. reflexivity. }
  assert (sum : forall t, past h theta 2 t = h (t-theta) + h (t-2*theta)).
  { intro t; cbn [past INR]. replace (1+1) with 2 by ring.
    now rewrite Rmult_1_l, Rplus_0_l. }
  assert (initial : past h theta 2 0 = 0).
  { rewrite sum. replace (0-theta) with ((1-theta)+IZR (-1)) by ring.
    replace (0-2*theta) with ((2-2*theta)+IZR (-2)) by ring.
    rewrite !period, !off by (unfold unit_phase; lra); ring. }
  assert (later : past h theta 2 (2*theta) = 1/32).
  { rewrite sum. replace (2*theta-theta) with theta by ring.
    rewrite Rminus_diag, peak, off by (unfold unit_phase; lra); ring. }
  assert (excess : two_tent_reading (orbit (3/2) 2) - log2 (orbit (3/2) 2) = 1/128).
  { unfold two_tent_reading; rewrite start. unfold bent.
    replace (2*theta-1) with (2*theta+IZR (-1)) by ring.
    rewrite past_turn by exact period. rewrite later, initial; cbn [INR]; lra. }
  split; [exact excess|].
  pose proof (log_move _ _ hm (orbit_band _ 2 hm)).
  change (log2 (orbit (3/2) 3) + turn (carry (3/2) (orbit (3/2) 2)) =
          log2 (orbit (3/2) 2) + theta) in H.
  unfold pays_at, passes in pay; change (step (3/2) (orbit (3/2) 2)) with (orbit (3/2) 3) in pay.
  lra.
Qed.
