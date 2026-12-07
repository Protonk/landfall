From Stdlib Require Import Reals Psatz.
From Dense Require Import Coordinates ShortReturn Tents.
Local Open Scope R_scope.

Lemma tent_return c r theta k z w (shift : INR k * theta = w + IZR z) s :
  tent c r (s-INR k*theta) = tent c r (s-w).
Proof.
  replace (s-INR k*theta) with ((s-w) + IZR (-z)) by (rewrite opp_IZR, shift; ring).
  apply tent_turn.
Qed.

Lemma advance_outside theta k z w a b c r (shift : INR k * theta = w + IZR z)
  (band : 0 <= a /\ b <= 1)
  (support : a <= c-r /\ c+r <= b /\ a <= c+w-r /\ c+w+r <= b)
  s (hs : unit_phase s) (out : ~ (a < s < b)) :
  bent (tent c r) theta k (s+theta) - bent (tent c r) theta k s = theta.
Proof.
  rewrite bent_change, (tent_return _ _ _ _ _ _ shift).
  assert (here : tent c r (s-0) = 0) by (apply (tent_outside a b); tauto || lra).
  rewrite Rminus_0_r in here. rewrite here, (tent_outside a b c r w s) by tauto.
  unfold Rdiv; ring.
Qed.

(* First build a scale on the lifted turn. It has the right advance everywhere
   outside the given phase interval and a strictly larger advance at its centre. *)
Lemma phase_rival theta a b (irr : irrational theta) :
  0 <= a -> a < b -> b <= 1 ->
  exists g : R -> R,
    g 0 = 0 /\ (forall s t, s < t -> g s < g t) /\
    (forall s z, g (s+IZR z) = g s+IZR z) /\
    (forall s, unit_phase s -> ~ (a < s < b) -> g (s+theta)-g s = theta) /\
    (let c := (a+b)/2 in theta < g (c+theta)-g c).
Proof.
  intros lo width hi.
  destruct (short_return theta irr ((b-a)/4) ltac:(lra)) as [k [z [w [kpos [shift small]]]]].
  set (c := (a+b)/2). set (r := Rabs w/2).
  pose proof (Rle_abs w) as w_hi. pose proof (Rle_abs (-w)) as w_lo.
  rewrite Rabs_Ropp in w_lo.
  assert (radius : 0 < r < Rabs w) by (unfold r; lra).
  assert (support : a <= c-r /\ c+r <= b /\ a <= c+w-r /\ c+w+r <= b)
    by (unfold c, r; lra).
  assert (size : 0 < INR k) by (apply lt_0_INR; lia).
  pose (h := tent c r).
  assert (period : forall s z, h (s+IZR z) = h s) by apply tent_turn.
  assert (back : forall s, h (s-INR k*theta) = h (s-w)) by now apply (tent_return _ _ _ _ z).
  exists (bent h theta k); split; [apply bent_root|].
  split; [apply bent_strict; [exact size|intros; apply tent_drop; lra]|].
  split; [now apply bent_turn|]. split.
  - apply (advance_outside _ _ _ _ _ _ _ _ shift); tauto.
  - change (theta < bent h theta k (c+theta) - bent h theta k c).
    rewrite bent_change, back.
    assert (peak : h c = r).
    { unfold h, tent. rewrite phase_unit by (unfold unit_phase, c; lra).
      rewrite Rminus_diag, Rabs_R0, Rminus_0_r, Rmax_right by lra. reflexivity. }
    assert (off : h (c-w) = 0).
    { unfold h, tent. rewrite phase_unit by (unfold unit_phase, c; lra).
      replace (c-w-c) with (-w) by ring; rewrite Rabs_Ropp; apply Rmax_left; lra. }
    rewrite peak, off, Rminus_0_r. assert (0 < r/(2*INR k)) by (apply Rdiv_lt_0_compat; lra).
    lra.
Qed.

Lemma native_advance g m x (hm : 1 < m < 2) (hx : binade x)
  (period : forall s z, g (s+IZR z) = g s+IZR z) :
  g (log2 (step m x)) - g (log2 x) + turn (carry m x) =
  g (log2 x+log2 m) - g (log2 x).
Proof.
  pose proof (log_move m x hm hx) as move.
  replace (log2 x + log2 m) with (log2 (step m x) + IZR (carryZ m x))
    by (rewrite carry_real; lra).
  rewrite period, carry_real; ring.
Qed.

Definition strict_on_binade f :=
  forall x y, binade x -> binade y -> x < y -> f x < f y.

Lemma reading_from_lift g (root : g 0 = 0) (strict : forall s t, s < t -> g s < g t)
  (period : forall s z, g (s+IZR z) = g s+IZR z) :
  reading (fun x => g (log2 x)) /\ strict_on_binade (fun x => g (log2 x)).
Proof.
  assert (one : g 1 = 1).
  { pose proof (period 0 1%Z); change (g (0+1) = g 0+1) in H.
    rewrite Rplus_0_l, root in H; lra. }
  assert (inc : strict_on_binade (fun x => g (log2 x))).
  { intros x y hx hy lt; apply strict, log_strict; unfold binade in *; lra. }
  split; [|exact inc]. constructor.
  - now rewrite log_root.
  - intros x hx. pose proof (log_band x hx) as [lo hi].
    pose proof (strict _ _ hi) as upper; rewrite one in upper.
    destruct lo as [lt| <-]; [pose proof (strict _ _ lt)|]; rewrite root in *; lra.
  - intros x y hx hy [lt| ->]; [left; now apply inc|lra].
Qed.

(* Even if an endpoint is 1 or 2, both tent supports fit strictly inside the
   open gap. The witness pays at ALL outside starts, whatever the schedule. *)
Theorem gap_admits_rival m a b (hm : 1 < m < 2) (irr : irrational (log2 m)) :
  1 <= a -> a < b -> b <= 2 ->
  exists f, reading f /\ strict_on_binade f /\ first_piece f m = log2 m /\
    (forall x, binade x -> ~ (a < x < b) -> pays_at f m (log2 m) x) /\
    (exists x, binade x /\ f x <> log2 x).
Proof.
  intros lo width hi.
  assert (apos : 0 < a) by lra.
  assert (log_lo : 0 <= log2 a).
  { destruct lo as [lt| <-]; [pose proof (log_strict 1 a ltac:(lra) lt)|]; rewrite log_root in *; lra. }
  assert (log_hi : log2 b <= 1).
  { destruct hi as [lt| ->]; [pose proof (log_strict b 2 ltac:(lra) lt)|]; rewrite log_top in *; lra. }
  pose proof (log_strict a b apos width) as log_width.
  destruct (phase_rival (log2 m) (log2 a) (log2 b) irr log_lo log_width log_hi)
    as [g [root [strict [period [outside peak]]]]].
  pose (f := fun x => g (log2 x)).
  destruct (reading_from_lift g root strict period) as [legal inc].
  assert (base : binade 1) by (unfold binade; lra).
  assert (honest : forall x, binade x -> ~ (a < x < b) -> pays_at f m (log2 m) x).
  { intros x hx out; unfold pays_at, passes, f. rewrite native_advance by assumption.
    apply outside; [now apply log_band|]. intros [left right]; apply out.
    pose proof (native_strict _ _ left); pose proof (native_strict _ _ right).
    rewrite !native_log in * by (unfold binade in hx; lra); lra. }
  exists f; split; [exact legal|]. split; [exact inc|]. split.
  - apply (pays_at_root _ _ _ hm), honest; [exact base|intros [lt _]; lra].
  - split; [exact honest|].
    set (c := (log2 a + log2 b)/2) in *.
    assert (hx : binade (native c)) by (apply native_band; unfold unit_phase, c; lra).
    set (x := native c) in *. assert (cx : log2 x = c) by apply log_native.
    pose proof (step_band _ _ hm hx) as hy.
    destruct (Req_dec (f x) (log2 x)) as [same|wrong]; [|now exists x].
    exists (step m x); split; [exact hy|]. intro same_next.
    pose proof (native_advance g m x hm hx period) as adv.
    fold (f (step m x)) (f x) in adv; rewrite same_next, same, cx in adv.
    unfold f in same; rewrite cx in same. cbv zeta in peak.
    pose proof (log_move m x hm hx); rewrite cx in H; lra.
Qed.
