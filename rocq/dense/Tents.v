From Stdlib Require Import Reals Zfloor Psatz.
From Dense Require Import Coordinates.
Local Open Scope R_scope.

Definition tent c r t := Rmax 0 (r - Rabs (phase t-c)).
Lemma tent_turn c r t z : tent c r (t+IZR z) = tent c r t.
Proof. unfold tent; now rewrite phase_translate. Qed.

(* Only a bound on the fall is needed to keep the perturbed scale increasing. *)
Lemma tent_drop c r u v : c+r <= 1 -> u <= v ->
  tent c r u - tent c r v <= v-u.
Proof.
  intros top le. pose proof (Rmax_l 0 (r - Rabs (phase v-c))) as nonneg.
  pose proof (Rmax_r 0 (r - Rabs (phase v-c))) as above.
  assert (upper : tent c r u <= tent c r v + (v-u)).
  { unfold tent; apply Rmax_lub; [lra|].
    destruct (Z.eq_dec (Zfloor u) (Zfloor v)) as [same|different].
    - pose proof (Rabs_triang_inv (phase v-c) (phase u-c)) as triangle.
      replace (phase v-c-(phase u-c)) with (v-u) in triangle
        by (unfold phase; rewrite same; ring).
      rewrite (Rabs_right (v-u)) in triangle by lra; lra.
    - pose proof (Zfloor_le u v le) as floors.
      assert (IZR (Zfloor u + 1) <= IZR (Zfloor v)) by (apply IZR_le; lia).
      rewrite plus_IZR in H. pose proof (Zfloor_bound v).
      pose proof (Rle_abs (phase u-c)). unfold phase in *; lra. }
  lra.
Qed.

(* Both ends of the translated support lie in (a,b). If the periodic tent
   were positive, s and the point in that support would be two representatives
   in [0,1) differing by a whole turn, hence the very same point. *)
Lemma tent_outside a b c r w s :
  0 <= a -> b <= 1 -> a <= c+w-r -> c+w+r <= b ->
  unit_phase s -> ~ (a < s < b) -> tent c r (s-w) = 0.
Proof.
  intros lo hi left right hs outside. unfold tent; apply Rmax_left.
  destruct (Rlt_dec (Rabs (phase (s-w)-c)) r) as [near|far]; [|lra].
  apply Rabs_def2 in near.
  assert (interior : a < phase (s-w)+w < b) by lra.
  assert (repr : s = (phase (s-w)+w) + IZR (Zfloor (s-w))) by (unfold phase; ring).
  assert (s = phase (s-w)+w).
  { rewrite <- (phase_unit s hs), repr at 1. rewrite phase_translate.
    apply phase_unit; unfold unit_phase; lra. }
  exfalso; apply outside; lra.
Qed.

Fixpoint past (h : R -> R) theta k s : R :=
  match k with
  | O => 0
  | S j => past h theta j s + h (s-INR (S j)*theta)
  end.

(* The interior terms cancel. The error can be nonzero at both ends of a
   passing move. Only its change has to vanish. *)
Lemma past_change h theta k s :
  past h theta k (s+theta) - past h theta k s = h s - h (s-INR k*theta).
Proof.
  induction k as [|k ih].
  - cbn; replace (s-0*theta) with s by ring; ring.
  - cbn [past]. replace (s+theta-INR (S k)*theta) with (s-INR k*theta)
      by (rewrite S_INR; ring). lra.
Qed.
Lemma past_turn h theta k (period : forall s z, h (s+IZR z) = h s) :
  forall s z, past h theta k (s+IZR z) = past h theta k s.
Proof.
  induction k; intros s z; [reflexivity|]. cbn [past]; rewrite IHk.
  replace (s+IZR z-INR (S k)*theta) with ((s-INR (S k)*theta)+IZR z) by ring.
  now rewrite period.
Qed.
Lemma past_drop h theta k (drop : forall u v, u <= v -> h u-h v <= v-u) :
  forall u v, u <= v -> past h theta k u - past h theta k v <= INR k*(v-u).
Proof.
  induction k; intros u v le; [cbn; lra|].
  cbn [past]. pose proof (IHk u v le).
  pose proof (drop (u-INR (S k)*theta) (v-INR (S k)*theta) ltac:(lra)).
  replace (INR (S k)*(v-u)) with (INR k*(v-u)+(v-u)) by (rewrite S_INR; ring).
  lra.
Qed.

Definition bent h theta k s := s + (past h theta k s - past h theta k 0)/(2*INR k).
Lemma bent_root h theta k : bent h theta k 0 = 0.
Proof. unfold bent, Rdiv; ring. Qed.
Lemma bent_turn h theta k (period : forall s z, h (s+IZR z) = h s) s z :
  bent h theta k (s+IZR z) = bent h theta k s + IZR z.
Proof. unfold bent; rewrite past_turn by exact period; ring. Qed.
Lemma bent_strict h theta k (size : 0 < INR k)
  (drop : forall u v, u <= v -> h u-h v <= v-u) u v :
  u < v -> bent h theta k u < bent h theta k v.
Proof.
  intro lt; pose proof (past_drop h theta k drop u v ltac:(lra)).
  apply (Rmult_lt_reg_r (2*INR k)); [lra|]. unfold bent.
  assert (cancel : forall x y, (x+y/(2*INR k))*(2*INR k) = x*(2*INR k)+y)
    by (intros; field; lra).
  rewrite !cancel. nra.
Qed.
Lemma bent_change h theta k s :
  bent h theta k (s+theta) - bent h theta k s =
  theta + (h s - h (s-INR k*theta))/(2*INR k).
Proof.
  pose proof (past_change h theta k s) as change.
  assert (next : past h theta k (s+theta) = past h theta k s + (h s - h (s-INR k*theta)))
    by lra.
  unfold bent, Rdiv; rewrite next; ring.
Qed.
