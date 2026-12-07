From Stdlib Require Import List Bool QArith Reals Qreals RMicromega Psatz.
From Bookmark Require Import Receiver Rooted LogBounds.
Local Open Scope Q_scope.

Definition selected {A} (h1 h2 : A) prefix :=
  select (fold_left listen prefix (join h1)) h2.
Definition public_record {A} (h1 h2 : A) prefix later :=
  fold_left resume later (selected h1 h2 prefix).

Definition compatible {A} (h1 h2 : A) n prefix later s :=
  halves n = true /\ matches n prefix = true /\ matches (after n prefix) later = true /\
  public_record h1 h2 prefix later = s.

Lemma ratio_band b x y : 1 <= x < 3#2 -> 1 <= y < 3#2 ->
  0 < b -> b * x == y -> 1 <= ratio b < 2.
Proof.
  intros xb yb pos coord. unfold ratio.
  destruct (Qcompare_spec b 1) as [unit|small|large].
  - split; lra.
  - split.
    + apply Qle_shift_inv_l; lra.
    + apply Qlt_shift_inv_r; [exact pos|].
      assert (0 < b * (2-x)) by (apply Qmult_lt_0_compat; lra). nra.
  - assert (0 <= b * (x-1)) by (apply Qmult_le_0_compat; lra). split; nra.
Qed.

Record represents {A} (h1 h2 : A) x y n (s : @handoff A) : Prop := {
  names_first : first s = h1;
  names_second : second s = h2;
  current_tracks : tracks x n (current s);
  frozen_positive : 0 < frozen s;
  locates_second : frozen s * x == y;
  bounds_log : encloses (ratio (frozen s)) (log_cell s)
}.

Lemma keeps_opening {A} ts (w : @watching A) :
  opening (fold_left listen ts w) = opening w.
Proof.
  revert w; induction ts as [|t ts IH]; intro w; [reflexivity|].
  cbn [fold_left]. now rewrite IH.
Qed.

Lemma selection_enclosure {A} (h1 h2 : A) n ts :
  halves n = true -> matches n ts = true ->
  represents h1 h2 (arrival n) (arrival (after n ts)) (after n ts)
    (selected h1 h2 ts).
Proof.
  intros half tags.
  pose proof (opening_enclosure _ _ _ _ (join_tracks h1 n half) tags) as track.
  destruct track as [pos [coord bounds]].
  constructor; cbn [selected select first second current frozen log_cell].
  - apply keeps_opening.
  - reflexivity.
  - now repeat split.
  - exact pos.
  - exact coord.
  - apply grid_enclosure, (ratio_band _ (arrival n) (arrival (after n ts))).
    + now apply closing_band.
    + apply closing_band. now apply last_halves.
    + exact pos.
    + exact coord.
Qed.

Lemma resume_enclosure {A} (h1 h2 : A) x y n s t :
  represents h1 h2 x y n s -> genuine n t = true ->
  represents h1 h2 x y (next n t) (resume s t).
Proof.
  intros [first_ok second_ok track pos coord bounds] tag.
  constructor; cbn [resume refine hear_tag first second current frozen log_cell]; try assumption.
  - now apply narrow_tracks.
  - apply bisect_encloses; [|exact bounds].
    unfold ratio. destruct (Qcompare_spec (frozen s) 1); try assumption.
    now apply Qinv_lt_0_compat.
Qed.

Lemma extend_enclosure {A} (h1 h2 : A) x y n s ts :
  represents h1 h2 x y n s -> matches n ts = true ->
  represents h1 h2 x y (after n ts) (fold_left resume ts s).
Proof.
  revert n s. induction ts as [|t ts IH]; intros n s valid tags; [exact valid|].
  apply andb_true_iff in tags as [tag rest].
  apply IH; [now apply resume_enclosure|exact rest].
Qed.

(* The two lists describe the cut at selection and the reports heard by
   successors, including an empty tail. Both enclosures follow from the play. *)
Theorem record_enclosure {A} (h1 h2 : A) n prefix later :
  halves n = true -> matches n prefix = true -> matches (after n prefix) later = true ->
  represents h1 h2 (arrival n) (arrival (after n prefix)) (after (after n prefix) later)
    (public_record h1 h2 prefix later).
Proof.
  intros half tags. apply extend_enclosure. now apply selection_enclosure.
Qed.

Lemma compare_spans_sound {A} (larger smaller h : A) scale w c x lambda :
  0 < scale -> lower w <= x < upper w ->
  (Q2R (left_edge c) <= lambda < Q2R (right_edge c))%R ->
  compare_spans larger smaller scale w c = Some h ->
  (h = larger /\ (Q2R (scale*x) < lambda)%R) \/
  (h = smaller /\ (lambda < Q2R (scale*x))%R).
Proof.
  intros pos [lo hi] [low high]. unfold compare_spans.
  destruct (Qle_bool (scale * upper w) (left_edge c)) eqn:below.
  - intro E; injection E as <-. left; split; [reflexivity|].
    apply Qle_bool_iff in below. eapply Rlt_le_trans; [|exact low].
    apply Qlt_Rlt. pose proof (Qmult_lt_compat_r _ _ _ pos hi). lra.
  - destruct (Qle_bool (right_edge c) (scale * lower w)) eqn:above; [|discriminate].
    intro E; injection E as <-. right; split; [reflexivity|].
    apply Qle_bool_iff in above. eapply Rlt_le_trans; [exact high|].
    apply Qle_Rle. pose proof (Qmult_le_compat_r _ _ _ lo (Qlt_le_weak _ _ pos)). lra.
Qed.

Lemma day_rising b x : 0 < b -> 0 < x ->
  (day (b*x) - day x = log2 b - Q2R ((b-1)*x))%R.
Proof.
  intros bp xp. unfold day, log2.
  rewrite !Q2R_mult, Q2R_minus, Q2R_1, ln_mult by now apply positive_real.
  unfold Rdiv; ring.
Qed.

Lemma day_falling b x : 0 < b -> 0 < x ->
  (day x - day (b*x) = log2 (/b) - Q2R ((1-b)*x))%R.
Proof.
  intros bp xp. unfold day, log2.
  rewrite !Q2R_mult, Q2R_minus, Q2R_1, Q2R_inv by lra.
  rewrite ln_Rinv, ln_mult by now apply positive_real.
  unfold Rdiv; ring.
Qed.

Lemma represented_winner {A} (h1 h2 h : A) x y n s :
  represents h1 h2 x y n s -> 0 < x -> winner s = Some h ->
  (h = h1 /\ (day y < day x)%R) \/ (h = h2 /\ (day x < day y)%R).
Proof.
  intros [first_ok second_ok [_ [_ range]] pos coord bounds] xpos.
  assert (score : day (frozen s * x) = day y).
  { unfold day, log2. now rewrite (Qeq_eqR _ _ coord). }
  unfold encloses, ratio in bounds. unfold winner.
  destruct (Qcompare_spec (frozen s) 1) as [unit|small|large]; [discriminate| |].
  - intro out. pose proof (day_falling _ _ pos xpos) as diff.
    destruct (compare_spans_sound _ _ _ (1-frozen s) _ _ _ _ ltac:(lra) range bounds out)
      as [[name gap]|[name gap]]; [left|right]; split; first [congruence|lra].
  - intro out. pose proof (day_rising _ _ pos xpos) as diff.
    destruct (compare_spans_sound _ _ _ (frozen s-1) _ _ _ _ ltac:(lra) range bounds out)
      as [[name gap]|[name gap]]; [right|left]; split; first [congruence|lra].
Qed.

Theorem verdict_sound {A} (h1 h2 h : A) s n prefix later :
  compatible h1 h2 n prefix later s -> winner s = Some h ->
  (h = h1 /\ (day (arrival (after n prefix)) < day (arrival n))%R) \/
  (h = h2 /\ (day (arrival n) < day (arrival (after n prefix)))%R).
Proof.
  intros [half [tags [suffix <-]]]. eapply represented_winner.
  - now apply record_enclosure.
  - pose proof (closing_band n half); lra.
Qed.

Corollary named_order {A} (h1 h2 : A) s n prefix later :
  h1 <> h2 -> compatible h1 h2 n prefix later s ->
  (winner s = Some h1 -> (day (arrival (after n prefix)) < day (arrival n))%R) /\
  (winner s = Some h2 -> (day (arrival n) < day (arrival (after n prefix)))%R).
Proof.
  intros distinct play. split; intro result.
  - destruct (verdict_sound _ _ _ _ _ _ _ play result) as [[_ order]|[alias _]]; congruence.
  - destruct (verdict_sound _ _ _ _ _ _ _ play result) as [[alias _]|[_ order]]; congruence.
Qed.
