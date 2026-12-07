From Stdlib Require Import List Bool Arith PeanoNat Lia.
From Continuation Require Import HeadAction GapQueries.
Import ListNotations.

(* The public sum selects the protocol. Only Alice's first function sees h. *)
Record protocol := Protocol {
  send : list nat -> list bool;
  read : list bool -> continuation -> nat -> bool
}.
Definition adequate s b p := forall h, legal s h ->
  length (send p h) = b /\
  forall e j, fits s j -> read p (send p h) e j = answer h e j.

Lemma recover_head n h : legal (S n) h -> digits (cuts h) = h.
Proof. intros [valid size]. apply digits_cuts; [exact valid|intro E; subst; discriminate]. Qed.

Theorem head_separator n h g : legal (S n) h -> legal (S n) g -> h <> g ->
  let q := distinguish (cuts h) (cuts g) in
  fits (S n) (index q) /\ answer h (selector q) (index q) <> answer g (selector q) (index q).
Proof.
  intros Hh Hg diff. pose proof (cuts_length n h Hh) as lh.
  pose proof (cuts_length n g Hg) as lg.
  assert (masks : cuts h <> cuts g).
  { intro eq. apply diff. rewrite <- (recover_head n h Hh), <- (recover_head n g Hg), eq.
    reflexivity. }
  destruct (distinguish_correct (cuts h) (cuts g) ltac:(lia) masks) as [_ [legal_query separates]].
  now rewrite lh in legal_query; rewrite (recover_head n h Hh), (recover_head n g Hg) in separates.
Qed.

Theorem same_answers n h g : legal (S n) h -> legal (S n) g ->
  ((forall e j, fits (S n) j -> answer h e j = answer g e j) <-> h = g).
Proof.
  intros Hh Hg. split; [intro agree|now intros ->].
  destruct (list_eq_dec Nat.eq_dec h g) as [eq|diff]; [exact eq|].
  destruct (head_separator _ _ _ Hh Hg diff) as [fits_query apart].
  exfalso. apply apart. now apply agree.
Qed.

Theorem record_injective n b p : adequate (S n) b p ->
  forall h g, legal (S n) h -> legal (S n) g -> send p h = send p g -> h = g.
Proof.
  intros correct h g Hh Hg merged. apply (proj1 (same_answers n h g Hh Hg)).
  intros e j query. rewrite <- (proj2 (correct h Hh) e j query),
    <- (proj2 (correct g Hg) e j query). now rewrite merged.
Qed.

Fixpoint words n : list (list bool) :=
  match n with
  | 0 => [[]]
  | S k => let tail := words k in map (cons false) tail ++ map (cons true) tail
  end.

Lemma word_length n w : In w (words n) <-> length w = n.
Proof.
  revert w. induction n as [|n IH]; intro w.
  - destruct w; cbn; intuition discriminate.
  - cbn [words]. rewrite in_app_iff, !in_map_iff. split.
    + intros [[v [<- member]]|[v [<- member]]]; cbn; f_equal; now apply IH.
    + destruct w as [|b tail]; [discriminate|]. intro len.
      assert (member : In tail (words n)) by (apply IH; cbn in len; lia).
      destruct b; [right|left]; now exists tail.
Qed.

Lemma words_count n : length (words n) = 2^n.
Proof. induction n; [reflexivity|]. cbn [words]. rewrite length_app, !length_map, IHn. cbn; lia. Qed.

Lemma words_unique n : NoDup (words n).
Proof.
  induction n as [|n IH]; cbn [words].
  - repeat constructor; intuition.
  - apply NoDup_app.
    + apply NoDup_map_NoDup_ForallPairs; [intros x y _ _ E; congruence|exact IH].
    + apply NoDup_map_NoDup_ForallPairs; [intros x y _ _ E; congruence|exact IH].
    + intros w [u [Eu _]]%in_map_iff [v [Ev _]]%in_map_iff. congruence.
Qed.

Theorem handoff_lower n b p : adequate (S n) b p -> n <= b.
Proof.
  intro correct. set (code := fun xs => send p (digits xs)).
  assert (valid : forall xs, In xs (words n) -> legal (S n) (digits xs)).
  { intros xs member. apply word_length in member. rewrite <- member. apply digits_legal. }
  assert (unique : NoDup (map code (words n))).
  { apply NoDup_map_NoDup_ForallPairs; [|apply words_unique].
    intros x y hx hy same.
    pose proof (record_injective n b p correct _ _ (valid _ hx) (valid _ hy) same) as eq.
    rewrite <- (cuts_digits x), <- (cuts_digits y), eq. reflexivity. }
  assert (contained : incl (map code (words n)) (words b)).
  { intros msg [xs [<- member]]%in_map_iff. apply word_length. exact (proj1 (correct _ (valid _ member))). }
  pose proof (NoDup_incl_length unique contained) as count.
  rewrite length_map, !words_count in count.
  destruct (le_dec n b); [assumption|].
  assert (2^b < 2^n) by (apply Nat.pow_lt_mono_r; lia). lia.
Qed.

(* The first n slots are the mask. Any excess fixed slots are zero padding. *)
Definition keep_mask n b := Protocol
  (fun h => cuts h ++ repeat false (b-n))
  (fun msg => answer (digits (firstn n msg))).

Theorem handoff_upper n b : n <= b -> adequate (S n) b (keep_mask n b).
Proof.
  intros enough h legal_h. pose proof (cuts_length n h legal_h) as len.
  split; cbn [keep_mask send read].
  - rewrite length_app, repeat_length, len. lia.
  - intros e j query. rewrite firstn_app, firstn_all2 by lia.
    rewrite len, Nat.sub_diag. cbn [firstn]. now rewrite app_nil_r, (recover_head n h legal_h).
Qed.

Theorem exact_cost s b : 1 <= s ->
  ((exists p, adequate s b p) <-> s-1 <= b).
Proof.
  destruct s as [|n]; [lia|]. intros _. replace (S n - 1) with n by lia.
  split; [intros [p correct]; exact (handoff_lower n b p correct)|].
  intro enough. exists (keep_mask n b). now apply handoff_upper.
Qed.

Example sum_one : send (keep_mask 0 0) [1] = [] /\ adequate 1 0 (keep_mask 0 0).
Proof. split; [reflexivity|apply handoff_upper; lia]. Qed.
