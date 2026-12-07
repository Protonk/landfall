From Stdlib Require Import Reals Psatz Classical_Prop Classical_Pred_Type.
From Dense Require Import Coordinates Forcing Rival.
Local Open Scope R_scope.

Theorem missed_starts_admit_rival m called a b
  (hm : 1 < m < 2) (irr : irrational (log2 m)) :
  1 <= a -> a < b -> b <= 2 -> missed m called a b ->
  exists f, reading f /\ strict_on_binade f /\ first_piece f m = log2 m /\
    pays_on f m called (first_piece f m) /\ exists x, binade x /\ f x <> log2 x.
Proof.
  intros lo width hi gap.
  destruct (gap_admits_rival m a b hm irr lo width hi)
    as [f [legal [strict [piece [outside wrong]]]]].
  exists f; split; [exact legal|]. split; [exact strict|]. split; [exact piece|].
  split; [|exact wrong]. intros n call; rewrite piece.
  apply outside; auto using orbit_band.
Qed.

(* A schedule is an arbitrary predicate. Turning a failure of its universal
   density property into an interval is a separate classical implication. *)
Lemma not_dense_has_gap m called : ~ dense_starts m called ->
  exists a b, 1 <= a /\ a < b /\ b <= 2 /\ missed m called a b.
Proof.
  unfold dense_starts; intro sparse.
  apply not_all_ex_not in sparse as [a sparse].
  apply not_all_ex_not in sparse as [b sparse].
  exists a, b.
  destruct (Rle_dec 1 a), (Rlt_dec a b), (Rle_dec b 2); try (exfalso; apply sparse; lra).
  repeat split; try assumption. intros n call inside; apply sparse.
  intros; now exists n.
Qed.

Theorem recognizes_iff_dense m called (hm : 1 < m < 2) (irr : irrational (log2 m)) :
  recognizes m called <-> dense_starts m called.
Proof.
  split.
  - intro unique; apply NNPP; intro sparse.
    destruct (not_dense_has_gap _ _ sparse) as [a [b [lo [width [hi gap]]]]].
    destruct (missed_starts_admit_rival m called a b hm irr lo width hi gap)
      as [f [legal [_ [_ [pay [x [hx wrong]]]]]]].
    exact (wrong (unique f legal pay x hx)).
  - intros dense f legal pay. exact (proj2 (dense_forces_reading _ _ _ _ hm legal dense pay)).
Qed.
