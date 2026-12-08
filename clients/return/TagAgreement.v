From Stdlib Require Import Reals.
From Bookmark Require Import Receiver Rooted LogBounds Soundness.

(* A definite handle fixes one strict comparison throughout the set of
   rooted openings compatible with the received word. *)
Theorem word_forces_order {A} (h1 h2 h : A) s n prefix later :
  h1 <> h2 -> compatible h1 h2 n prefix later s -> winner s = Some h ->
  (h = h1 /\ forall m, compatible h1 h2 m prefix later s ->
      (day (arrival (after m prefix)) < day (arrival m))%R) \/
  (h = h2 /\ forall m, compatible h1 h2 m prefix later s ->
      (day (arrival m) < day (arrival (after m prefix)))%R).
Proof.
  intros distinct play out.
  destruct (verdict_sound _ _ _ _ _ _ _ play out) as [[-> _]|[-> _]].
  - left. split; [reflexivity|]. intros m other.
    exact (proj1 (named_order _ _ _ _ _ _ distinct other) out).
  - right. split; [reflexivity|]. intros m other.
    exact (proj2 (named_order _ _ _ _ _ _ distinct other) out).
Qed.
