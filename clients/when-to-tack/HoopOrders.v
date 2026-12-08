From Stdlib Require Import List PeanoNat ZArith Bool.
From Client Require Import RepairOrders.
Import ListNotations.

(* Canonical, unlabelled output: inspect every notch in the fixed frame. *)
Definition turn (n k : nat) (x : list nat) :=
  let moved := map (fun j => (j + k) mod n) x in
  filter (fun j => existsb (Nat.eqb j) moved) (seq 0 n).

Definition registrations n x y :=
  filter (fun k => if list_eq_dec Nat.eq_dec (turn n k x) (turn n 0 y)
                   then true else false) (seq 0 n).

Definition sightings n x (visible : list nat) :=
  filter (fun k => forallb (fun j => existsb (Nat.eqb j) (turn n k x)) visible) (seq 0 n).

Definition seven := [0;1;3].
Definition later := [1;2;4].

Example opening_registration :
  registrations 7 seven later = [1] /\ registrations 7 seven [2;4] = [].
Proof. split; reflexivity. Qed.

Example any_visible_pair :
  forallb (fun k =>
    let y := turn 7 k seven in
    forallb (fun a => forallb (fun b => Nat.eqb a b ||
      (if list_eq_dec Nat.eq_dec (sightings 7 seven [a;b]) [k] then true else false)) y) y)
    (seq 0 7) = true.
Proof. reflexivity. Qed.

Example one_visible :
  forallb (fun a => Nat.eqb (length (sightings 7 seven [a])) 3) (seq 0 7) = true.
Proof. reflexivity. Qed.

Definition evenLights := [0;2;4;6].
Definition oddLights := [1;3;5;7].

Example symmetric_registration : registrations 8 evenLights oddLights = [1;3;5;7].
Proof. reflexivity. Qed.

(* The dealer promises one clockwise step (true) or one counterclockwise step. *)
Definition step (clockwise : bool) := if clockwise then 1 else 7.
Definition view clockwise := turn 8 (step clockwise) evenLights.
Definition restores clockwise a := turn 8 a (view clockwise) = evenLights.
Definition undoes clockwise a := a = (8 - step clockwise) mod 8.

Theorem symmetric_orders :
  (exists write, WorksAt view oddLights (fun a => a < 8) restores write) /\
  ~ (exists write, WorksAt view oddLights (fun a => a < 8) undoes write).
Proof.
  split.
  - apply (proj2 (common_repair_iff _ _ _ _)). exists 1. split; [repeat constructor|].
    intros h same. unfold restores. rewrite same. reflexivity.
  - intro writer. apply (proj1 (common_repair_iff _ _ _ _)) in writer.
    destruct writer as [a [_ works]].
    assert (cw : a = 7) by exact (works true eq_refl).
    assert (ccw : a = 1) by exact (works false eq_refl). congruence.
Qed.

Definition wave (y : list nat) : Z :=
  fold_right Z.add 0%Z (map (fun j => if Nat.even j then 1%Z else (-1)%Z) y).

Definition haar (y : list nat) : Z :=
  fold_right Z.add 0%Z (map (fun j => if j <? 4 then 0%Z else
    if j <? 6 then 1%Z else (-1)%Z) y).

Definition readings k := let y := turn 8 k [0;2;4] in (wave y, haar y).
Definition tack (stripPair : Z * Z) :=
  let '(w,h) := stripPair in (Z.eqb w (-3) && Z.eqb h 1)%bool.
Definition cue k := tack (readings k).
Definition hole k := (6 + k) mod 8.

Example eight_readings : map readings (seq 0 8) =
  [(3,1);(-3,1);(3,0);(-3,0);(3,0);(-3,0);(3,-1);(-3,-1)]%Z.
Proof. reflexivity. Qed.

Example tack_exact :
  forallb (fun k => Bool.eqb (cue k) (Nat.eqb (hole k) 7)) (seq 0 8) = true.
Proof. reflexivity. Qed.

Example first_call : find (fun look => cue (snd look))
  (combine (seq 1 6) [0;7;3;5;1;1]) = Some (5,1).
Proof. reflexivity. Qed.

Example fourth_light :
  forallb (fun k => Z.eqb (haar (turn 8 k evenLights)) 0) (seq 0 8) = true.
Proof. reflexivity. Qed.

Example removed_reference : registrations 7 seven later = [1] /\
  registrations 7 [2;3;5] later = [6] /\ registrations 7 later later = [0].
Proof. repeat split. Qed.
