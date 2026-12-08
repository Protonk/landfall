From Stdlib Require Import List Arith.PeanoNat QArith Qround.
From Bookmark Require Import Rooted.
Import ListNotations.
Local Open Scope nat_scope.

Definition slips : list nat := [16; 18; 20; 22; 24; 27; 30].
Definition key (k : nat) : Q := (inject_Z (Z.of_nat k) / 16)%Q.
Definition store (y : Q) : nat := Z.to_nat (Qfloor (16 * y)%Q).
Definition rounded (k : nat) : nat := store (Rooted.move (key k)).

Definition below (row : list nat) (x : Q) : nat :=
  length (filter (fun k => negb (Qle_bool x (key k))) row).
Definition reading (row : list nat) (x : Q) : Q :=
  (inject_Z (Z.of_nat (below row x)) / inject_Z (Z.of_nat (length row)))%Q.

(* The reader counts wraps and indexes the sorted row. The verifier can
   also apply the public exact move and round its landing down. *)
Definition from_row (row : list nat) (k : nat) : option nat :=
  let wraps := length (filter (Nat.leb 22) row) in
  nth_error row (Nat.modulo (below row (key k) + wraps) (length row)).

Example seven_successors :
  map (from_row slips) slips =
    map (fun k => Some (rounded k)) slips.
Proof. vm_compute. reflexivity. Qed.

Example missing_eighteen :
  from_row (remove Nat.eq_dec 18 slips) 16 = Some 27 /\
  from_row slips 16 = Some 24.
Proof. vm_compute. auto. Qed.

Example two_readings_at_five_fourths :
  (reading (seq 16 16) (5#4) == 1#4)%Q /\
  (reading slips (5#4) == 2#7)%Q.
Proof. vm_compute. auto. Qed.

Definition payment (x y : Q) : Q :=
  (reading slips y - reading slips x + (if Rooted.carry x then 1 else 0))%Q.

(* The tick locates the comparison for the verifier. Both payments use the
   same departure, wrap and seven slips, with a different landing. *)
Example fourth_payments :
  let x := Rooted.position 3 in
  let y := Rooted.move x in
  Nat.iter 3 rounded 16 = 27 /\ (x == 27#16)%Q /\ Rooted.carry x = true /\
  (y == 81#64)%Q /\ store y = 20 /\
  (payment x (key (store y)) == 4#7)%Q /\ (payment x y == 5#7)%Q.
Proof. vm_compute. repeat split. Qed.

Example wrap_cut :
  map (Nat.leb 22) slips = map (fun k => Rooted.carry (key k)) slips.
Proof. vm_compute. reflexivity. Qed.
