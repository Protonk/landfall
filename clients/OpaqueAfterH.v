From Stdlib Require Import QArith.
From Bookmark Require Import Receiver.
Local Open Scope Q_scope.

Theorem later_h {A} (opening closing : A) :
  let s := select (listen (join opening) H) closing in
  let fresh := resume s H in
  first fresh = opening /\ second fresh = closing /\
  current fresh = Window (81#64) 1 (32#27) /\
  frozen fresh = 9#8 /\ log_cell fresh = Cell 87 512 /\
  winner fresh = Some closing.
Proof. vm_compute. repeat split. Qed.
