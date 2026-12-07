From Stdlib Require Import QArith Qminmax.

Local Open Scope Q_scope.
Set Implicit Arguments.

Inductive report := G | H.

Definition factor t : Q := match t with G => 3#4 | H => 9#8 end.

Record window := Window { live : Q; lower : Q; upper : Q }.
Definition start := Window 1 1 (3#2).

(* Every intersection constrains the same unknown opening. *)
Definition narrow w t :=
  let a := Qred (live w * factor t) in
  Window a (Qmax (lower w) (/a)) (Qmin (upper w) (Qred ((3#2) / a))).

(* A cell is [k/d, (k+1)/d). Each split doubles the positive denominator. *)
Record cell := Cell { slot : Z; denominator : positive }.
Definition left_edge c := slot c # denominator c.
Definition right_edge c := (slot c + 1)%Z # denominator c.

Definition power_cut r p d := Qle_bool (2 ^ p) (r ^ Zpos d).

Definition bisect r c :=
  let k := (2 * slot c)%Z in
  let d := xO (denominator c) in
  let mid := (k + 1)%Z in
  Cell (if power_cut r mid d then mid else k) d.

Fixpoint grid r (bits : nat) :=
  match bits with
  | O => Cell 0 1
  | S n => bisect r (grid r n)
  end.

Definition ratio b := match b ?= 1 with Lt => /b | _ => b end.

Section Handles.
  Context {name : Type}.

  Record watching := Watch { opening : name; observed : window }.
  Definition join h := Watch h start.
  Definition listen w t := Watch (opening w) (narrow (observed w) t).

  Record handoff := Save {
    first : name; second : name;
    current : window; frozen : Q; log_cell : cell
  }.

  Definition select w h :=
    let b := live (observed w) in
    Save (opening w) h (observed w) b (grid (ratio b) 8).

  Definition hear_tag s t :=
    Save (first s) (second s) (narrow (current s) t) (frozen s) (log_cell s).

  Definition refine s :=
    Save (first s) (second s) (current s) (frozen s)
      (bisect (ratio (frozen s)) (log_cell s)).

  Definition resume s t := refine (hear_tag s t).

  Definition compare_spans (larger smaller : name) scale w c :=
    if Qle_bool (scale * upper w) (left_edge c) then Some larger
    else if Qle_bool (right_edge c) (scale * lower w) then Some smaller
    else None.

  Definition winner s :=
    let b := frozen s in
    match b ?= 1 with
    | Lt => compare_spans (first s) (second s) (1-b) (current s) (log_cell s)
    | Gt => compare_spans (second s) (first s) (b-1) (current s) (log_cell s)
    | Eq => None
    end.
End Handles.
