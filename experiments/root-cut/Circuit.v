From Stdlib Require Import List Bool Arith PeanoNat Lia.
From RootCut Require Import Root.
Import ListNotations.

(* Count distinct reachable NOT/AND/OR/XOR nodes. Constants and fanout are
   wires. Word lists run from least to most significant bit. *)
Inductive wire :=
| Pin (i : nat) | Const (b : bool) | Inv (x : wire)
| And (x y : wire) | Or (x y : wire) | Xor (x y : wire).
Fixpoint eval (input : nat -> bool) w :=
  match w with
  | Pin i => input i | Const b => b | Inv x => negb (eval input x)
  | And x y => eval input x && eval input y
  | Or x y => eval input x || eval input y
  | Xor x y => xorb (eval input x) (eval input y)
  end.

(* Fold constant pins before counting or running the graph. *)
Definition inv x := match x with Const b => Const (negb b) | _ => Inv x end.
Definition both x y := match x,y with
  | Const false,_ | _,Const false => Const false
  | Const true,y => y | x,Const true => x | _,_ => And x y end.
Definition either x y := match x,y with
  | Const true,_ | _,Const true => Const true
  | Const false,y => y | x,Const false => x | _,_ => Or x y end.
Definition parity x y := match x,y with
  | Const false,y => y | x,Const false => x
  | Const true,y => inv y | x,Const true => inv x | _,_ => Xor x y end.
Definition mux s yes no := either (both s yes) (both (inv s) no).
Definition pins start width := map Pin (seq start width).

(* Ripple difference and final borrow. All callers supply equal word widths. *)
Fixpoint subtract (xs ys : list wire) (borrow : wire) : list wire * wire :=
  match xs,ys with
  | x::xt,y::yt =>
    let p := parity x y in
    let next := either (both (inv x) y) (both (inv p) borrow) in
    let '(rest,last) := subtract xt yt next in (parity p borrow :: rest,last)
  | _,_ => ([],borrow)
  end.

(* The more significant unequal pair overrides the lower decision. *)
Fixpoint compare_pins (xs ys : list wire) (gt eq : wire) : wire * wire :=
  match xs,ys with
  | x::xt,y::yt =>
    let same := inv (parity x y) in
    compare_pins xt yt (either (both x (inv y)) (both same gt)) (both same eq)
  | _,_ => (gt,eq)
  end.
Definition compare_words xs ys := compare_pins xs ys (Const false) (Const true).

Record before_edge := Before { residual : list wire; accept : wire; greater : wire; equal : wire }.
Definition checker_encoder :=
  let a := pins 0 4 in let lo := Pin 4 in let hi := Pin 5 in
  let square := [lo; Const false; both hi (inv lo); both hi lo] in
  let '(rem,borrow) := subtract a square (Const false) in
  let too_large := fst (compare_words rem [Const false;lo;hi;Const false]) in
  let '(gt,eq) := compare_words (firstn 3 rem) [lo;hi;Const false] in
  Before rem (both (inv borrow) (inv too_large)) gt eq.

Definition output_gate gt eq high low := either gt (both eq (either high low)).
(* Latch outputs gt,eq are pins 0,1. Only pins 2,3 carry the new digit. *)
Definition after_edge := output_gate (Pin 0) (Pin 1) (Pin 3) (Pin 2).
Definition before_input A q i := if i <? 4 then Nat.testbit A i else Nat.testbit q (i-4).
Definition after_input gt eq (d : digit) i :=
  nth i [gt; eq; snd d; fst d] false.
Fixpoint unsigned (bs : list bool) :=
  match bs with [] => 0 | b::rest => bit b + 2*unsigned rest end.
Definition word_value input ws := unsigned (map (eval input) ws).

Definition accept_test A q := (q*q <=? A) && (A <? (q+1)*(q+1)).
Lemma accept_test_spec A q : accept_test A q = true <-> accepted A q.
Proof. unfold accept_test, accepted; now rewrite andb_true_iff, Nat.leb_le, Nat.ltb_lt. Qed.

Definition inspect A q :=
  let input := before_input A q in let g := checker_encoder in
  Bool.eqb (eval input (accept g)) (accept_test A q) &&
  (negb (accept_test A q) ||
    ((word_value input (residual g) =? A-q*q) &&
      Bool.eqb (eval input (greater g)) (q <? A-q*q) &&
      Bool.eqb (eval input (equal g)) (A-q*q =? q))).

Lemma every_below n p : forallb p (seq 0 n) = true -> forall i, i<n -> p i = true.
Proof. rewrite forallb_forall; intros all i lt; apply all, in_seq; lia. Qed.
Lemma inspected A q : A<16 -> q<4 -> inspect A q = true.
Proof.
  intros ha hq. apply (every_below 4 (inspect A)); [|exact hq].
  apply (every_below 16 (fun a => forallb (inspect a) (seq 0 4))); [reflexivity|exact ha].
Qed.

Theorem checker_exact A q : A<16 -> q<4 ->
  (eval (before_input A q) (accept checker_encoder) = true <-> accepted A q).
Proof.
  intros ha hq; pose proof (inspected _ _ ha hq) as check.
  apply andb_true_iff in check as [same _]. rewrite Bool.eqb_true_iff in same.
  rewrite same; apply accept_test_spec.
Qed.
Theorem encoder_wires A q : A<16 -> q<4 -> accepted A q ->
  let input := before_input A q in let g := checker_encoder in
  word_value input (residual g) = A-q*q /\
  (eval input (greater g), eval input (equal g)) = flags q (A-q*q).
Proof.
  intros ha hq ok; pose proof (inspected _ _ ha hq) as check.
  unfold inspect in check. apply accept_test_spec in ok; rewrite ok in check.
  apply andb_true_iff in check as [_ rest]. cbn [negb orb] in rest.
  rewrite !andb_true_iff, !Bool.eqb_true_iff, Nat.eqb_eq in rest.
  unfold flags; cbv zeta. destruct rest as [[rem gt] eq]; now rewrite gt, eq.
Qed.
Theorem receiver_gates gt eq d :
  eval (after_input gt eq d) after_edge = receive (gt,eq) d.
Proof. reflexivity. Qed.
(* A rising edge samples two public q wires, accept, and the two extra flags.
   Between edges the old input bus may take any value. *)
Record saved := Save { saved_q : nat; saved_accept : bool; saved_gt : bool; saved_eq : bool }.
Definition rising_edge A q :=
  let g := checker_encoder in let inpin := before_input A q in
  Save q (eval inpin (accept g)) (eval inpin (greater g)) (eval inpin (equal g)).
Definition clock_event (rise : bool) old A q := if rise then rising_edge A q else old.
Definition read_saved s d := eval (after_input (saved_gt s) (saved_eq s) d) after_edge.
Theorem between_edges old A q d : read_saved (clock_event false old A q) d = read_saved old d.
Proof. reflexivity. Qed.

Theorem registered_gate_bit A q d (ha : A<16) (hq : q<4) (ok : accepted A q) :
  read_saved (rising_edge A q) d = next_bit A d.
Proof.
  unfold read_saved, rising_edge; cbn [saved_gt saved_eq].
  rewrite receiver_gates, (proj2 (encoder_wires A q ha hq ok)).
  apply accepted_remainders in ok as [r [bound ->]].
  replace (q*q+r-q*q) with r by lia. now apply one_digit.
Qed.

(* Timing control. Connect the digit to the same output gates on the input
   side of the register, then sample just their one-bit result. *)
Definition early_graph := output_gate (greater checker_encoder) (equal checker_encoder) (Pin 7) (Pin 6).
Definition early_edge A q (d : digit) :=
  eval (fun i => if i <? 6 then before_input A q i else if i =? 6 then snd d else fst d) early_graph.
Theorem same_pin A q d : A<16 -> q<4 ->
  early_edge A q d = read_saved (rising_edge A q) d.
Proof.
  intros ha hq. apply Bool.eqb_true_iff.
  set (p := fun a root digit => Bool.eqb (early_edge a root digit) (read_saved (rising_edge a root) digit)).
  change (p A q d = true).
  assert (all : forallb (fun a => forallb (fun root => forallb (p a root)
    [(false,false);(false,true);(true,false);(true,true)]) (seq 0 4)) (seq 0 16) = true)
    by (vm_compute; reflexivity).
  apply every_below with (i:=A) in all; [|exact ha].
  apply every_below with (i:=q) in all; [|exact hq]. rewrite forallb_forall in all.
  apply all. destruct d as [[] []]; cbn; auto.
Qed.

(* Alternate bank for resumption. Public q selects a fixed number of low wires. *)
Definition remainder_wires q := firstn (Nat.log2_up (2*q+1)) (residual checker_encoder).
Record full_saved := Full { full_q : nat; full_accept : bool; full_r : nat }.
Definition full_edge A q :=
  let input := before_input A q in
  Full q (eval input (accept checker_encoder)) (word_value input (remainder_wires q)).
Theorem full_edge_exact A q : A<16 -> q<4 -> accepted A q ->
  length (remainder_wires q) = Nat.log2_up (2*q+1) /\ full_r (full_edge A q) = A-q*q.
Proof.
  intros ha hq ok. split.
  - destruct q as [|[|[|[|q]]]]; reflexivity || lia.
  - set (test := fun a root => negb (accept_test a root) ||
                  (full_r (full_edge a root) =? a-root*root)).
    assert (all : forallb (fun a => forallb (test a) (seq 0 4)) (seq 0 16) = true)
      by (vm_compute; reflexivity).
    apply every_below with (i:=A) in all; [|exact ha].
    apply every_below with (i:=q) in all; [|exact hq].
    unfold test in all; apply accept_test_spec in ok; rewrite ok in all.
    now apply Nat.eqb_eq.
Qed.

(* One restoring stage, reused at successive widths. Inputs are q[w], r[w+1],
   low, high. The shifted remainder and zero-extended trial have w+3 bits. *)
Record stage := Stage { emitted : wire; next_q : list wire; next_r : list wire }.
Definition root_stage width :=
  let q := pins 0 width in let r := pins width (width+1) in
  let low := Pin (2*width+1) in let high := Pin (2*width+2) in
  let shifted := low::high::r in
  let trial_word := [Const true; Const false] ++ q ++ [Const false] in
  let '(diff,borrow) := subtract shifted trial_word (Const false) in
  let b := inv borrow in
  Stage b (b::q) (firstn (width+2) (map (fun xy => mux b (fst xy) (snd xy)) (combine diff shifted))).

(* A full-remainder stage can drive a fresh receiver at its output edge. *)
Definition next_flags g := compare_words (next_r g) (next_q g ++ [Const false]).
