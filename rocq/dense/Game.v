From Stdlib Require Import Reals Lra.
Local Open Scope R_scope.

(* Dido retains one piece. The call supplies only the two issued marks and
   the bit from this move. Exact equality is a permission of the game. *)
Definition turn (halved : bool) : R := if halved then 1 else 0.
Definition passes (piece departure arrival : R) (halved : bool) : Prop :=
  arrival - departure + turn halved = piece.
Definition first_piece (f : R -> R) m := f m - f 1.

Definition binade x := 1 <= x < 2.
Record reading (f : R -> R) : Prop := {
  at_root : f 1 = 0;
  in_range : forall x, binade x -> 0 <= f x <= 1;
  in_order : forall x y, binade x -> binade y -> x <= y -> f x <= f y
}.

(* The verifier identifies which public marks and bit came from each call. *)
Definition carry m x := if Rle_dec 2 (m*x) then true else false.
Definition step m x := if carry m x then m*x/2 else m*x.
Fixpoint orbit m (n : nat) : R :=
  match n with O => 1 | S i => step m (orbit m i) end.

Definition pays_at f m piece x :=
  passes piece (f x) (f (step m x)) (carry m x).
Lemma pays_at_root f m piece : 1 < m < 2 ->
  (pays_at f m piece 1 <-> first_piece f m = piece).
Proof.
  intro hm; unfold pays_at, passes, first_piece, step, carry. rewrite Rmult_1_r.
  destruct (Rle_dec 2 m); [lra|]. cbn [turn]; lra.
Qed.
Definition pays_on f m (called : nat -> Prop) piece :=
  forall n, called n -> pays_at f m piece (orbit m n).
Definition dense_starts m (called : nat -> Prop) :=
  forall a b, 1 <= a -> a < b -> b <= 2 ->
    exists n, called n /\ a < orbit m n < b.
Definition missed m (called : nat -> Prop) a b :=
  forall n, called n -> ~ (a < orbit m n < b).
