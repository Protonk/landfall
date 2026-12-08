From Stdlib Require Import List PeanoNat.
From Continuation Require Import HeadAction GapQueries CompleteRecord.
Import ListNotations.

Example lookup_at_three :
  let value h := scaled h Stop in
  let parity h := [Nat.odd (length h)] in
  let read := lookup Nat.eq_dec value parity 2 in
  (read (4, [true]) AppendTwo 2, read (4, [false]) AppendTwo 2) = (false, true).
Proof. reflexivity. Qed.

Example cost_at_three b :
  (exists (message : list nat -> list bool) (read : nat -> list bool -> continuation -> nat -> bool),
    forall h, legal 3 h -> length (message h) = b /\
      forall e j, fits 3 j -> read (scaled h Stop) (message h) e j = answer h e j) <-> 1 <= b.
Proof. exact (stopped_cost 2 b). Qed.
