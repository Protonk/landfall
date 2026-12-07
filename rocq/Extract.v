From Stdlib Require Import Extraction ExtrOcamlBasic ExtrOcamlNativeString DecimalString ZArith.
From Bookmark Require Import Receiver.

(* Decimal I/O for the driver's text record, outside the receiver. *)
Definition decimal z := NilZero.string_of_int (Z.to_int z).
Definition read_decimal s := option_map Z.of_int (NilZero.int_of_string s).

Extraction Language OCaml.
Set Extraction Output Directory ".".
Extraction "receiver.ml" join listen select hear_tag resume winner
  left_edge right_edge Qreduction.Qred decimal read_decimal.
