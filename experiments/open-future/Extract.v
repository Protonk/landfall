From Stdlib Require Import Extraction ExtrOcamlBasic ExtrOcamlNatInt ExtrOcamlNativeString
  DecimalString ZArith QArith.
From Continuation Require Import HeadAction.
From OpenFuture Require Import Controls Interference Knowledge Return.

Definition decimal_z z := NilZero.string_of_int (Z.to_int z).
Extraction Language OCaml.
Set Extraction Output Directory ".".
Extraction "model.ml"
  stopped rising continue_value direct_value worked_bit promised_heads bookmark_public bookmark_examples
  preps routes commands procedures prepare deliver switch mark amplitude mass probability
  execute actual reference simulate coin_law sample reported_mass reported_law
  issue candidates certify possible_report successor record observed signals forecast decimal_z.
