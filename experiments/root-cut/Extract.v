From Stdlib Require Import Extraction ExtrOcamlBasic ExtrOcamlNatInt.
From RootCut Require Import Circuit StageCheck.
Extraction Language OCaml.
Set Extraction Output Directory ".".
Extraction "root_net.ml" checker_encoder after_edge output_gate root_stage next_flags
  eval word_value before_input stage_input rising_edge clock_event read_saved early_edge full_edge.
