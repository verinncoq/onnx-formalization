From Stdlib Require Import Extraction.
From Stdlib Require Import extraction.ExtrOcamlBasic extraction.ExtrOcamlString extraction.ExtrOcamlNatInt.
From ONNXFormalization.VNNLIB.Parser Require Import Run.

(* dune runs extraction inside its build directory, which is where the file must go. *)
Set Warnings "-extraction-default-directory".
Extraction "rocq_vnnlib_parser.ml" Run.parse_query.
