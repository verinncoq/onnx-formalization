From Stdlib Require Import Strings.String.
From Stdlib Require Import Lists.List. Import ListNotations.
From Stdlib Require Import ZArith Lia.
From Flocq Require Import Bits BinarySingleNaN.

From mathcomp Require Import tuple.

From ONNXFormalization.External Require Export error_option.
From ONNXFormalization.ONNXConverter Require Export model.
From ONNXFormalization.ONNXEvaluator Require Import apply_op.

Definition relu_valid {R : validType} (i : R) : R :=
  if is_neg i then zero else i.

Definition map_t {R T} (f : R -> T) (x : tensor R) : tensor T :=
  match x with
  | Tensor tdims tdata => Tensor tdims (map f tdata)
  end.

Open Scope form_scope.

(* The result is let-bound: [tuple e] mentions [e] twice, and extraction
   would otherwise evaluate the map twice. *)
Definition relu_op (R : validType) (xs : 1.-tuple (tensor R)) : 1.-tuple (tensor R) :=
  let y := map_t relu_valid (thead xs) in [tuple y].

Definition relu (X: TensorProto) : error_option TensorProto :=
  emap (@thead 0 _) (apply_op (fun x y => Success (relu_op x y)) [tuple X]).
