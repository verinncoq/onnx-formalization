Set Warnings "-notation-overridden,-ambiguous-paths".
From ONNXFormalization.ONNXConverter Require Import model.

From Stdlib Require Import Rdefinitions Reals.
From mathcomp Require Import boot algebra order reals Rstruct.
From mathcomp Require Import interval_inference.
From HB Require Import structures.
From Stdlib Require Import Strings.String.
From Stdlib Require Import ZArith Lia Init.Byte Strings.Byte.
From ONNXFormalization.ProtobufDatatypes Require Export float.
From ONNXFormalization.ProtobufDatatypes Require Export int.
From ONNXFormalization.ProtobufDatatypes Require Export bytes.
From Flocq Require Import Core Bits.
(* Before [real]: both declare a preorder on tensors and the first import wins.
   [toy_monotonic] needs the one from [graph_eval]. *)
(* From ONNXFormalization.VNNLIB.ONNX Require Import graph_eval. *)
From ONNXFormalization.VNNLIB.ONNX Require Import Syntax Semantics mc_inst real.
From ONNXFormalization.ONNXEvaluator Require Import onnx_evaluator.
From ONNXFormalization.VNNLIB.ONNX Require Import inst_syntax inst_sem inst_reals.
Import Order.TTheory.
Import Order.DefaultSeqProdOrder.
Import Order.DefaultProdOrder.
Open Scope order_scope.
Import EqNotations.
Open Scope quotient_scope.
Import TensorProto.
(** Helpers **)
Lemma Hprec32 : FLX.Prec_gt_0 24. Proof. reflexivity. Qed.
Lemma Hmax32  : BinarySingleNaN.Prec_lt_emax 24 128. Proof. reflexivity. Qed.

Definition f32 (n : Z) : binary32 :=
  Binary.binary_normalize 24 128 Hprec32 Hmax32 BinarySingleNaN.mode_NE n 0 false.

Definition f32_div (a b : Z) : float32 :=
  @Binary.Bdiv 24 128 Hprec32 Hmax32 binop_nan_pl32 BinarySingleNaN.mode_NE (f32 a) (f32 b).

Notation "a / b :> 'f32'" := (f32_div a%Z b%Z)
                               (at level 40, b at next level, left associativity).

Definition getValues (x : TensorProto) : seq string :=
  match x with
  | TensorProto.constructor _ _ _ floats _ _ _ _ _ _ _ _ _ _ _ => map string_of_float32 floats
  end.

Definition emap {T T'} (f : T -> T') (x : error_option T)
  : error_option T' :=
  match x with
  | Success x => Success (f x)
  | Error x => Error x
  end.

(** Example 2 **)
Definition W1 : TensorProto := {|
                                dims := [:: int64_of_Z 2; int64_of_Z 2];
                                data_type := (Some (int32_of_Z 1));
                                segment := None;
                                float_data := [:: 21/10 :> f32; 18/10 :> f32; 1/10 :> f32; 9/10 :> f32];
                                int32_data := nil;
                                string_data := nil;
                                int64_data := nil;
                                name := (Some """W1"""%string);
                                doc_string := None;
                                raw_data := None;
                                external_data := nil;
                                data_location := None;
                                double_data := nil;
                                uint64_data := nil;
                                metadata_props := nil;
                              |}.

Definition W2 : TensorProto := {|
                                dims := [:: int64_of_Z 1; int64_of_Z 2];
                                data_type := (Some (int32_of_Z 1));
                                segment := None;
                                float_data := [:: 1/10 :> f32; 11/10 :> f32];
                                int32_data := nil;
                                string_data := nil;
                                int64_data := nil;
                                name := (Some """W2"""%string);
                                doc_string := None;
                                raw_data := None;
                                external_data := nil;
                                data_location := None;
                                double_data := nil;
                                uint64_data := nil;
                                metadata_props := nil;
                              |}.

(** Example 3 **)
Definition x : TensorProto := {|
  dims := [:: int64_of_Z 1; int64_of_Z 2];
                               data_type := (Some (int32_of_Z 1));
                               segment := None;
                               float_data := [:: f32 1; f32 (-1)];
                               int32_data := nil;
                               string_data := nil;
                               int64_data := nil;
                               name := (Some """x"""%string);
                               doc_string := None;
                               raw_data := None;
                               external_data := nil;
                               data_location := None;
                               double_data := nil;
                               uint64_data := nil;
                               metadata_props := nil;
                             |}.

(** x : float[1,2] --Gemm(W1, transB=1)--> z --Relu--> v --Gemm(W2, transB=1)--> y : float[1,1] *)
Definition toy_dnn_graph : GraphProto := (
  let dim d := {|
      Dimension_TensorShapeProto.Dimension_TensorShapeProto_value_Dimension_TensorShapeProto :=
        Some (value_Dimension_TensorShapeProto.dim_value (int64_of_Z d));
      Dimension_TensorShapeProto.denotation := None;
    |} in
  let float_tensor ds := {|
      Tensor_TypeProto.elem_type := Some (int32_of_Z 1);
      Tensor_TypeProto.shape := Some {| TensorShapeProto.dim := [seq dim d | d <- ds] |};
    |} in
  let vinfo nm ds := {|
      ValueInfoProto.name := Some nm;
      ValueInfoProto.type := Some {|
          TypeProto.TypeProto_value_TypeProto :=
            Some (value_TypeProto.tensor_type (float_tensor ds));
          TypeProto.denotation := None;
        |};
      ValueInfoProto.doc_string := None;
      ValueInfoProto.metadata_props := nil;
    |} in
  let transB1 := {|
      AttributeProto.name := Some """transB""";
      AttributeProto.ref_attr_name := None;
      AttributeProto.doc_string := None;
      AttributeProto.type := Some INT_AttributeProto;
      AttributeProto.f := None;
      AttributeProto.i := Some (int64_of_Z 1);
      AttributeProto.s := None;
      AttributeProto.t := None;
      AttributeProto.sparse_tensor := None;
      AttributeProto.tp := None;
      AttributeProto.floats := nil;
      AttributeProto.ints := nil;
      AttributeProto.strings := nil;
      AttributeProto.tensors := nil;
      AttributeProto.sparse_tensors := nil;
      AttributeProto.type_protos := nil;
    |} in
  let op ty attrs ins out := {|
      NodeProto.input := ins;
      NodeProto.output := [:: out];
      NodeProto.name := None;
      NodeProto.op_type := Some ty;
      NodeProto.domain := None;
      NodeProto.overload := None;
      NodeProto.attribute := attrs;
      NodeProto.doc_string := None;
      NodeProto.metadata_props := nil;
      NodeProto.device_configurations := nil;
    |} in
  let gemm := op """Gemm""" [:: transB1] in
  let relu := op """Relu""" nil in
  {|
    GraphProto.node := [::
      gemm [:: """x"""; """W1"""] """z""";
      relu [:: """z"""]           """v""";
      gemm [:: """v"""; """W2"""] """y"""
    ];
    GraphProto.name := None;
    GraphProto.initializer := [:: W1; W2];
    GraphProto.sparse_initializer := nil;
    GraphProto.doc_string := None;
    GraphProto.input := [:: vinfo """x""" [:: 1; 2]%Z];
    GraphProto.output := [:: vinfo """y""" [:: 1; 1]%Z];
    GraphProto.value_info := [:: vinfo """z""" [:: 1; 2]%Z; vinfo """v""" [:: 1; 2]%Z];
    GraphProto.quantization_annotation := nil;
    GraphProto.metadata_props := nil;
  |})%string.

Definition toy_dnn : ModelProto := {|
  ModelProto.ir_version := None;
  ModelProto.opset_import := [:: {|
      OperatorSetIdProto.domain := None;
      OperatorSetIdProto.version := Some (int64_of_Z 23);
    |}];
  ModelProto.producer_name := None;
  ModelProto.producer_version := None;
  ModelProto.domain := None;
  ModelProto.model_version := None;
  ModelProto.doc_string := None;
  ModelProto.graph := Some toy_dnn_graph;
  ModelProto.metadata_props := nil;
  ModelProto.training_info := nil;
  ModelProto.functions := nil;
  ModelProto.configuration := nil;
|}.

(** NOTE: This is slow due to printing and doesnt show nice values for floats **)
(** Uncomment this to see the full output **)
(* Compute (onnx_evaluator toy_dnn [:: x]). *)

Compute emap (map getValues) (onnx_evaluator toy_dnn [:: x]).

(** Empty Model example **)

(** NOTE: We leave the opset in to show the graph missing error **)
Definition empty_model : ModelProto :=
  {|
    ModelProto.ir_version := None;
    ModelProto.opset_import :=
      [:: {|
           OperatorSetIdProto.domain := None;
           OperatorSetIdProto.version := Some (int64_of_Z 23);
         |}];
    ModelProto.producer_name := None;
    ModelProto.producer_version := None;
    ModelProto.domain := None;
    ModelProto.model_version := None;
    ModelProto.doc_string := None;
    ModelProto.graph := None;
    ModelProto.metadata_props := nil;
    ModelProto.training_info := nil;
    ModelProto.functions := nil;
    ModelProto.configuration := nil;
  |}.

(* Type checks *)
Definition test := onnx_evaluator empty_model nil.

Compute test.
(* = Error "ONNX Evaluator: Model must define a graph" *)
(*      : error_option (seq model.TensorProto) *)
