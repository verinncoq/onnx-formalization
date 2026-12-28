From Stdlib Require Import Strings.String.
From Stdlib Require Import Lists.List. Import ListNotations.
From Stdlib Require Import ZArith.

From ONNXFormalization.External Require Export error_option.
From ONNXFormalization.ONNXConverter Require Export model.
From ONNXFormalization.ONNXEvaluator Require Export matrices.
From ONNXFormalization.ONNXConverter Require Export bytes_converter.

(*Convert a list of int64 dims to a pair of nat. Works only for scalars, vectors and matrices. If not a matrix, dimensions get set to zero.*)
Definition convert_dims (dims: list int64) : error_option (nat * nat) :=
  match dims with
  | [] => Success (1, 1)  (*scalar*)
  | h::[] =>              (*vector*)
    match Z_of_int64 h with
    | Zpos h' => Success (1, Pos.to_nat h')
    | _ => Error "dim cannot be zero or negative"
    end
  | h::w::[] =>           (*matrix*)
    match Z_of_int64 h, Z_of_int64 w with
    | Zpos h', Zpos w' => Success (Pos.to_nat h', Pos.to_nat w')
    | _, _ => Error "dim cannot be zero or negative"
    end
  | _ => Error "dims list cannot be longer than two when converting into a matrix"
  end.

From ONNXFormalization.ONNXConverter Require Export onnx_model_to_premodel.
Open Scope Z_scope.

(*Extracts the Attributes necessary for the gemm operation. If not found, it's replaces by a default*)
Definition get_gemm_attributes (a: list AttributeProto) : (float32 * float32 * int64 * int64) :=
  let alpha := match get_float_attribute a """alpha""" with
  | Success a => a
  | Error _ => default_one
  end in
  let beta := match get_float_attribute a """beta""" with
  | Success b => b
  | Error _ => default_one
  end in
  let transA := match get_int_attribute a """transA""" with
  | Success ta => ta
  | Error _ => default_zero
  end in
  let transB := match get_int_attribute a """transB""" with
  | Success tb => tb
  | Error _ => default_zero
  end in
  (alpha, beta, transA, transB).

From ONNXFormalization.ONNXEvaluator Require Import apply_op.

Definition matrix_of_tensor {R : validType} (t: tensor R)
  : error_option (matrix R) :=
  match t with
  | Tensor tdims tdata =>
    match convert_dims tdims with
    | Success (height, width) => Success (convert_from_row_major tdata height width)
    | Error e => Error e
    end
  end.

Definition tensor_of_matrix {R : validType} (m: matrix R) : tensor R :=
  let dims_tuple := (shape m) in
  let dim_1 := int64_of_Z (Z.of_nat (fst dims_tuple)) in
  let dim_2 := int64_of_Z (Z.of_nat (snd dims_tuple)) in
      let dims := [dim_1; dim_2] in
      let data := convert_to_row_major m in
      Tensor dims data.

Definition mgemm {R : validType} (A B C : matrix R) (alpha : R) (beta : R)
                 (transA : int64) (transB : int64) (C_dims : list nat) : error_option (matrix R) :=
  let A' := match (Z_of_int64 transA) with
            | 0%Z => A
            | _ => transpose A
            end in
  let B' := match (Z_of_int64 transB) with
            | 0%Z => B
            | _ => transpose B
            end in
  let alpha_A' := scale_matrix A' alpha in
  alpha_A'_B' <- matrix_multiplication alpha_A' B' ;;
  let shape_ab := shape alpha_A'_B' in
  C_b <- broadcast_2d (fst shape_ab) (snd shape_ab) C_dims C ;;
  let scaled_C_b := scale_matrix C_b beta in
  matrix_addition alpha_A'_B' scaled_C_b.

From mathcomp Require Import tuple.
Open Scope form_scope.

Definition gemm_3 (a: list AttributeProto) {R : validType} (ts : 3.-tuple (tensor R))
  : error_option (1.-tuple (tensor R)) :=
  let A := [tnth ts 0] in
  let B := [tnth ts 1] in
  let C := [tnth ts 2] in
  let (r1, transB) := get_gemm_attributes a in
  let (r2, transA) := r1 in
  let (alpha, beta) := r2 in
  match of_float32 alpha, of_float32 beta with
  | Some alpha', Some beta' =>
      match matrix_of_tensor A, matrix_of_tensor B, matrix_of_tensor C with
      | Success ma, Success mb, Success mc =>
          C_dims <- convert_dims (tdims C) ;;
          mat <- mgemm ma mb mc alpha' beta' transA transB [fst C_dims; snd C_dims] ;;
          Success [tuple (tensor_of_matrix mat)]
      | _, _, _ => Error "Gemm: Could not convert tensors intro matrices."
      end
  | _, _ => Error "Could not convert attributes into valid type."
  end.

Definition gemm_2 (a : list AttributeProto) {R : validType} (ts : 2.-tuple (tensor R))
  : error_option (1.-tuple (tensor R)) :=
  let A := [tnth ts 0] in
  let B := [tnth ts 1] in
  let (r1, transB) := get_gemm_attributes a in
  let (r2, transA) := r1 in
  let (alpha, beta) := r2 in
  match of_float32 alpha, of_float32 beta with
  | Some alpha', Some beta' =>
      match matrix_of_tensor A, matrix_of_tensor B with
      | Success ma, Success mb =>
            mat <- mgemm ma mb [[zero]] alpha' beta' transA transB [];;
            Success ([tuple (tensor_of_matrix mat)])
      | _, _ => Error "Gemm: Could not convert tensors intro matrices."
      end
  | _, _ => Error "Could not convert attributes into valid type."
  end.

Definition gemm (A B C : TensorProto) (attribs : list AttributeProto)
  : error_option (TensorProto) :=
  emap (@thead 0 _) (apply_op (@gemm_3 attribs) [tuple A; B; C]).

Definition gemm_two_inputs (A B : TensorProto) (attribs : list AttributeProto)
  : error_option (TensorProto) :=
  emap (@thead 0 _) (apply_op (@gemm_2 attribs) [tuple A; B]).
