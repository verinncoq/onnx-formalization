(** * Pointwise morphisms between evaluator operators and their semantics

To show that an evaluator operator [g] agrees with a semantic operator [f'],
it is enough to show, for every output:
- the evaluator output is well sized,
- its dims are the dims of the semantic output, and
- the two agree at every in-bounds index ([fget]).

[op_morph] packages this for operators that may fail; [pointwise_interp] is
the single-tensor core.  Entries are read with [fget], and the [fget_*]
lemmas rewrite the entries of an output to entries of the inputs.
[relu_op_morph] at the end is a worked example. *)

Set Warnings "-notation-overridden,-ambiguous-paths".
From ONNXFormalization.ONNXConverter Require Import model.

From mathcomp Require Import boot algebra order reals Rstruct.
From mathcomp Require Import interval_inference.
From HB Require Import structures.
From Stdlib Require Import Strings.String.
From Stdlib Require Import ZArith Lia Init.Byte Strings.Byte.
From ONNXFormalization.ProtobufDatatypes Require Export float.
From ONNXFormalization.ProtobufDatatypes Require Export int.
From ONNXFormalization.ProtobufDatatypes Require Export bytes.
From Flocq Require Import Bits.
From ONNXFormalization.VNNLIB.ONNX Require Import Syntax Semantics mc_inst qTensor real.
From ONNXFormalization.VNNLIB.ONNX Require Import inst_syntax inst_sem well_formed_model.
From ONNXFormalization.ONNXEvaluator Require Import onnx_evaluator op_relu apply_op.
From ONNXFormalization.VNNLIB.ONNX Require Import equivalence.
Import Order.TTheory.
Import Order.DefaultSeqProdOrder.
Import Order.DefaultProdOrder.
Open Scope order_scope.
Import EqNotations.
Open Scope quotient_scope.
Local Open Scope nat_scope.

(** ** Canonical form of an evaluator tensor *)

Definition of_tensor {R} (t : tensor R) : ft R :=
  FT (map int64_to_dim (tdims t)) (tdata t).

Lemma of_sizedE {R} (t : sized_t R) : of_sized t = of_tensor (val t).
Proof. by []. Qed.

Lemma of_tensor_wf {R} (t : tensor R) : well_sized t -> ft_wf (of_tensor t).
Proof.
case/andP => pos /eqP sz.
by rw /ft_wf /of_tensor /= all_map big_map sz dims_prodE eqxx andbT.
Qed.

Lemma of_tensor_map {R S} (g : R -> S) (t : tensor R) :
  of_tensor (map_t g t) = ft_map g (of_tensor t).
Proof. by case: t. Qed.

Lemma tdims_map_t {R S} (g : R -> S) (t : tensor R) : tdims (map_t g t) = tdims t.
Proof. by case: t. Qed.

(** ** Reading entries *)

Lemma flat_index_lt ds idx : in_bounds ds idx -> flat_index ds idx < \prod_(d <- ds) d.
Proof.
elim: ds idx => [|d ds IH] [|i idx] //=; first by rw big_nil.
rw /in_bounds /= eqSS => /andP [sz /andP [lt_i bnd]]; rw big_cons.
have lt_f : flat_index ds idx < \prod_(d <- ds) d by apply: IH; rw /in_bounds sz.
apply: (@leq_trans (i * \prod_(d <- ds) d + \prod_(d <- ds) d)); first by rw ltn_add2l.
by rw -mulSnr leq_mul2r lt_i orbT.
Qed.

(** The entries of an elementwise map are the images of the entries. *)
Lemma fget_map {R S} (g : R -> S) (x0 : R) (y0 : S) (t : ft R) idx :
  ft_wf t -> in_bounds (fdims t) idx -> fget y0 (ft_map g t) idx = g (fget x0 t idx).
Proof.
case/andP => _ /eqP sz bnd; rw /fget /= (nth_map x0) // sz.
exact: flat_index_lt.
Qed.

(** The entries of an input are the same on both sides. *)
Lemma fget_interp {R} (x0 : R) (t : sized_t R) idx :
  fget x0 (of_T (interp t)) idx = fget x0 (of_tensor (val t)) idx.
Proof. by rw interp_equiv. Qed.

(** ** Pointwise equality gives a morphism *)

Lemma pointwise_interp {R} (x0 : R) (t : sized_t R) (A : T R) :
  map int64_to_dim (tdims (val t)) = T_dims A ->
  (forall idx, in_bounds (T_dims A) idx ->
     fget x0 (of_tensor (val t)) idx = fget x0 (of_T A) idx) ->
  interp t = A.
Proof.
move=> dE pE; apply: of_T_inj; rw interp_equiv.
apply: (ft_ext x0 _ _ (of_tensor_wf _ (valP t)) (of_T_ft_wf A) dE).
by move=> idx; rw /= dE; exact: pE.
Qed.

(** An evaluator operator [g] that succeeds with outputs [ts] agrees with a
    semantic operator [f'] when every output is well sized and agrees with
    [f'] in dims and at every in-bounds index. *)
Lemma op_morph {k m} {R : validOpType} (x0 : R)
  (g : k.-tuple (tensor R) -> error_option (m.-tuple (tensor R)))
  (f' : k.-tuple (T R) -> m.-tuple (T R))
  (xs : k.-tuple (sized_t R)) (ts : m.-tuple (tensor R)) :
  g (map_tuple val xs) = Success ts ->
  (forall i, well_sized (tnth ts i)) ->
  (forall i, map int64_to_dim (tdims (tnth ts i)) = T_dims (tnth (f' (interp_t xs)) i)) ->
  (forall i idx, in_bounds (T_dims (tnth (f' (interp_t xs)) i)) idx ->
     fget x0 (of_tensor (tnth ts i)) idx = fget x0 (of_T (tnth (f' (interp_t xs)) i)) idx) ->
  exists ys : m.-tuple (sized_t R),
    g (map_tuple val xs) = Success (map_tuple val ys) /\ interp_t ys = f' (interp_t xs).
Proof.
move=> gE ws dE pE; exists [tuple Sized R (tnth ts i) (ws i) | i < m]; split.
  by rw gE; congr Success; apply: eq_from_tnth => i; rw tnth_map tnth_mktuple.
apply: eq_from_tnth => i; rw /interp_t tnth_map tnth_mktuple.
exact: (pointwise_interp x0 (Sized R (tnth ts i) (ws i)) _ (dE i) (pE i)).
Qed.

(** ** Example: Relu *)

Lemma T_dims_T_map {R S} (g : R -> S) (A : T R) : T_dims (T_map g A) = T_dims A.
Proof. by []. Qed.

Lemma relu_op_morph {R : validOpType} (xs : 1.-tuple (sized_t R)) :
  exists ys : 1.-tuple (sized_t R),
    Success (relu_op R (map_tuple val xs)) = Success (map_tuple val ys) /\
    interp_t ys = wrapped_interp_relu (interp_t xs).
Proof.
have -> : xs = [tuple thead xs] by apply: eq_from_tnth => i; rw (ord1 i).
set x := thead xs.
apply: (op_morph zero (fun ts => Success (relu_op R ts)) wrapped_interp_relu _ _ erefl) => i.
all: rw (ord1 i) /relu_op /wrapped_interp_relu /interp_t /thead !tnth_map !tnth0.
- exact: (well_sized_map _ _ (valP x)).
- by rw tdims_map_t interp_reluE T_dims_T_map T_dims_interp.
move=> idx; rw interp_reluE of_T_map interp_equiv of_tensor_map T_dims_T_map T_dims_interp => bnd.
by rw !(fget_map _ zero) //; exact: (of_tensor_wf _ (valP x)).
Qed.
