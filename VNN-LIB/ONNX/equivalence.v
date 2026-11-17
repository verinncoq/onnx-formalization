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
From ONNXFormalization.VNNLIB.ONNX Require Import Syntax Semantics mc_inst real.
From ONNXFormalization.VNNLIB.ONNX Require Import inst_syntax inst_sem.
From ONNXFormalization.ONNXEvaluator Require Import onnx_evaluator op_comp op_add op_matmul op_neg valid_types.
Import Order.TTheory.
Import Order.DefaultSeqProdOrder.
Import Order.DefaultProdOrder.
Open Scope order_scope.
Import EqNotations.
Open Scope quotient_scope.

Axiom test : forall {R}, TensorProto -> T R.

Definition tmap {T U} (f : T -> U) {k} (xs : k.-tuple T) : k.-tuple U := map f xs.

Definition relu_morfh {aT vT rT : Type} (r : aT -> aT) (rF : rT -> rT) (vF : vT -> vT) : Prop := forall x, (x) = f (rF x).

Definition f_morph {R : validType} {k} (f : k.+1.-tuple TensorProto -> error_option TensorProto)
                   (f' : k.+1.-tuple (T R) -> T R)
  : {morph test : x / f x >-> f' x}.

Definition sized_sem {R : validOpType} (x : sized_tensor) : T R.
Admitted.

Lemma f_morph {R : validOpType} (f : sized_tensor -> sized_tensor)
  (f' : T R -> T R)
  : {morph sized_sem : x / f x >-> f' x}.
Admitted.

Lemma dispatch_canon dt (R : validType) :
  dispatch dt = Success R ->
  forall dims (xs : list R),
    mc_inst.canon_tensor (to_tensor dims xs) == to_tensor dims xs.
Proof.
rewrite /dispatch; case: (option_map _ dt) => [[|p|p]|] //.
do 8?[case: p => [p|p|] //]; by case=> <-.
Qed.

Lemma relu_success (t : TensorProto) : tensorProtoSized t -> isSuccess (relu_suggested t).
Proof.
rw /relu_suggested.
rw /apply_op theadE.
case/tensorProtoSizedP => dims dtype seg float32 int32 bytes int64 name doc raw_data ext loc double uint64 meta -> /= datatype sized sizes.
rw Z.eqb_refl /= /ebind.
rw /dispatch /= (DataType_float datatype) theadE /typed_field /=.
have := dims_prod_pos sized.
rewrite -sizes.
by case: float32 sizes.
rw Z.eqb_refl /= /ebind.
rw /dispatch /= (DataType_int32 datatype) theadE /typed_field /=.
have := dims_prod_pos sized.
rewrite -sizes.
by case: int32 sizes.
rw Z.eqb_refl /= /ebind.
rw /dispatch /= (DataType_int64 datatype) theadE /typed_field /=.
have := dims_prod_pos sized.
rewrite -sizes.
by case: int64 sizes.
Qed.

Lemma relu_sized
     : forall t t' : TensorProto,
       tensorProtoSized t -> relu_suggested t = Success t' -> tensorProtoSized t'.
Admitted.

Lemma relu_canon {t out : TensorProto} :
  canon_tensor t == t -> relu_suggested t = Success out -> canon_tensor out == out.
Proof.
move=> _; rewrite /relu_suggested.
rewrite /apply_op /= Bool.andb_true_r.
case: (~~ same_dtype (dtype_of t) (dtype_of (thead [tuple t]))) => //=.
rw theadE.
rw /ebind.
case E: (dispatch (dtype_of t)) => [T|//].
case: (typed_field t) => //= data.
rw /ebind /dispatch.
move/dispatch_canon: E => /(_ (dims_of t) [seq relu_valid i | i <- data]).
move=> + [<-].
by rw !listmap_map.
Qed.

Definition relu' (t : sized_tensor) : sized_tensor :=
  match t with
  | exist t' Ht' =>
      match relu_suggested t' as r return relu_suggested t' = r -> sized_tensor with
      | Success out => fun E =>
                        exist _ (@QTensor out (relu_canon (valP t') E)) (relu_sized _ _ Ht' E)
      | Error e => fun E =>
                     False_rect _ (notF (ecast r (isSuccess r) E (relu_success _ Ht')))
      end erefl
  end.

Lemma relu_morph {R : validOpType}
  : {morph sized_sem : x / relu' x >-> @interp_relu R x}.
Proof.
apply: f_morph.
Qed.

Definition sized_gemm_two (x y : sized_tensor) (attribs : seq AttributeProto)
  : sized_tensor.
Admitted.

Lemma gemm_morph {T : Elem} (attribs : seq AttributeProto)
  : {morph sized_sem : x y / sized_gemm_two x y attribs >-> interp_gemm T x y None attribs _ _}.

Definition ZEqP : Equality.axiom Z.eqb.
Proof.
move=> x y.
apply: (iffP idP) => [|-> //]; last by rw Z.eqb_refl.
by rw -Z.eqb_eq => ->.
Qed.

HB.instance Definition _ := hasDecEq.Build Z ZEqP.

Lemma relu_canon {t out : TensorProto} :
  canon_tensor t == t -> relu_suggested t = Success out -> canon_tensor out == out.
Proof.
move=> _; rewrite /relu_suggested.
rewrite /apply_op /= Bool.andb_true_r.
case: (~~ same_dtype (dtype_of t) (dtype_of (thead [tuple t]))) => //=.
rw theadE.
rw /ebind.
case E: (dispatch (dtype_of t)) => [T|//].
case: (typed_field t) => //= data.
rw /valid_types.ebind /valid_types.dispatch.
move/dispatch_canon: E => /(_ (dims_of t) [seq relu_valid i | i <- data]).
move=> + [<-].
by rw !listmap_map.
Qed.

Lemma relu_suggested_sized t t' : tensorProtoSized t -> relu_suggested t = Success t' -> tensorProtoSized t'.
Proof.
move=> /tensorProtoSizedP [] dims dt x3 fd i32 x6 i64 x8 x9 x10 x11 x12 x13 x14 x15 Ht dt_is sized size_eq;
rw /relu_suggested /apply_op theadE /= Bool.andb_true_r;
case: (same_dtype (dtype_of t) (dtype_of t)) => //=.
rw /ebind.

move: Ht.
move=> St; case/tensorProtoSizedP: (St) => dims dt x3 fd i32 x6 i64 x8 x9 x10 x11 x12 x13 x14 x15 -> D P S;
rewrite /op_relu.relu; cbv beta iota;
first [rewrite (DataType_float D) | rewrite (DataType_int32 D) | rewrite (DataType_int64 D)]; cbv iota.
- by (have := dims_prod_pos P; rewrite -S;
      case: fd S => [|f fd] S; first by []; move=> _; cbv iota; case=> <-;
      rewrite /tensorProtoSized; cbv beta iota;
      have -> : DataType_TensorProto_of_int32 (int32_of_Z 1) = Some FLOAT_TensorProto by [];
      rewrite P andTb; cbv iota; by rewrite -S /= size_map).
- by (have := dims_prod_pos P; rewrite -S;
      case: i32 S => [|f i32] S; first by []; move=> _; cbv iota; case=> <-;
      rewrite /tensorProtoSized; cbv beta iota;
      have -> : DataType_TensorProto_of_int32 (int32_of_Z 6) = Some INT32_TensorProto by [];
      rewrite P andTb; cbv iota; by rewrite -S /= size_map).
- by (have := dims_prod_pos P; rewrite -S;
      case: i64 S => [|f i64] S; first by []; move=> _; cbv iota; case=> <-;
      rewrite /tensorProtoSized; cbv beta iota;
      have -> : DataType_TensorProto_of_int32 (int32_of_Z 7) = Some INT64_TensorProto by [];
      rewrite P andTb; cbv iota; by rewrite -S /= size_map).
Qed.

(* (** [op_relu.relu] on the underlying TensorProto.  The [Error] branch is never *)
(*     taken on a sized tensor (see [relu_success]). *) *)
(* Definition relu_proto (t : TensorProto) : TensorProto := *)
(*   if op_relu.relu t is Success t' then t' else t. *)

(* Lemma relu_proto_sized (t : TensorProto) : *)
(*   tensorProtoSized t -> tensorProtoSized (relu_proto t). *)
(* Proof. *)
(* move=> St; rewrite /relu_proto. *)
(* by case E: (op_relu.relu t) => [t'|e] //; exact: relu_sized St E. *)
(* Qed. *)

(* Definition relu_tp (x : sized_tensor) : sized_tensor := *)
(*   exist _ (@QTensor _ (relu_proto_canon _ (valP (val x)))) (relu_proto_sized _ (valP x)). *)

(* (** On the underlying TensorProto, [relu_tp] is exactly [op_relu.relu]. *) *)
(* Lemma relu_tpE (x : sized_tensor) : op_relu.relu (val (val x)) = Success (val (val (relu_tp x))). *)
(* Proof. *)
(* rewrite /= /relu_proto; have := relu_success _ (valP x). *)
(* by case: (op_relu.relu _). *)
(* Qed. *)

(* (** A sized tensor read as a mathcomp tensor, with the element type and the *)
(*     shape it carries. *) *)

Lemma relu'E (x : sized_tensor) :
  op_relu.relu (val (val x)) = Success (val (val (relu' x))).
Proof.
case: x => t' Ht'; rewrite /relu' /=.
move: (erefl (op_relu.relu t')).
case: {2 4}(op_relu.relu t') => [out|e] E //=.
by have H := relu_success _ Ht'; rewrite E in H.
Qed.

(** Reading a sized tensor as a mathcomp tensor commutes with relu. *)
Lemma relu_mono : {morph sized_sem : x / relu' x >-> interp_relu x}.
Proof.
move=> x.
move: (relu' x) (relu'E x) => y E.
case: x y E => [[t Ct] t_sized] [[out Cout] Hout] /= E.
case/tensorProtoSizedP: (t_sized) => /= dims dt x3 fd i32 x6 i64 x8 x9 x10 x11 x12 x13 x14 x15 Ht dt_type dims_ok sized.

(* TODO: Let Katya know when this is done *)
