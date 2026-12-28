Set Warnings "-notation-overridden,-ambiguous-paths".
From ONNXFormalization.ONNXConverter Require Import model.

From mathcomp Require Import boot algebra order.
From mathcomp Require Import interval_inference.
From HB Require Import structures.
From Stdlib Require Import Strings.String.
From Stdlib Require Import ZArith Init.Byte Strings.Byte.
From ONNXFormalization.ProtobufDatatypes Require Export float.
From ONNXFormalization.ProtobufDatatypes Require Export int.
From ONNXFormalization.ProtobufDatatypes Require Export bytes.
From Flocq Require Import Bits.
From ONNXFormalization.VNNLIB.ONNX Require Import Syntax Semantics mc_inst.
From ONNXFormalization.ONNXEvaluator Require Import onnx_evaluator.
Import Order.TTheory.
Import Order.DefaultSeqProdOrder.
Import Order.DefaultProdOrder.
Open Scope order_scope.


(********************************************)
(*********** SIZED TENSORPROTOS *************)
(********************************************)

(** Two independent views of a TensorProto, and the type that combines them:
- [sized_proto]: a TensorProto whose data fills its dims;
- [qTensor]: a TensorProto up to the fields that do not affect its meaning;
- [sized_qTensor]: both;
- [well_formed_tensor t] (in [well_formed_model]): a [sized_qTensor] with the
  dims and dtype that [t] declares. *)

Definition DataType_TensorProto_of_int32 (i : int32) : option DataType_TensorProto :=
  match Z_of_int32 i with
  | 0 => Some UNDEFINED_TensorProto
  | 1 => Some FLOAT_TensorProto
  | 2 => Some UINT8_TensorProto
  | 3 => Some INT8_TensorProto
  | 4 => Some UINT16_TensorProto
  | 5 => Some INT16_TensorProto
  | 6 => Some INT32_TensorProto
  | 7 => Some INT64_TensorProto
  | 8 => Some STRING_TensorProto
  | 9 => Some BOOL_TensorProto
  | 10 => Some FLOAT16_TensorProto
  | 11 => Some DOUBLE_TensorProto
  | 12 => Some UINT32_TensorProto
  | 13 => Some UINT64_TensorProto
  | 14 => Some COMPLEX64_TensorProto
  | 15 => Some COMPLEX128_TensorProto
  | 16 => Some BFLOAT16_TensorProto
  | 17 => Some FLOAT8E4M3FN_TensorProto
  | 18 => Some FLOAT8E4M3FNUZ_TensorProto
  | 19 => Some FLOAT8E5M2_TensorProto
  | 20 => Some FLOAT8E5M2FNUZ_TensorProto
  | 21 => Some UINT4_TensorProto
  | 22 => Some INT4_TensorProto
  | 23 => Some FLOAT4E2M1_TensorProto
  | _ => None
  end%Z.

Definition int64_to_dim (i : int64) : nat := Z.to_nat (Z_of_int64 i).

Lemma DataType_float {t} :
  DataType_TensorProto_of_int32 t = Some FLOAT_TensorProto -> Z_of_int32 t = 1%Z.
Proof.
rewrite /DataType_TensorProto_of_int32.
case: (Z_of_int32 t) => [|p|p] //=; do ? case: p => [p|p|] //=.
Qed.

Lemma DataType_int32 {t} :
  DataType_TensorProto_of_int32 t = Some INT32_TensorProto -> Z_of_int32 t = 6%Z.
Proof.
rewrite /DataType_TensorProto_of_int32.
case: (Z_of_int32 t) => [|p|p] //=; do ? case: p => [p|p|] //=.
Qed.

Lemma DataType_int64 {t} :
  DataType_TensorProto_of_int32 t = Some INT64_TensorProto -> Z_of_int32 t = 7%Z.
Proof.
rewrite /DataType_TensorProto_of_int32.
case: (Z_of_int32 t) => [|p|p] //=; do ? case: p => [p|p|] //=.
Qed.

(** Written with muln rather than \prod so that it can be computed: over nat,
    \prod elaborates to the ring multiplication, which vm_compute normalises. *)
Definition dims_prod (dims : seq int64) : nat :=
  foldr (fun d => muln (int64_to_dim d)) 1%nat dims.

Lemma dims_prodE dims : dims_prod dims = \prod_(d <- dims) int64_to_dim d.
Proof. by elim: dims => [|d ds /= ->]; rewrite ?big_nil // big_cons. Qed.

Lemma dims_prod_pos {dims : seq int64} : all (fun x => 0 < int64_to_dim x)%nat dims -> (dims_prod dims > 0)%nat.
Proof.
elim: dims => //= x xs IHxs /andP [Hx Hxs].
rewrite /dims_prod /= muln_gt0; apply/andP; split => //.
exact: IHxs.
Qed.

Definition tensorProtoSized (t : TensorProto) : bool :=
  let: TensorProto.constructor dims data_type _ fd i32 _ i64 _ _ _ _ _ _ _ _ := t in
  (all (fun x => 0 < int64_to_dim x)%nat dims) &&
  if data_type is Some dt then
    match DataType_TensorProto_of_int32 dt with
    | Some FLOAT_TensorProto => size fd  == dims_prod dims
    | Some INT32_TensorProto => size i32 == dims_prod dims
    | Some INT64_TensorProto => size i64 == dims_prod dims
    | _ => false
    end
  else false.

Variant tensorProtoSized_spec (t : TensorProto) : Prop :=
  | TFloat dims dt x3 fd i32 x6 i64 x8 x9 x10 x11 x12 x13 x14 x15 of
      t = TensorProto.constructor dims (Some dt) x3 fd i32 x6 i64 x8 x9 x10 x11 x12 x13 x14 x15 &
      DataType_TensorProto_of_int32 dt = Some FLOAT_TensorProto &
      all (fun x => 0 < int64_to_dim x)%nat dims &
      size fd = dims_prod dims
  | TInt32 dims dt x3 fd i32 x6 i64 x8 x9 x10 x11 x12 x13 x14 x15 of
      t = TensorProto.constructor dims (Some dt) x3 fd i32 x6 i64 x8 x9 x10 x11 x12 x13 x14 x15 &
      DataType_TensorProto_of_int32 dt = Some INT32_TensorProto &
      all (fun x => 0 < int64_to_dim x)%nat dims &
      size i32 = dims_prod dims
  | TInt64 dims dt x3 fd i32 x6 i64 x8 x9 x10 x11 x12 x13 x14 x15 of
      t = TensorProto.constructor dims (Some dt) x3 fd i32 x6 i64 x8 x9 x10 x11 x12 x13 x14 x15 &
      DataType_TensorProto_of_int32 dt = Some INT64_TensorProto &
      all (fun x => 0 < int64_to_dim x)%nat dims &
      size i64 = dims_prod dims.

Lemma tensorProtoSizedP t : tensorProtoSized t -> tensorProtoSized_spec t.
Proof.
case: t => dims [dt|] x3 fd i32 x6 i64 x8 x9 x10 x11 x12 x13 x14 x15 //= /andP [Hall] //.
case E: (DataType_TensorProto_of_int32 dt) => [[]|] //= /eqP H;
                                              first [ by eapply TFloat; [reflexivity | exact: E | exact: Hall | exact: H]
                                                    | by eapply TInt32; [reflexivity | exact: E | exact: Hall | exact: H]
                                                    | by eapply TInt64; [reflexivity | exact: E | exact: Hall | exact: H] ].
Qed.

(** A TensorProto of a supported dtype with positive dims, whose data fills
them. *)
Record sized_proto := SizedProto {
  proto_val :> TensorProto;
  _ : tensorProtoSized proto_val;
}.

#[warnings="-projection-no-head-constant,-redundant-canonical-projection"]
HB.instance Definition _ := [isSub for proto_val].
#[warnings="-redundant-canonical-projection"]
HB.instance Definition _ := [Equality of sized_proto by <:].

(********************************************)
(******** QUOTIENT BY RELEVANT DATA *********)
(********************************************)

(** A TensorProto carries one data field per storage class, but only the one
 selected by its data_type enum is meaningful. Two TensorProtos are identified
 when they have the same dims and data_type and agree on that field;
 all other fields, the name included, are ignored. The mapping from data_type to field follows onnx.proto. **)

Inductive tensor_storage :=
| FloatStorage   (* float_data:  FLOAT, COMPLEX64 *)
| Int32Storage   (* int32_data:  UINT8, INT8, UINT16, INT16, INT32, BOOL, FLOAT16,
                    BFLOAT16, FLOAT8*, UINT4, INT4, FLOAT4E2M1 *)
| StringStorage  (* string_data: STRING *)
| Int64Storage   (* int64_data:  INT64 *)
| DoubleStorage  (* double_data: DOUBLE, COMPLEX128 *)
| UInt64Storage  (* uint64_data: UINT32, UINT64 *)
| NoStorage.     (* UNDEFINED, missing or unknown data_type *)

Definition storage_of (data_type : option int32) : tensor_storage :=
  match data_type with
  | None => NoStorage
  | Some d =>
      match Z_of_int32 d with
      | 1%Z | 14%Z => FloatStorage
      | 2%Z | 3%Z | 4%Z | 5%Z | 6%Z | 9%Z | 10%Z | 16%Z
      | 17%Z | 18%Z | 19%Z | 20%Z | 21%Z | 22%Z | 23%Z => Int32Storage
      | 8%Z => StringStorage
      | 7%Z => Int64Storage
      | 11%Z | 15%Z => DoubleStorage
      | 12%Z | 13%Z => UInt64Storage
      | _ => NoStorage
      end
  end.

(** Canonical representative: keep dims, data_type and the data field
 data_type selects, and reset every other field (the name included) to its
 default. **)
Definition canon_tensor (t : TensorProto) : TensorProto :=
  match t with
  | TensorProto.constructor dims dt _ fd i32d sd i64d _ _ _ _ _ dd u64d _ =>
      let mk fd i32d sd i64d dd u64d :=
        TensorProto.constructor dims dt None fd i32d sd i64d None None None nil None dd u64d nil in
      match storage_of dt with
      | FloatStorage  => mk fd  nil  nil nil  nil nil
      | Int32Storage  => mk nil i32d nil nil  nil nil
      | StringStorage => mk nil nil  sd  nil  nil nil
      | Int64Storage  => mk nil nil  nil i64d nil nil
      | DoubleStorage => mk nil nil  nil nil  dd  nil
      | UInt64Storage => mk nil nil  nil nil  nil u64d
      | NoStorage     => mk nil nil  nil nil  nil nil
      end
  end.

Lemma canon_tensorK (t : TensorProto) : canon_tensor (canon_tensor t) = canon_tensor t.
Proof.
case: t => ? dt *; rewrite /canon_tensor.
by case E: (storage_of dt); rewrite E.
Qed.

(** The quotient does not depend on the size, and the size respects it. *)
Lemma canon_sized (t : TensorProto) : tensorProtoSized (canon_tensor t) = tensorProtoSized t.
Proof.
case: t => dims [dt|] *; last by rewrite /canon_tensor /= andbF.
case D: (DataType_TensorProto_of_int32 dt) => [x|]; last first.
  by rewrite /canon_tensor; case: (storage_of _); rewrite /tensorProtoSized /= !D.
case: x D => D; try by rewrite /canon_tensor; case: (storage_of _); rewrite /tensorProtoSized !D.
- by rewrite /canon_tensor /storage_of (DataType_float D) /tensorProtoSized !D.
- by rewrite /canon_tensor /storage_of (DataType_int32 D) /tensorProtoSized !D.
- by rewrite /canon_tensor /storage_of (DataType_int64 D) /tensorProtoSized !D.
Qed.

(** Equivalence on TensorProto: same data_type and same relevant data. **)
Definition tensor_eqmod : rel TensorProto :=
  fun t1 t2 => canon_tensor t1 == canon_tensor t2.

Local Open Scope quotient_scope.

Record qTensor := QTensor {
  qtensor_val :> TensorProto;
  _ : canon_tensor qtensor_val == qtensor_val;
}.

#[warnings="-projection-no-head-constant,-redundant-canonical-projection"]
HB.instance Definition _ := [isSub for qtensor_val].
#[warnings="-redundant-canonical-projection"]
HB.instance Definition _ := [Equality of qTensor by <:].

Definition qtensor_pi (t : TensorProto) : qTensor :=
  @QTensor (canon_tensor t) (introT eqP (canon_tensorK t)).

Lemma qtensor_reprK : cancel qtensor_val qtensor_pi.
Proof. by move=> q; apply: val_inj => /=; apply/eqP; case: q. Qed.

HB.instance Definition _ := isQuotient.Build TensorProto qTensor qtensor_reprK.

Lemma qtensor_pi_eq : {mono \pi_qTensor : x y / tensor_eqmod x y >-> x == y}.
Proof. by move=> x y; rewrite unlock -val_eqE. Qed.

Lemma qtensor_reprE (t : TensorProto) : repr (\pi_qTensor t) = canon_tensor t.
Proof. by rewrite !unlock. Qed.

HB.instance Definition _ := isEqQuotient.Build TensorProto tensor_eqmod qTensor qtensor_pi_eq.

Lemma qtensor_eqmodP (x y : TensorProto) :
  reflect (x = y %[mod qTensor]) (tensor_eqmod x y).
Proof. by rewrite -qtensor_pi_eq; apply: eqP. Qed.

Lemma qtensor_piK (t : qTensor) : \pi_qTensor (qtensor_val t) = t.
Proof. by rewrite unlock; exact: qtensor_reprK. Qed.

(********************************************)
(*********** SIZED AND QUOTIENTED ***********)
(********************************************)

(** Both at once. It coerces to [qTensor] and to [sized_proto]; the two paths to
TensorProto are convertible. *)
Record sized_qTensor := SizedQTensor {
  sized_qtensor_val :> qTensor;
  _ : tensorProtoSized sized_qtensor_val
}.

#[warnings="-projection-no-head-constant,-redundant-canonical-projection"]
HB.instance Definition _ := [isSub for sized_qtensor_val].
#[warnings="-redundant-canonical-projection"]
HB.instance Definition _ := [Equality of sized_qTensor by <:].

Coercion sized_qtensor_proto (q : sized_qTensor) : sized_proto := SizedProto q (valP q).

Lemma qtensor_pi_sized (t : sized_proto) : tensorProtoSized (\pi_qTensor t).
Proof. by rewrite unlock /= canon_sized; exact: valP. Qed.

Definition sized_qtensor_pi (t : sized_proto) : sized_qTensor :=
  SizedQTensor (\pi_qTensor t) (qtensor_pi_sized t).

Lemma sized_qtensor_reprK : cancel sized_qtensor_proto sized_qtensor_pi.
Proof. by move=> q; apply: val_inj; exact: qtensor_piK. Qed.

HB.instance Definition _ := isQuotient.Build sized_proto sized_qTensor sized_qtensor_reprK.

Lemma sized_qtensor_piK (q : sized_qTensor) : \pi_sized_qTensor (q : sized_proto) = q.
Proof. by rewrite unlock; exact: sized_qtensor_reprK. Qed.

(** On sized TensorProtos the two quotients agree. *)
Lemma sized_qtensor_piE (a b : sized_proto) :
  a = b %[mod sized_qTensor] <-> a = b %[mod qTensor].
Proof.
split=> [|E]; last by rewrite unlock; apply: val_inj.
by rewrite {1 2}unlock => /(congr1 val).
Qed.

(** [tensor_eqmod] on sized TensorProtos. *)
Definition sized_eqmod : rel sized_proto := fun a b => tensor_eqmod a b.

Lemma sized_qtensor_pi_eq :
  {mono \pi_sized_qTensor : x y / sized_eqmod x y >-> x == y}.
Proof.
move=> x y; rewrite /sized_eqmod -qtensor_pi_eq.
by apply/eqP/eqP => /sized_qtensor_piE.
Qed.

HB.instance Definition _ :=
  isEqQuotient.Build sized_proto sized_eqmod sized_qTensor sized_qtensor_pi_eq.
