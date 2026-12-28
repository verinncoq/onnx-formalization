(** * The evaluator equals the semantics

[onnx_evaluator_equiv]: for a well-formed model m and sized user tensors
xs that match the declared graph inputs,

  [interpP_t (onnx_evaluator m xs) = outputs (interp_model m (inputs_of xs))]

where [interpP] reads a sized TensorProto as a semantic value (the
TensorProto analogue of [interp]), and [inputs_of xs] are the semantic
inputs read from xs with [interpP].  It is [semantics_equiv] of
[model_equiv], restated as an equation.

[evaluation_cannot_fail]: under the same conditions the evaluator
succeeds. *)

Set Warnings "-notation-overridden,-ambiguous-paths".
From ONNXFormalization.ONNXConverter Require Import model.
From mathcomp Require Import boot algebra order reals Rstruct finmap.
From mathcomp Require Import interval_inference.
From HB Require Import structures.
From Stdlib Require Import Strings.String.
From Stdlib Require Import ZArith Lia Init.Byte Strings.Byte.
From ONNXFormalization.ProtobufDatatypes Require Export float.
From ONNXFormalization.ProtobufDatatypes Require Export int.
From ONNXFormalization.ProtobufDatatypes Require Export bytes.
From Flocq Require Import Bits.
From ONNXFormalization.VNNLIB.ONNX Require Import Syntax Semantics mc_inst real inst_syntax.
From ONNXFormalization.VNNLIB.ONNX Require Import well_formed_model inst_sem.
From ONNXFormalization.VNNLIB.ONNX Require Import proto_bridge model_equiv qTensor.
From ONNXFormalization.ONNXEvaluator Require Import onnx_evaluator.
From ONNXFormalization.VNNLIB.ONNX Require Import equivalence.
From Stdlib Require Import Eqdep_dec.
Import Order.TTheory.
Open Scope order_scope.
Local Open Scope nat_scope.

(** ** Sized TensorProtos and what they mean *)

(** The meaning of a sized TensorProto: [interp] for TensorProtos. *)
Definition interpP (t : sized_proto) : {x : Elem & T (denote x)} := tensorProto_elem t (valP t).

Definition interpP_t {k} (ts : k.-tuple sized_proto) : k.-tuple {x : Elem & T (denote x)} :=
  map_tuple interpP ts.

Lemma vrel_interpP (t : sized_proto) : vrel t (interpP t).
Proof. by exists (valP t). Qed.

(** ** [interpP] is injective on the [qTensor] quotient

Two sized TensorProtos mean the same exactly when they are equal in
[qTensor], i.e. agree on dims, data_type and the data field it selects.
Fields the meaning ignores (name, doc string, raw_data, ...) can differ,
so injectivity holds up to the quotient and not on raw TensorProtos. *)

(** *** [int32_of_Z] and [int64_of_Z] only read their input modulo 2^32 and 2^64 *)

Local Open Scope Z_scope.

Lemma div_mod_byte (z b c : Z) : 0 < b -> 0 < c ->
  ((z mod (b * (256 * c))) / b) mod 256 = (z / b) mod 256.
Proof.
move=> Hb Hc.
have E : z = z mod (b * (256 * c)) + (c * (z / (b * (256 * c))) * 256) * b.
  have H := Z.div_mod z (b * (256 * c)); lia.
by rw [in RHS]E Z.div_add ?Z.mod_add //; lia.
Qed.

Lemma int32_of_Z_mod (z : Z) : int32_of_Z (z mod 4294967296) = int32_of_Z z.
Proof.
  unfold int32_of_Z, uint32_of_Z. cbv beta zeta.
  repeat f_equal;
  (match goal with
    | |- (match Byte.of_N (Z.to_N (?x mod 256)) with Some _ => _ | None => _ end) =
         (match Byte.of_N (Z.to_N (?y mod 256)) with Some _ => _ | None => _ end) =>
        replace (x mod 256) with (y mod 256); [reflexivity|]
    end;
    match goal with
    | |- (?z / ?b) mod 256 = ((?z mod ?M) / ?b) mod 256 =>
        symmetry; replace M with (b * (256 * (M / (b * 256)))) by reflexivity;
        apply div_mod_byte; reflexivity
    | |- ?z mod 256 = (?z mod ?M) mod 256 =>
        have := div_mod_byte z 1 (M / 256) Logic.eq_refl Logic.eq_refl;
        rw !Z.div_1_r Z.mul_1_l; change (256 * (M / 256)) with M; by move=> ->
    end).
Qed.

Lemma int64_of_Z_mod (z : Z) : int64_of_Z (z mod 18446744073709551616) = int64_of_Z z.
Proof.
  unfold int64_of_Z, uint64_of_Z. cbv beta zeta.
  repeat f_equal;
  (match goal with
    | |- (match Byte.of_N (Z.to_N (?x mod 256)) with Some _ => _ | None => _ end) =
         (match Byte.of_N (Z.to_N (?y mod 256)) with Some _ => _ | None => _ end) =>
        replace (x mod 256) with (y mod 256); [reflexivity|]
    end;
    match goal with
    | |- (?z / ?b) mod 256 = ((?z mod ?M) / ?b) mod 256 =>
        symmetry; replace M with (b * (256 * (M / (b * 256)))) by reflexivity;
        apply div_mod_byte; reflexivity
    | |- ?z mod 256 = (?z mod ?M) mod 256 =>
        have := div_mod_byte z 1 (M / 256) Logic.eq_refl Logic.eq_refl;
        rw !Z.div_1_r Z.mul_1_l; change (256 * (M / 256)) with M; by move=> ->
    end).
Qed.

Local Close Scope Z_scope.

(** *** Integers read back from their bytes *)

Lemma byte_of_digit (b : byte) (z : Z) :
  (z mod 256 = Z.of_N (to_N b))%Z ->
  match of_N (Z.to_N (z mod 256)) with Some b' => b' | None => x00 end = b.
Proof. by move=> ->; rw N2Z.id of_to_N. Qed.

Lemma uint64_of_Z_of_uint64 (i : uint64) : uint64_of_Z (Z_of_uint64 i) = i.
Proof.
case: i => [[[[[[[b7 b6] b5] b4] b3] b2] b1] b0].
have B (b : byte) := to_N_bounded b.
move: (B b0) (B b1) (B b2) (B b3) (B b4) (B b5) (B b6) (B b7).
rw /uint64_of_Z /Z_of_uint64.
set n0 := to_N b0; set n1 := to_N b1; set n2 := to_N b2; set n3 := to_N b3;
set n4 := to_N b4; set n5 := to_N b5; set n6 := to_N b6; set n7 := to_N b7.
move=> h0 h1 h2 h3 h4 h5 h6 h7.
have H0 := N2Z.is_nonneg n0; have H1 := N2Z.is_nonneg n1; have H2 := N2Z.is_nonneg n2;
have H3 := N2Z.is_nonneg n3; have H4 := N2Z.is_nonneg n4; have H5 := N2Z.is_nonneg n5;
have H6 := N2Z.is_nonneg n6; have H7 := N2Z.is_nonneg n7.
apply N2Z.inj_le in h0, h1, h2, h3, h4, h5, h6, h7.
f_equal; [f_equal; [f_equal; [f_equal; [f_equal; [f_equal; [f_equal|]|]|]|]|]|];
  apply: byte_of_digit; Z.to_euclidean_division_equations; lia.
Qed.

Lemma int64_of_Z_of_int64 (i : int64) : int64_of_Z (Z_of_int64 i) = i.
Proof.
have M z : int64_of_Z z = int64_of_Z (z mod 18446744073709551616) by rw int64_of_Z_mod.
rw /Z_of_int64; case: Z.leb; first exact: uint64_of_Z_of_uint64.
rw -[RHS](uint64_of_Z_of_uint64 i) -/(int64_of_Z (Z_of_uint64 i)) M (M (Z_of_uint64 i)).
congr int64_of_Z; rw uint64_max_val; Z.to_euclidean_division_equations; lia.
Qed.

Lemma uint32_of_Z_of_uint32 (i : uint32) : uint32_of_Z (Z_of_uint32 i) = i.
Proof.
case: i => [[[b3 b2] b1] b0].
have B (b : byte) := to_N_bounded b.
move: (B b0) (B b1) (B b2) (B b3).
rw /uint32_of_Z /Z_of_uint32.
set n0 := to_N b0; set n1 := to_N b1; set n2 := to_N b2; set n3 := to_N b3.
move=> h0 h1 h2 h3.
have H0 := N2Z.is_nonneg n0; have H1 := N2Z.is_nonneg n1; have H2 := N2Z.is_nonneg n2;
have H3 := N2Z.is_nonneg n3.
apply N2Z.inj_le in h0, h1, h2, h3.
f_equal; [f_equal; [f_equal|]|];
  apply: byte_of_digit; Z.to_euclidean_division_equations; lia.
Qed.

Lemma int32_of_Z_of_int32 (i : int32) : int32_of_Z (Z_of_int32 i) = i.
Proof.
have M z : int32_of_Z z = int32_of_Z (z mod 4294967296) by rw int32_of_Z_mod.
rw /Z_of_int32; case: Z.leb; first exact: uint32_of_Z_of_uint32.
rw -[RHS](uint32_of_Z_of_uint32 i) -/(int32_of_Z (Z_of_uint32 i)) M (M (Z_of_uint32 i)).
congr int32_of_Z; rw /uint32_max /=; Z.to_euclidean_division_equations; lia.
Qed.

Lemma Z_of_int32_inj (d e : int32) : Z_of_int32 d = Z_of_int32 e -> d = e.
Proof. by move=> E; rw -(int32_of_Z_of_int32 d) -(int32_of_Z_of_int32 e) E. Qed.

(** A positive dimension determines its int64. *)
Lemma int64_to_dim_inj (d e : int64) : (0 < int64_to_dim d)%nat ->
  int64_to_dim d = int64_to_dim e -> d = e.
Proof.
rw /int64_to_dim => Hd E.
rw -(int64_of_Z_of_int64 d) -(int64_of_Z_of_int64 e); congr int64_of_Z.
have Pd : (0 < Z_of_int64 d)%Z by move: Hd; case: (Z_of_int64 d).
have Pe : (0 < Z_of_int64 e)%Z by move: Hd; rw E; case: (Z_of_int64 e).
by rw -(Z2Nat.id _ (Z.lt_le_incl _ _ Pd)) -(Z2Nat.id _ (Z.lt_le_incl _ _ Pe)) E.
Qed.

Lemma dims_inj (ds es : seq int64) : all (fun x => 0 < int64_to_dim x)%nat ds ->
  map int64_to_dim ds = map int64_to_dim es -> ds = es.
Proof.
elim: ds es => [|d ds IH] [|e es] //= /andP [Pd P] [E Es].
by rw (int64_to_dim_inj _ _ Pd E) (IH _ P Es).
Qed.

(** A sized TensorProto's meaning determines its content: its dtype, its
dims, and the data of its typed field; and conversely. *)
Lemma tensorProto_elem_inj p1 H1 p2 H2 :
  tensorProto_elem p1 H1 = tensorProto_elem p2 H2 <->
  exists x : Elem,
    [/\ tensor_dtype p1 = Some (sval x), tensor_dtype p2 = Some (sval x),
        apply_op.dims_of p1 = apply_op.dims_of p2
      & @valid_types.typed_field (denote x) p1 = valid_types.typed_field p2].
Proof.
have [x1 [a1 [D1 F1 S1 ->]]] := proto_sized p1 H1.
have [x2 [a2 [D2 F2 S2 ->]]] := proto_sized p2 H2.
split.
  move=> E; have Ex : x1 = x2 by exact: (f_equal (@projT1 _ _) E).
  subst x2; have {}E := inj_pair2_eq_dec _ (@eq_comparable Elem) _ _ _ _ E.
  have Ed := f_equal T_data E; have Es := f_equal T_dims E.
  rw !T_data_interp in Ed; rw !T_dims_interp in Es.
  exists x1; split => //; first by rw S1 S2; exact: dims_inj (andP (valP a1)).1 Es.
  by rw F1 F2 Ed.
case=> x [E1 E2 Es Ef].
have Ex1 : x1 = x by apply: val_inj; apply: Some_inj; rw -D1 E1.
have Ex2 : x2 = x by apply: val_inj; apply: Some_inj; rw -D2 E2.
subst x1 x2; congr existT; congr interp; apply: val_inj.
move: Ef; rw F1 F2 => -[Ed].
by rw (tensor_eta (val a1)) (tensor_eta (val a2)) Ed -S1 -S2 Es.
Qed.

(** For sized TensorProtos, the [qTensor] representative is exactly the
content [tensorProto_elem] reads. *)
Lemma canon_content p1 p2 : tensorProtoSized p1 -> tensorProtoSized p2 ->
  canon_tensor p1 = canon_tensor p2 <->
  exists x : Elem,
    [/\ tensor_dtype p1 = Some (sval x), tensor_dtype p2 = Some (sval x),
        apply_op.dims_of p1 = apply_op.dims_of p2
      & @valid_types.typed_field (denote x) p1 = valid_types.typed_field p2].
Proof.
move=> /tensorProtoSizedP [] dims1 dt1 ? fd1 i1 ? l1 ? ? r1 ? ? ? ? ? -> D1 P1 S1
       /tensorProtoSizedP [] dims2 dt2 ? fd2 i2 ? l2 ? ? r2 ? ? ? ? ? -> D2 P2 S2;
  have Q1 := dims_prod_pos P1; have Q2 := dims_prod_pos P2;
  rw /canon_tensor /storage_of ?(DataType_float D1) ?(DataType_int32 D1) ?(DataType_int64 D1)
     ?(DataType_float D2) ?(DataType_int32 D2) ?(DataType_int64 D2) /=;
  split.
all: try (case=> Ed Edt *; subst; congruence).
all: try (case=> -[x Hx] /= [E1 E2 Es Ef]; congruence).
- case=> Ed Edt Ed'; subst dims2 dt2 fd2.
  exists (exist _ FLOAT_TensorProto isT); split => //=.
  by case: fd1 S1 {S2} => [|? ?] S //=; move: Q1; rw -S.
- case=> -[x Hx] /= [E1 E2 Es Ef]; move: E1 Ef; rw D1 => -[?]; subst x.
  rw (Z_of_int32_inj _ _ (etrans (DataType_float D1) (esym (DataType_float D2)))) Es.
  case: fd1 S1 => [|? ?] S1 /=; first by move: Q1; rw -S1 /= ltnn.
  case: fd2 S2 => [|? ?] S2 /=; first by move: Q2; rw -S2 /= ltnn.
  by case=> -> ->.
- case=> Ed Edt Ed'; subst dims2 dt2 i2.
  exists (exist _ INT32_TensorProto isT); split => //=.
  by case: i1 S1 {S2} => [|? ?] S //=; move: Q1; rw -S.
- case=> -[x Hx] /= [E1 E2 Es Ef]; move: E1 Ef; rw D1 => -[?]; subst x.
  rw (Z_of_int32_inj _ _ (etrans (DataType_int32 D1) (esym (DataType_int32 D2)))) Es.
  case: i1 S1 => [|? ?] S1 /=; first by move: Q1; rw -S1 /= ltnn.
  case: i2 S2 => [|? ?] S2 /=; first by move: Q2; rw -S2 /= ltnn.
  by case=> -> ->.
- case=> Ed Edt Ed'; subst dims2 dt2 l2.
  exists (exist _ INT64_TensorProto isT); split => //=.
  by case: l1 S1 {S2} => [|? ?] S //=; move: Q1; rw -S.
- case=> -[x Hx] /= [E1 E2 Es Ef]; move: E1 Ef; rw D1 => -[?]; subst x.
  rw (Z_of_int32_inj _ _ (etrans (DataType_int64 D1) (esym (DataType_int64 D2)))) Es.
  case: l1 S1 => [|? ?] S1 /=; first by move: Q1; rw -S1 /= ltnn.
  case: l2 S2 => [|? ?] S2 /=; first by move: Q2; rw -S2 /= ltnn.
  by case=> -> ->.
Qed.

Lemma interpP_inj (t1 t2 : sized_proto) :
  interpP t1 = interpP t2 <-> (t1 = t2 %[mod qTensor])%qT.
Proof.
have C := canon_content t1 t2 (valP t1) (valP t2).
split => [E | /qtensor_eqmodP/eqP/C E].
  by apply/qtensor_eqmodP/eqP/C; apply: (proj1 (tensorProto_elem_inj _ (valP t1) _ (valP t2))).
exact: (proj2 (tensorProto_elem_inj _ (valP t1) _ (valP t2))).
Qed.

(** Passing to the quotient keeps the meaning. *)
Lemma interp_pi (t : sized_proto) : interpP (\pi_sized_qTensor t)%qT = interpP t.
Proof. by apply/interpP_inj/sized_qtensor_piE; exact: sized_qtensor_piK. Qed.

(** ** The semantic inputs, read from the user tensors *)

(** The user tensor for a graph input: the only one of its name. *)
Definition input_proto (xs : seq sized_proto) (v : ValueInfoProto) : option sized_proto :=
  if value_name v is Some nm then
    if [seq t : sized_proto <- xs | tensor_has_name nm t] is [:: t] then Some t else None
  else None.

(** A user tensor has the dtype and dims a graph input declares. *)
Definition input_typed (v : ValueInfoProto) (t : sized_proto) : bool :=
  (value_tensor_type v == Some (sval (projT1 (interpP t)))) &&
  (omap (map int64_to_dim) (value_dims v) == Some (shape_dims (interpP t))).

Definition input_ok (xs : seq sized_proto) (v : ValueInfoProto) : bool :=
  if input_proto xs v is Some t then input_typed v t else false.

(** Every graph input has one user tensor, of its declared type. *)
Definition inputs_typed (m : ModelProto) (xs : seq sized_proto) : bool :=
  all (input_ok xs) (graph_inputs m).

(** The semantic value of a graph input, read from its user tensor. *)
Definition input_value (v : ValueInfoProto) (Hv : value_info_ok v) (o : option sized_proto)
  (H : if o is Some t then input_typed v t else false) : value_info_tensor v Hv :=
  match o as o0 return (if o0 is Some t then input_typed v t else false) -> value_info_tensor v Hv with
  | Some t => fun H => value_info_of v Hv (interpP t) (eqP (andP H).1) (eqP (andP H).2)
  | None => fun H => False_rect _ (notF H)
  end H.

(** The semantic inputs of m read from the user tensors xs. *)
Definition inputs_of (m : ModelProto) (Hm : model_well_formed m) (xs : seq sized_proto)
  (H : inputs_typed m xs) :
  {dffun forall i : 'I_(size (graph_inputs m)),
     value_info_tensor (tnth (in_tuple (graph_inputs m)) i)
       (input_value_info_ok Hm (mem_tnth i (in_tuple (graph_inputs m))))} :=
  [ffun i => input_value _ _ (input_proto xs (tnth (in_tuple (graph_inputs m)) i))
                         (allP H _ (mem_tnth i (in_tuple (graph_inputs m))))].

(** The semantic outputs of m, as values. *)
Definition outputs_elem (m : ModelProto) (Hm : model_well_formed m)
  (out : {dffun forall i : 'I_(size (graph_outputs m)),
            value_info_tensor (tnth (in_tuple (graph_outputs m)) i)
              (output_value_info_ok Hm (mem_tnth i (in_tuple (graph_outputs m))))})
  : (size (graph_outputs m)).-tuple {x : Elem & T (denote x)} :=
  [tuple value_info_elem _ _ (out i) | i < size (graph_outputs m)].

Lemma input_value_elem v Hv o H t : o = Some t ->
  value_info_elem v Hv (input_value v Hv o H) = interpP t.
Proof. by move=> E; subst o; exact: value_info_elem_of. Qed.

Lemma inputs_of_mean m Hm xs H :
  inputs_mean (fun i => input_value_info_ok Hm (mem_tnth i (in_tuple (graph_inputs m))))
              (map val xs) (inputs_of m Hm xs H).
Proof.
move=> i nm Hnm; rw ffunE.
move: (allP H _ _); rw /input_ok /input_proto Hnm.
case E: [seq t : sized_proto <- xs | tensor_has_name nm t] => [|t [|? ?]] // Ht.
exists (val t).
  by rw -[RHS]/(map val [:: t]) -E filter_map.
by rw (input_value_elem _ _ _ _ t) //; exact: vrel_interpP.
Qed.

(** ** The theorem *)

Theorem onnx_evaluator_equiv (m : ModelProto) (Hm : model_well_formed m) (xs : seq sized_proto)
  (H : inputs_typed m xs) :
  exists ys : (size (graph_outputs m)).-tuple sized_proto,
    onnx_evaluator m (map val xs) = Success (map val ys) /\
    interpP_t ys = outputs_elem m Hm (interp_model m Hm (inputs_of m Hm xs H)).
Proof.
have [ts [E R]] := semantics_equiv m Hm _ _ (inputs_of_mean m Hm xs H).
have Hs i : tensorProtoSized (tnth ts i) by case: (R i).
exists [tuple SizedProto (tnth ts i) (Hs i) | i < size (graph_outputs m)]; split.
  rw E; congr Success; rw -map_comp -[LHS](map_tnth_enum ts) /=; by apply: eq_map => i.
apply: eq_from_tnth => i; rw /interpP_t /outputs_elem tnth_map !tnth_mktuple /interpP /=.
case: (R i) => Hs2 E2; rw -E2; congr tensorProto_elem; exact: bool_irrelevance.
Qed.

(** The evaluator succeeds on a well-formed model when the user tensors fit
its graph inputs.  The tensors [xs] are sized, i.e. their data fills their
dims, and [inputs_typed m xs] says that every graph input has exactly one
tensor of its name in [xs], with the dtype and dims it declares.  Other
tensors in [xs] are ignored. *)
Theorem evaluation_cannot_fail (m : ModelProto) (xs : seq sized_proto) :
  model_well_formed m -> inputs_typed m xs ->
  isSuccess (onnx_evaluator m (map val xs)).
Proof. by move=> Hm H; have [ys [-> _]] := onnx_evaluator_equiv m Hm xs H. Qed.
