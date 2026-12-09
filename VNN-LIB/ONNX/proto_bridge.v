(** * From TensorProtos to evaluator tensors, and the operators

The evaluator's operators work on TensorProtos through [apply_op], which
reads each TensorProto as an evaluator tensor [tensor R] of its dtype R,
runs the typed operator and writes the outputs back with [to_tensor]. The
semantics reads a sized TensorProto with [tensorProto_elem].

This file links the two readings:
- [proto_sized]: a sized TensorProto of dtype x is a [sized_t (denote x)]
  [a] that it holds in its typed field, and it means [interp a];
- [to_tensor_sized]: what [apply_op] writes for a [sized_t] output means its
  [interp];
- [apply_opE]: [apply_op] on TensorProtos of one dtype runs the typed
  operator on the evaluator tensors they hold.

With these, each operator's contract on TensorProtos ([relu_correct],
[gemm2_correct], [gemm3_correct]) follows from its morph lemma on
[sized_t] ([relu_morph], [gemm2_morph], [gemm3_morph]). *)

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
From ONNXFormalization.VNNLIB.ONNX Require Import equivalence pointwise matrix_pointwise gemm_morph.
From ONNXFormalization.ONNXEvaluator Require Import op_gemm.
Import Order.TTheory.
Open Scope order_scope.
Import EqNotations.
Local Open Scope nat_scope.


(** [T_data] of a tensor read from a list is the list. *)
Lemma T_data_tensor_of_seq {R k} (u : {posnum nat} ^ k) (s : seq R) E :
  T_data (existT _ k (existT _ u (tensor_of_seq u s E))) = s.
Proof.
rw /T_data /= -[RHS](map_tnth_cast _ E).
by apply: eq_map => i; rw /nT_flat /= mxE.
Qed.

Lemma T_dims_shape tp : all (fun x => 0 < int64_to_dim x) (get_dims tp) ->
  map val (projT2 (tensorProto_shape tp)) = map int64_to_dim (get_dims tp).
Proof.
move=> pos; have := map_dims_type (map int64_to_dim (get_dims tp)).
rw /tensorProto_shape => E; rw E -map_comp; apply/eq_in_map => d /(allP pos).
exact: dimc_id.
Qed.

(** [tensorProto_elem] on a TensorProto of a known dtype. *)
Lemma tensorProto_elemE tp (Hs : tensorProtoSized tp) x (E : tensor_dtype tp = Some x) :
  exists Hx Hw,
    tensorProto_elem tp Hs =
    existT _ (exist _ x Hx)
      (existT _ (projT1 (tensorProto_shape tp))
         (existT _ (projT2 (tensorProto_shape tp))
            (tensorProto_tensor (projT2 (tensorProto_shape tp)) x Hx tp Hw Hs))).
Proof.
rw /tensorProto_elem; move: (tensorProtoSized_dtype Hs).
by rw E => H; exists (andP H).1, (dims_match_shape Hs (andP H).2).
Qed.

(** ** From a sized TensorProto to an evaluator tensor *)

(** A sized TensorProto is, for its dtype x, an evaluator tensor of
[denote x]: its typed field holds the data, its dims are the dims, and it
means that tensor. *)
Lemma proto_sized tp (Hs : tensorProtoSized tp) :
  exists (x : Elem) (a : sized_t (denote x)),
    [/\ tensor_dtype tp = Some (sval x),
        typed_field tp = Success (tdata (val a)),
        dims_of tp = tdims (val a)
      & tensorProto_elem tp Hs = existT _ x (interp a)].
Proof.
have Hd := Hs; case/tensorProtoSizedP: Hd => dims dt x3 fd i32 x6 i64 x8 x9 x10 x11 x12 x13 x14 x15 Et D P Sz;
  subst tp.
- have Hx : FLOAT_TensorProto \in supported_types by [].
  have Ha : well_sized (Tensor dims fd) by rw /well_sized /pos_dims /dims_match /= P Sz eqxx.
  exists (exist _ FLOAT_TensorProto Hx : Elem), (Sized _ _ Ha).
  have Edt : tensor_dtype (TensorProto_constructor dims (Some dt) x3 fd i32 x6 i64 x8 x9 x10 x11 x12 x13 x14 x15) = Some FLOAT_TensorProto by rw /= D.
  split => //.
  + rw /=; case: fd Hs Sz Ha Edt => [|f fd] Hs Sz Ha Edt //; by have := dims_prod_pos P; rw -Sz.
  have [Hx' [Hw ->]] := tensorProto_elemE _ Hs _ Edt.
  rw (bool_irrelevance Hx' Hx); congr existT; apply: T_eqP.
  + by rw T_dims_interp; exact: (T_dims_shape (TensorProto_constructor _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) P).
  + by rw T_data_interp /= T_data_tensor_of_seq.
- have Hx : INT32_TensorProto \in supported_types by [].
  have Ha : well_sized (Tensor dims i32) by rw /well_sized /pos_dims /dims_match /= P Sz eqxx.
  exists (exist _ INT32_TensorProto Hx : Elem), (Sized _ _ Ha).
  have Edt : tensor_dtype (TensorProto_constructor dims (Some dt) x3 fd i32 x6 i64 x8 x9 x10 x11 x12 x13 x14 x15) = Some INT32_TensorProto by rw /= D.
  split => //.
  + rw /=; case: i32 Hs Sz Ha Edt => [|f i32] Hs Sz Ha Edt //; by have := dims_prod_pos P; rw -Sz.
  have [Hx' [Hw ->]] := tensorProto_elemE _ Hs _ Edt.
  rw (bool_irrelevance Hx' Hx); congr existT; apply: T_eqP.
  + by rw T_dims_interp; exact: (T_dims_shape (TensorProto_constructor _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) P).
  + by rw T_data_interp /= T_data_tensor_of_seq.
- have Hx : INT64_TensorProto \in supported_types by [].
  have Ha : well_sized (Tensor dims i64) by rw /well_sized /pos_dims /dims_match /= P Sz eqxx.
  exists (exist _ INT64_TensorProto Hx : Elem), (Sized _ _ Ha).
  have Edt : tensor_dtype (TensorProto_constructor dims (Some dt) x3 fd i32 x6 i64 x8 x9 x10 x11 x12 x13 x14 x15) = Some INT64_TensorProto by rw /= D.
  split => //.
  + rw /=; case: i64 Hs Sz Ha Edt => [|f i64] Hs Sz Ha Edt //; by have := dims_prod_pos P; rw -Sz.
  have [Hx' [Hw ->]] := tensorProto_elemE _ Hs _ Edt.
  rw (bool_irrelevance Hx' Hx); congr existT; apply: T_eqP.
  + by rw T_dims_interp; exact: (T_dims_shape (TensorProto_constructor _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) P).
  + by rw T_data_interp /= T_data_tensor_of_seq.
Qed.

Lemma tensor_eta {R} (t : apply_op.tensor R) : t = Tensor (tdims t) (tdata t).
Proof. by case: t. Qed.

(** ** From an evaluator tensor back to a TensorProto *)

Lemma sized_t_nonempty {R} (a : sized_t R) : tdata (val a) <> [::].
Proof.
case: a => -[ds d] /andP [P /eqP Sz] /= E; move: Sz; rw E /=.
by have := dims_prod_pos P => /[swap] <-.
Qed.

Lemma tensor_dtype_to_tensor (x : Elem) ds (d : seq (denote x)) :
  tensor_dtype (to_tensor ds d) = Some (sval x).
Proof. by case: x d => -[]. Qed.

Lemma typed_field_to_tensor (x : Elem) ds (d : seq (denote x)) : d <> [::] ->
  typed_field (to_tensor ds d) = Success d.
Proof. by case: x d => -[] // Hx [|? ?]. Qed.

Lemma dims_of_to_tensor (x : Elem) ds (d : seq (denote x)) : dims_of (to_tensor ds d) = ds.
Proof. by case: x d => -[]. Qed.

(** The tensor the evaluator writes for an output is sized, and means
the output. *)
Lemma to_tensor_sized (x : Elem) (a : sized_t (denote x)) :
  exists Hs : tensorProtoSized (to_tensor (tdims (val a)) (tdata (val a))),
    tensorProto_elem _ Hs = existT _ x (interp a).
Proof.
have ne := sized_t_nonempty a.
have Hs : tensorProtoSized (to_tensor (tdims (val a)) (tdata (val a))).
  case: x a ne => -[] // Hx [[ds d] Ha] _; case/andP: (Ha) => P /eqP Sz;
    by rw /tensorProtoSized /= -Sz eqxx andbT; exact: P.
exists Hs; have [x' [a' [Edt Etf Edims ->]]] := proto_sized _ Hs.
have Ex : x' = x.
  by apply: val_inj; apply: Some_inj; rw -Edt tensor_dtype_to_tensor.
subst x'; congr existT; congr interp; apply: val_inj.
move: Etf Edims; rw typed_field_to_tensor // dims_of_to_tensor => -[Ed] Eds.
by rw (tensor_eta (val a)) (tensor_eta (val a')) Ed Eds.
Qed.

(** ** [apply_op] on typed inputs *)

Definition elem_code (x : DataType_TensorProto) : Z :=
  match x with FLOAT_TensorProto => 1 | INT32_TensorProto => 6 | _ => 7 end.

Lemma elem_codeE (x : Elem) dt :
  DataType_TensorProto_of_int32 dt = Some (sval x) -> Z_of_int32 dt = elem_code (sval x).
Proof.
case: x => -[] //= _; rw /DataType_TensorProto_of_int32;
case: (Z_of_int32 dt) => [|p|p] //; do 6 try case: p => [p|p|] //.
Qed.

Lemma tensor_dtypeP t y : tensor_dtype t = Some y ->
  exists2 dt, dtype_of t = Some dt & DataType_TensorProto_of_int32 dt = Some y.
Proof. by case: t => ? [dt|] //= ? ? ? ? ? ? ? ? ? ? ? ? ? E; exists dt. Qed.

Lemma dispatchE (x : Elem) t : tensor_dtype t = Some (sval x) ->
  dispatch (dtype_of t) = Success (denote x : validType).
Proof.
case/tensor_dtypeP => dt -> D; rw /dispatch /= (elem_codeE _ _ D).
by case: x D => -[].
Qed.

Lemma mapM_tupleE {A B} (f : A -> error_option B) {k} (xs : k.-tuple A) (ys : k.-tuple B) :
  (forall i, f (tnth xs i) = Success (tnth ys i)) -> mapM_tuple f xs = Success ys.
Proof.
elim: k xs ys => [|k IH] xs ys H /=; first by rw (tuple0 ys).
have h : f (thead xs) = Success (thead ys) by exact: H.
have h2 : mapM_tuple f (behead_tuple xs) = Success (behead_tuple ys).
  by apply: IH => i; rw !tnth_behead; exact: H.
rw h /= h2 /=; congr Success; apply: val_inj => /=; by case: ys {H h h2} => -[|? ?].
Qed.

Lemma In_mem {A : eqType} (x : A) s : List.In x s -> x \in s.
Proof. by elim: s => //= a s IH [->|/IH xin]; rw inE ?eqxx ?xin ?orbT. Qed.

Lemma tnth_index {A : eqType} (x : A) (s : seq A) :
  x \in s -> exists i : 'I_(size s), x = tnth (in_tuple s) i.
Proof.
by rw -index_mem => Hi; exists (Ordinal Hi); rw (tnth_nth x) /= nth_index // -index_mem.
Qed.

(** [apply_op] on TensorProtos of one dtype x, read as evaluator tensors
[As] of [denote x], runs the typed operator on [As]. *)
Lemma apply_opE {k l} (op : forall R : validType, k.+1.-tuple (apply_op.tensor R) -> error_option (l.+1.-tuple (apply_op.tensor R)))
  (x : Elem) (Xs : k.+1.-tuple TensorProto) (As : k.+1.-tuple (sized_t (denote x))) ys :
  (forall i, tensor_dtype (tnth Xs i) = Some (sval x)) ->
  (forall i, typed_field (tnth Xs i) = Success (tdata (val (tnth As i)))) ->
  (forall i, dims_of (tnth Xs i) = tdims (val (tnth As i))) ->
  op (denote x) (map_tuple val As) = Success ys ->
  apply_op op Xs = Success (map_tuple (fun y => to_tensor (tdims y) (tdata y)) ys).
Proof.
move=> Hdt Htf Hdims Hop; rw /apply_op.
have -> : List.forallb (fun X => same_dtype (dtype_of X) (dtype_of (thead Xs))) Xs = true.
  apply/List.forallb_forall => X /In_mem /tnthP [i ->].
  have [dt Edt Dt] := tensor_dtypeP _ _ (Hdt i).
  have [d0 Ed0 D0] := tensor_dtypeP _ _ (Hdt ord0).
  rw Edt -[thead Xs]/(tnth Xs ord0) Ed0 /= (elem_codeE _ _ Dt) (elem_codeE _ _ D0).
  exact: Z.eqb_refl.
have M : mapM_tuple (fun X => d <- @typed_field (denote x) X;; Success (Tensor (dims_of X) d)) Xs
         = Success (map_tuple val As).
  by apply: mapM_tupleE => i; rw Htf /= Hdims tnth_map -tensor_eta.
rw -[thead Xs]/(tnth Xs ord0) (dispatchE _ _ (Hdt ord0)).
cbn beta iota delta [ebind negb]; rw M; cbn beta iota delta [ebind]; by rw Hop.
Qed.

(** ** What a TensorProto means *)

(** A TensorProto means a semantic value when it is sized and reads as it. *)
Definition vrel (t : TensorProto) (v : {x : Elem & T (denote x)}) : Prop :=
  exists Hs : tensorProtoSized t, tensorProto_elem t Hs = v.

(** A TensorProto that means v is an evaluator tensor a whose [interp] is v. *)
Lemma vrelP t v : vrel t v ->
  exists x (a : sized_t (denote x)),
    v = existT _ x (interp a) /\
    [/\ tensor_dtype t = Some (sval x), typed_field t = Success (tdata (val a))
      & dims_of t = tdims (val a)].
Proof. by case=> Hs <-; have [x [a [? ? ? ->]]] := proto_sized _ Hs; exists x, a. Qed.

Lemma vrel_to_tensor (x : Elem) (a : sized_t (denote x)) :
  vrel (to_tensor (tdims (val a)) (tdata (val a))) (existT _ x (interp a)).
Proof. exact: to_tensor_sized. Qed.

(** ** Relu, by [relu_morph] *)

Lemma relu_correct t v : vrel t v ->
  exists t', op_relu.relu t = Success t' /\
             vrel t' (existT _ (projT1 v) (interp_relu (projT2 v))).
Proof.
case/vrelP => x [a [-> [Dt Tf Dm]]] /=.
set ys := well_sized_relu_op [tuple a].
have Eop : Success (relu_op (denote x) (map_tuple val [tuple a])) = Success (map_tuple val ys).
  by congr Success; apply: eq_from_tnth => i; rw (ord1 i) /ys !tnth_map tnth0.
have A : apply_op (fun R ts => Success (relu_op R ts)) [tuple t] =
          Success (map_tuple (fun y => to_tensor (tdims y) (tdata y)) (map_tuple val ys)).
  by apply: (apply_opE _ x _ [tuple a]) Eop => i; rw (ord1 i) !tnth0.
set y := thead (map_tuple val ys).
exists (to_tensor (tdims y) (tdata y)); split; first by rw /op_relu.relu A.
have -> : interp_relu (interp a) = interp (thead ys).
  have := congr1 (fun ts => tnth ts ord0) (relu_morph [tuple a]).
  by rw /interp_t /wrapped_interp_relu !tnth_map !tnth0 => ->.
by rw /y /thead tnth_map; exact: vrel_to_tensor.
Qed.

(** ** Gemm, by [gemm2_morph] and [gemm3_morph] *)

Lemma cast_elem_id (x : Elem) (E : x = x) (v : M2 (denote x)) : cast_elem E v = v.
Proof. by rw (eq_irrelevance E erefl); case: v => ? [? ?]. Qed.

(** alpha and beta as the evaluator reads them. *)
Lemma of_float32_elem (x : Elem) f H :
  @of_float32 (denote x) f = Some (elem_of_float32 x f H).
Proof.
case: x H => -[] // Hx H; rw /elem_of_float32 /Z_of_float32_int //=.
- rw -[of_float32 f]/(int32_of_float32 f) /int32_of_float32; move: H; rw /=.
  by case: (Z_of_float32 f).
- rw -[of_float32 f]/(int64_of_float32 f) /int64_of_float32; move: H; rw /=.
  by case: (Z_of_float32 f).
Qed.

Lemma gemm2_correct attrs (a b : {x : Elem & T (denote x)}) (ok : gemm_values_ok a b None attrs) pa pb :
  vrel pa a -> vrel pb b ->
  exists r, gemm_two_inputs pa pb attrs = Success r /\
    vrel r (existT _ (projT1 a)
              (interp_gemm (projT1 a) (bcast2 (projT2 a) (gemm_rank_a ok))
                 (cast_elem (gemm_elem_b ok) (bcast2 (projT2 b) (gemm_rank_b ok)))
                 None attrs (gemm_int ok) (gemm_inner ok) (gemm_bcast ok))).
Proof.
case/vrelP => x [a' [Ea [Da Ta Ma]]]; case/vrelP => y [b' [Eb [Db Tb Mb]]]; subst a b.
have Exy : y = x := gemm_elem_b ok; subst y.
have Hal := of_float32_elem x (gemm_alpha attrs) (gemm_int_alpha (gemm_int ok)).
have Hbe := of_float32_elem x (gemm_beta attrs) (gemm_int_beta (gemm_int ok)).
have [ys [E I]] := gemm2_morph attrs a' b' _ _ Hal Hbe (gemm_rank_a ok) (gemm_rank_b ok) (gemm_inner ok).
have Exs : [tuple val a'; val b'] = map_tuple val [tuple a'; b'].
  by apply: eq_from_tnth => i; rw tnth_map; case: i => -[|[|//]] ?.
rw Exs in E.
have A : apply_op (@gemm_2 attrs) [tuple pa; pb] =
          Success (map_tuple (fun y => to_tensor (tdims y) (tdata y)) (map_tuple val ys)).
  by apply: (apply_opE _ x _ [tuple a'; b']) E => -[[|[|//]] ?] /=.
set y := thead ys; exists (to_tensor (tdims (val y)) (tdata (val y))); split.
  by rw /gemm_two_inputs A /= /y /thead !tnth_map.
have -> : forall Hk Hc,
    interp_gemm x (bcast2 (interp a') (gemm_rank_a ok))
      (cast_elem (gemm_elem_b ok) (bcast2 (interp b') (gemm_rank_b ok))) None attrs (gemm_int ok) Hk Hc
    = interp y.
  rw cast_elem_id => Hk Hc; have := congr1 (fun ts => tnth ts ord0) I.
  rw /interp_t /wrapped_interp_gemm2 tnth_map tnth0 => ->; rw /interp_gemm.
  by rw (eq_irrelevance Hk (gemm_inner ok)) (bool_irrelevance Hc isT).
exact: vrel_to_tensor.
Qed.

Lemma gemm3_correct attrs (a b c : {x : Elem & T (denote x)}) (ok : gemm_values_ok a b (Some c) attrs) pa pb pc :
  vrel pa a -> vrel pb b -> vrel pc c ->
  exists r, gemm pa pb pc attrs = Success r /\
    vrel r (existT _ (projT1 a)
              (interp_gemm (projT1 a) (bcast2 (projT2 a) (gemm_rank_a ok))
                 (cast_elem (gemm_elem_b ok) (bcast2 (projT2 b) (gemm_rank_b ok)))
                 (Some (cast_elem (proj1 (gemm_c ok)) (bcast2 (projT2 c) (proj2 (gemm_c ok)))))
                 attrs (gemm_int ok) (gemm_inner ok) (gemm_bcast ok))).
Proof.
case/vrelP => x [a' [Ea [Da Ta Ma]]]; case/vrelP => y [b' [Eb [Db Tb Mb]]].
case/vrelP => z [c' [Ec [Dc Tc Mc]]]; subst a b c.
have Exy : y = x := gemm_elem_b ok; subst y.
have Exz : z = x := proj1 (gemm_c ok); subst z.
have Hal := of_float32_elem x (gemm_alpha attrs) (gemm_int_alpha (gemm_int ok)).
have Hbe := of_float32_elem x (gemm_beta attrs) (gemm_int_beta (gemm_int ok)).
have [ys [E I]] := gemm3_morph attrs a' b' c' _ _ Hal Hbe (gemm_rank_a ok) (gemm_rank_b ok)
                     (proj2 (gemm_c ok)) (gemm_inner ok) (gemm_bcast ok).
have Exs : [tuple val a'; val b'; val c'] = map_tuple val [tuple a'; b'; c'].
  by apply: eq_from_tnth => i; rw tnth_map; case: i => -[|[|[|//]]] ?.
rw Exs in E.
have A : apply_op (@gemm_3 attrs) [tuple pa; pb; pc] =
          Success (map_tuple (fun y => to_tensor (tdims y) (tdata y)) (map_tuple val ys)).
  by apply: (apply_opE _ x _ [tuple a'; b'; c']) E => -[[|[|[|//]]] ?] /=.
set y := thead ys; exists (to_tensor (tdims (val y)) (tdata (val y))); split.
  by rw /gemm A /= /y /thead !tnth_map.
have -> : forall Hk Hc,
    interp_gemm x (bcast2 (interp a') (gemm_rank_a ok))
      (cast_elem (gemm_elem_b ok) (bcast2 (interp b') (gemm_rank_b ok)))
      (Some (cast_elem (proj1 (gemm_c ok)) (bcast2 (interp c') (proj2 (gemm_c ok)))))
      attrs (gemm_int ok) Hk Hc
    = interp y.
  rw !cast_elem_id => Hk Hc; have := congr1 (fun ts => tnth ts ord0) I.
  rw /interp_t /wrapped_interp_gemm3 tnth_map tnth0 => ->; rw /interp_gemm.
  by rw (eq_irrelevance Hk (gemm_inner ok)) (bool_irrelevance Hc (gemm_bcast ok)).
exact: vrel_to_tensor.
Qed.
