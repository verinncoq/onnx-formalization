(** * Gemm: the evaluator against its semantics

[gemm2_morph]: for inputs on which the semantics is defined, the evaluator's
Gemm with two inputs succeeds, and its output means the semantic output.
The proof is [op_morph]: the output dims agree, and each entry is computed
on both sides by the entry lemmas of [matrix_pointwise] (semantics) and
[eval_matrix_pointwise] (evaluator) from the same input entries. *)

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
From ONNXFormalization.VNNLIB.ONNX Require Import equivalence pointwise matrix_pointwise eval_matrix_pointwise.
From ONNXFormalization.ONNXEvaluator Require Import matrices op_gemm.
Import Order.TTheory.
Import Order.DefaultSeqProdOrder.
Import Order.DefaultProdOrder.
Open Scope order_scope.
Import EqNotations.
Open Scope quotient_scope.
Local Open Scope nat_scope.

(** ** Dims fit in an int64 *)

Lemma mat_of_dims_le_max (ds : seq int64) h w :
  size ds <= 2 -> mat_of_dims (map int64_to_dim ds) = (h, w) ->
  (Z.of_nat h <= int64_max)%Z /\ (Z.of_nat w <= int64_max)%Z.
Proof.
have one : (Z.of_nat 1 <= int64_max)%Z by rw int64_max_val /=; lia.
by case: ds => [|a [|b [|? ?]]] //= _ [<- <-]; split => //; exact: int64_to_dim_le_max.
Qed.

Lemma tr_dims_le_max t h w :
  (Z.of_nat h <= int64_max)%Z -> (Z.of_nat w <= int64_max)%Z ->
  (Z.of_nat (tr_dims t (h, w)).1 <= int64_max)%Z /\ (Z.of_nat (tr_dims t (h, w)).2 <= int64_max)%Z.
Proof. by rw /tr_dims; case: (Z_of_int64 t). Qed.

(** ** The evaluator's Gemm *)

Lemma gemm_2E {R : validType} attribs (ts : 2.-tuple (apply_op.tensor R)) :
  gemm_2 attribs ts =
  match of_float32 (gemm_alpha attribs), of_float32 (gemm_beta attribs) with
  | Some alpha', Some beta' =>
      match matrix_of_tensor [tnth ts 0], matrix_of_tensor [tnth ts 1] with
      | Success ma, Success mb =>
          ebind (mgemm ma mb [:: [:: zero]] alpha' beta'
                   (gemm_transA attribs) (gemm_transB attribs) [::])
                (fun mat => Success [tuple tensor_of_matrix mat])
      | _, _ => Error "Gemm: Could not convert tensors intro matrices."
      end
  | _, _ => Error "Could not convert attributes into valid type."
  end.
Proof.
rw /gemm_2 /gemm_alpha /gemm_beta /gemm_transA /gemm_transB.
by case: (get_gemm_attributes attribs) => [[[? ?] ?] ?].
Qed.

(** [mgemm] with a scalar C, as [gemm_2] calls it. *)
Lemma mgemm_scalarE {R : validType} hA wA hB wB (FA FB : nat -> nat -> R) c alpha beta tA tB dims :
  0 < hA -> 0 < wA -> 0 < hB -> 0 < wB ->
  (tr_dims tB (hB, wB)).1 = (tr_dims tA (hA, wA)).2 ->
  mgemm (lmx hA wA FA) (lmx hB wB FB) [:: [:: c]] alpha beta tA tB dims
  = Success (lmx (tr_dims tA (hA, wA)).1 (tr_dims tB (hB, wB)).2 (fun i j =>
      add (foldr (fun l acc => add (mul (mul alpha (tr_f tA FA i l)) (tr_f tB FB l j)) acc)
                 zero (iota 0 (tr_dims tA (hA, wA)).2))
          (mul beta c))).
Proof.
move=> hA0 wA0 hB0 wB0 Ek.
have [nA0 kA0] := tr_dims_pos tA _ _ hA0 wA0.
have [kB0 pB0] := tr_dims_pos tB _ _ hB0 wB0.
rw /mgemm (trans_lmxE _ _ _ _ hA0 wA0) (trans_lmxE _ _ _ _ hB0 wB0) scale_matrixE Ek.
rw matrix_multiplicationE //= shape_lmx //= !List_repeatE.
have -> : [seq [seq c | _ <- iota 0 (tr_dims tB (hB, wB)).2] | _ <- iota 0 (tr_dims tA (hA, wA)).1]
          = lmx (tr_dims tA (hA, wA)).1 (tr_dims tB (hB, wB)).2 (fun _ _ => c) by [].
by rw scale_matrixE matrix_additionE.
Qed.

(** ** Gemm with two inputs *)

Lemma gemm2_morph {R : validOpType} attribs (a b : sized_t R) (alpha beta : R)
  (Halpha : of_float32 (gemm_alpha attribs) = Some alpha)
  (Hbeta : of_float32 (gemm_beta attribs) = Some beta)
  (Ha : projT1 (interp a) <= 2) (Hb : projT1 (interp b) <= 2) Hk :
  exists ys : 1.-tuple (sized_t R),
    gemm_2 attribs [tuple val a; val b] = Success (map_tuple val ys) /\
    interp_t ys = wrapped_interp_gemm2 alpha beta (gemm_transA attribs) (gemm_transB attribs)
                    [tuple bcast2 (interp a) Ha; bcast2 (interp b) Hb] Hk.
Proof.
set tA := gemm_transA attribs; set tB := gemm_transB attribs.
(* The inputs, read on both sides as matrices with entries FA and FB. *)
pose FA i j := fget zero (of_T (interp a)) (gemm_idx (projT1 (interp a)) i j).
pose FB i j := fget zero (of_T (interp b)) (gemm_idx (projT1 (interp b)) i j).
case EA: (mat_of_dims (map int64_to_dim (tdims (val a)))) => [hA wA].
case EB: (mat_of_dims (map int64_to_dim (tdims (val b)))) => [hB wB].
have SA := gemm_shape_interp a Ha; rw EA in SA.
have SB := gemm_shape_interp b Hb; rw EB in SB.
have [hA0 wA0] : 0 < hA /\ 0 < wA by case: SA => <- <-; split; exact: posnat_gt0.
have [hB0 wB0] : 0 < hB /\ 0 < wB by case: SB => <- <-; split; exact: posnat_gt0.
have [bhA bwA] := mat_of_dims_le_max _ _ _ Ha EA.
have [bhB bwB] := mat_of_dims_le_max _ _ _ Hb EB.
have MA : matrix_of_tensor (val a) = Success (lmx hA wA FA).
  rw (matrix_of_tensorE zero) ?(valP a) // EA /=; congr Success.
  by apply: eq_lmx => i j _ _; rw /FA fget_interp.
have MB : matrix_of_tensor (val b) = Success (lmx hB wB FB).
  rw (matrix_of_tensorE zero) ?(valP b) // EB /=; congr Success.
  by apply: eq_lmx => i j _ _; rw /FB fget_interp.
have Ek : (tr_dims tB (hB, wB)).1 = (tr_dims tA (hA, wA)).2.
  by rw -SA -SB -trans_shape1 -trans_shape2; exact: Hk.
(* The output, computed by the evaluator. *)
set n := (tr_dims tA (hA, wA)).1; set k := (tr_dims tA (hA, wA)).2; set p := (tr_dims tB (hB, wB)).2.
pose G i j := add (foldr (fun l acc => add (mul (mul alpha (tr_f tA FA i l)) (tr_f tB FB l j)) acc)
                         zero (iota 0 k)) (mul beta zero).
have [n0 _] := tr_dims_pos tA _ _ hA0 wA0; have [_ p0] := tr_dims_pos tB _ _ hB0 wB0.
have [bn _] := tr_dims_le_max tA _ _ bhA bwA; have [_ bp] := tr_dims_le_max tB _ _ bhB bwB.
have gE : gemm_2 attribs [tuple val a; val b] = Success [tuple tensor_of_matrix (lmx n p G)].
  by rw gemm_2E Halpha Hbeta /= MA MB /= mgemm_scalarE.
(* Compare with the semantics, pointwise. *)
have Exs : [tuple val a; val b] = map_tuple val [tuple a; b].
  by apply: eq_from_tnth => i; rw tnth_map; case: i => -[|[|//]] ?.
rw Exs; rw Exs in gE.
apply: (op_morph zero (fun ts => gemm_2 attribs ts)
          (fun _ => wrapped_interp_gemm2 alpha beta tA tB
                      [tuple bcast2 (interp a) Ha; bcast2 (interp b) Hb] Hk)
          [tuple a; b] _ gE) => o; rw (ord1 o) /=.
- by rw tnth0; exact: tensor_of_matrix_sized.
- rw shape_lmx // /= (int64_to_dim_of_nat _ bn) (int64_to_dim_of_nat _ bp).
  by rw /wrapped_interp_gemm2 tnth0 /interp_gemm_gen T_dims_tensor_of_mx trans_shape1 trans_shape2 SA SB.
move=> idx; rw /wrapped_interp_gemm2 tnth0.
have ->: T_dims (interp_gemm_gen [tnth [tuple bcast2 (interp a) Ha; bcast2 (interp b) Hb] 0]
                   [tnth [tuple bcast2 (interp a) Ha; bcast2 (interp b) Hb] 1] None
                   alpha beta tA tB Hk isT) = [:: n; p].
  by rw /interp_gemm_gen T_dims_tensor_of_mx trans_shape1 trans_shape2 SA SB.
case/in_bounds2P => i [j [lt_i lt_j ->]].
rw tnth0 fget_tensor_of_matrix //.
rw (fget_interp_gemm2 zero _ _ _ _ _ _ _ FA FB i j (mx_is_bcast2 zero _ Ha) (mx_is_bcast2 zero _ Hb)).
- by rw trans_shape1 SA.
- by rw trans_shape2 SB.
by rw /G trans_shape2 SA.
Qed.

(** ** Gemm with three inputs *)

Lemma gemm_3E {R : validType} attribs (ts : 3.-tuple (apply_op.tensor R)) :
  gemm_3 attribs ts =
  match of_float32 (gemm_alpha attribs), of_float32 (gemm_beta attribs) with
  | Some alpha', Some beta' =>
      match matrix_of_tensor [tnth ts 0], matrix_of_tensor [tnth ts 1], matrix_of_tensor [tnth ts 2] with
      | Success ma, Success mb, Success mc =>
          ebind (convert_dims (tdims [tnth ts 2])) (fun C_dims =>
          ebind (mgemm ma mb mc alpha' beta' (gemm_transA attribs) (gemm_transB attribs)
                       [:: fst C_dims; snd C_dims])
                (fun mat => Success [tuple tensor_of_matrix mat]))
      | _, _, _ => Error "Gemm: Could not convert tensors intro matrices."
      end
  | _, _ => Error "Could not convert attributes into valid type."
  end.
Proof.
rw /gemm_3 /gemm_alpha /gemm_beta /gemm_transA /gemm_transB.
by case: (get_gemm_attributes attribs) => [[[? ?] ?] ?].
Qed.

(** An entry of the semantics of Gemm with three inputs, as [fget_interp_gemm2]. *)
Lemma fget_interp_gemm3 {R : validOpType} (x0 : R) (A B C : M2 R) alpha beta tA tB Hk Hc
  FA FB FC i j :
  mx_is (matrix_of_ntensor (projT2 (projT2 A))) FA ->
  mx_is (matrix_of_ntensor (projT2 (projT2 B))) FB ->
  mx_is (matrix_of_ntensor (projT2 (projT2 C))) FC ->
  i < (trans_shape tA (projT1 A, projT1 (projT2 A))).1%:num ->
  j < (trans_shape tB (projT1 B, projT1 (projT2 B))).2%:num ->
  fget x0 (of_T (interp_gemm_gen A B (Some C) alpha beta tA tB Hk Hc)) [:: i; j] =
  add (foldr (fun l acc => add (mul (mul alpha (tr_f tA FA i l)) (tr_f tB FB l j)) acc) zero
             (iota 0 (trans_shape tA (projT1 A, projT1 (projT2 A))).2%:num))
      (mul beta (FC (if (projT1 C)%:num == 1 then 0 else i)
                    (if (projT1 (projT2 C))%:num == 1 then 0 else j))).
Proof.
move=> HA HB HC lt_i lt_j; rw /interp_gemm_gen.
set K := (trans_shape tA _).2%:num.
pose G i j := add (foldr (fun l acc => add (mul (mul alpha (tr_f tA FA i l)) (tr_f tB FB l j)) acc)
                     zero (iota 0 K))
                  (mul beta (FC (if (projT1 C)%:num == 1 then 0 else i)
                                (if (projT1 (projT2 C))%:num == 1 then 0 else j))).
apply: (@fget_tensor_of_mx _ x0 _ _ _ G _ _ _ lt_i lt_j) => i' j'.
rw /gemm_3_inputs mxE (mx_is_bcast_mx _ _ _ HC) mxE /G; congr add; apply: big_ord_foldr => l.
by rw (mx_is_trans _ _ _ HA) (mx_is_cast _ _ _ (mx_is_trans _ _ _ HB)).
Qed.

Lemma gemm3_morph {R : validOpType} attribs (a b c : sized_t R) (alpha beta : R)
  (Halpha : of_float32 (gemm_alpha attribs) = Some alpha)
  (Hbeta : of_float32 (gemm_beta attribs) = Some beta)
  (Ha : projT1 (interp a) <= 2) (Hb : projT1 (interp b) <= 2) (Hc' : projT1 (interp c) <= 2)
  Hk Hc :
  exists ys : 1.-tuple (sized_t R),
    gemm_3 attribs [tuple val a; val b; val c] = Success (map_tuple val ys) /\
    interp_t ys = wrapped_interp_gemm3 alpha beta (gemm_transA attribs) (gemm_transB attribs)
                    [tuple bcast2 (interp a) Ha; bcast2 (interp b) Hb; bcast2 (interp c) Hc'] Hk Hc.
Proof.
set tA := gemm_transA attribs; set tB := gemm_transB attribs.
(* The inputs, read on both sides as matrices with entries FA, FB and FC. *)
pose FA i j := fget zero (of_T (interp a)) (gemm_idx (projT1 (interp a)) i j).
pose FB i j := fget zero (of_T (interp b)) (gemm_idx (projT1 (interp b)) i j).
pose FC i j := fget zero (of_T (interp c)) (gemm_idx (projT1 (interp c)) i j).
case EA: (mat_of_dims (map int64_to_dim (tdims (val a)))) => [hA wA].
case EB: (mat_of_dims (map int64_to_dim (tdims (val b)))) => [hB wB].
case EC: (mat_of_dims (map int64_to_dim (tdims (val c)))) => [hC wC].
have SA := gemm_shape_interp a Ha; rw EA in SA.
have SB := gemm_shape_interp b Hb; rw EB in SB.
have SC := gemm_shape_interp c Hc'; rw EC in SC.
have [hA0 wA0] : 0 < hA /\ 0 < wA by case: SA => <- <-; split; exact: posnat_gt0.
have [hB0 wB0] : 0 < hB /\ 0 < wB by case: SB => <- <-; split; exact: posnat_gt0.
have [hC0 wC0] : 0 < hC /\ 0 < wC by case: SC => <- <-; split; exact: posnat_gt0.
have [bhA bwA] := mat_of_dims_le_max _ _ _ Ha EA.
have [bhB bwB] := mat_of_dims_le_max _ _ _ Hb EB.
have MA : matrix_of_tensor (val a) = Success (lmx hA wA FA).
  rw (matrix_of_tensorE zero) ?(valP a) // EA /=; congr Success.
  by apply: eq_lmx => i j _ _; rw /FA fget_interp.
have MB : matrix_of_tensor (val b) = Success (lmx hB wB FB).
  rw (matrix_of_tensorE zero) ?(valP b) // EB /=; congr Success.
  by apply: eq_lmx => i j _ _; rw /FB fget_interp.
have MC : matrix_of_tensor (val c) = Success (lmx hC wC FC).
  rw (matrix_of_tensorE zero) ?(valP c) // EC /=; congr Success.
  by apply: eq_lmx => i j _ _; rw /FC fget_interp.
have CD : convert_dims (tdims (val c)) = Success (hC, wC).
  rw convert_dims_mat ?mat_dims_map ?EC //.
  exact: (dims_correct_sized_rank _ (andP (valP c)).1 Hc').
have Ek : (tr_dims tB (hB, wB)).1 = (tr_dims tA (hA, wA)).2.
  by rw -SA -SB -trans_shape1 -trans_shape2; exact: Hk.
have Hbc : bcast_ok hC wC (tr_dims tA (hA, wA)).1 (tr_dims tB (hB, wB)).2.
  by case: SC => <- <-; rw -SA -SB -trans_shape1 -trans_shape2; exact: Hc.
(* The output, computed by the evaluator. *)
set n := (tr_dims tA (hA, wA)).1; set k := (tr_dims tA (hA, wA)).2; set p := (tr_dims tB (hB, wB)).2.
pose G i j := add (foldr (fun l acc => add (mul (mul alpha (tr_f tA FA i l)) (tr_f tB FB l j)) acc)
                         zero (iota 0 k))
                  (mul beta (FC (if hC == 1 then 0 else i) (if wC == 1 then 0 else j))).
have [n0 _] := tr_dims_pos tA _ _ hA0 wA0; have [_ p0] := tr_dims_pos tB _ _ hB0 wB0.
have [bn _] := tr_dims_le_max tA _ _ bhA bwA; have [_ bp] := tr_dims_le_max tB _ _ bhB bwB.
have gE : gemm_3 attribs [tuple val a; val b; val c] = Success [tuple tensor_of_matrix (lmx n p G)].
  by rw gemm_3E Halpha Hbeta /= MA MB MC /= CD /= mgemm_lmxE.
(* Compare with the semantics, pointwise. *)
have Exs : [tuple val a; val b; val c] = map_tuple val [tuple a; b; c].
  by apply: eq_from_tnth => i; rw tnth_map; case: i => -[|[|[|//]]] ?.
rw Exs; rw Exs in gE.
apply: (op_morph zero (fun ts => gemm_3 attribs ts)
          (fun _ => wrapped_interp_gemm3 alpha beta tA tB
                      [tuple bcast2 (interp a) Ha; bcast2 (interp b) Hb; bcast2 (interp c) Hc'] Hk Hc)
          [tuple a; b; c] _ gE) => o; rw (ord1 o) /=.
- by rw tnth0; exact: tensor_of_matrix_sized.
- rw shape_lmx // /= (int64_to_dim_of_nat _ bn) (int64_to_dim_of_nat _ bp).
  by rw /wrapped_interp_gemm3 tnth0 /interp_gemm_gen T_dims_tensor_of_mx trans_shape1 trans_shape2 SA SB.
move=> idx; rw /wrapped_interp_gemm3 tnth0.
have -> : T_dims (interp_gemm_gen
                    [tnth [tuple bcast2 (interp a) Ha; bcast2 (interp b) Hb; bcast2 (interp c) Hc'] 0]
                    [tnth [tuple bcast2 (interp a) Ha; bcast2 (interp b) Hb; bcast2 (interp c) Hc'] 1]
                    (Some [tnth [tuple bcast2 (interp a) Ha; bcast2 (interp b) Hb; bcast2 (interp c) Hc'] 2])
                    alpha beta tA tB Hk Hc) = [:: n; p].
  by rw /interp_gemm_gen T_dims_tensor_of_mx trans_shape1 trans_shape2 SA SB.
case/in_bounds2P => i [j [lt_i lt_j ->]].
rw tnth0 fget_tensor_of_matrix //.
rw (fget_interp_gemm3 zero _ _ _ _ _ _ _ _ _ FA FB FC i j
      (mx_is_bcast2 zero _ Ha) (mx_is_bcast2 zero _ Hb) (mx_is_bcast2 zero _ Hc')).
- by rw trans_shape1 SA.
- by rw trans_shape2 SB.
by case: SC => hCE wCE; rw /G trans_shape2 SA /= hCE wCE.
Qed.
