(** * Entries of the semantic matrix constructions

[mx_is M F] says that the matrix [M] has entry [F i j] at [(i, j)], with [F]
a function on nat indices, so that matrices of different (dependent) dims
can be compared entry by entry.  Each construction used by the semantics of
matrix operators has one lemma saying how it transforms [F]:
- [fget_tensor_of_mx]: the output, read with [fget];
- [mx_is_le2], [mx_is_bcast2]: an input of rank at most 2, from [fget];
- [mx_is_trans], [mx_is_cast], [mx_is_bcast_mx], [mx_is_map2]: the
  transformations in between;
- [big_ord_foldr]: a [\big] sum as the [foldr] the evaluator computes. *)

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
From ONNXFormalization.VNNLIB.ONNX Require Import equivalence pointwise.
Import Order.TTheory.
Import Order.DefaultSeqProdOrder.
Import Order.DefaultProdOrder.
Open Scope order_scope.
Import EqNotations.
Open Scope quotient_scope.
Local Open Scope nat_scope.

Definition mx_is {R m n} (M : 'M[R]_(m, n)) (F : nat -> nat -> R) : Prop :=
  forall (i : 'I_m) (j : 'I_n), M i j = F i j.

(** ** Row-major index arithmetic of mathcomp tensors

[tensormx_index] ranks a pair in the enumeration of a product type, which
lists the first component in the outer loop: it is row-major. *)

Lemma val_enum_rank (T : finType) (x : T) : nat_of_ord (enum_rank x) = seq.index x (fintype.enum T).
Proof.
rw -[in RHS](nth_enum_rank x x) index_uniq ?enum_uniq //.
by rw -cardE ltn_ord.
Qed.

Lemma index_enum_ord a (i : 'I_a) : seq.index i (fintype.enum 'I_a) = i.
Proof. by rw -val_enum_rank enum_rank_ord. Qed.

Lemma index_allpairs {T1 T2 : eqType} (s1 : seq T1) (s2 : seq T2) x1 x2 :
  x1 \in s1 -> x2 \in s2 ->
  seq.index (x1, x2) [seq (y1, y2) | y1 <- s1, y2 <- s2]
  = seq.index x1 s1 * size s2 + seq.index x2 s2.
Proof.
have inj z : injective (@pair T1 T2 z) := @can_inj _ _ (pair z) snd (fun _ => erefl).
move=> + in2; elim: s1 => // y s1 IH; rw inE /= index_cat.
case: (y =P x1) => [-> _ | ne].
  by rw /= ?eqxx ?mul0n ?add0n (mem_map (inj x1)) in2 (index_map (inj x1)).
move=> /orP [/eqP E|in1]; first by case: ne.
have ne1 : (y == x1) = false by apply/eqP.
have ne2 : (x1 == y) = false by apply/eqP => E; exact: ne (esym E).
rw /= ?ne1 ?ne2.
have -> : (x1, x2) \in [seq (y, y2) | y2 <- s2] = false.
  by apply/mapP => -[z _ [E _]]; exact: ne (esym E).
by rw IH // size_map mulSn addnA.
Qed.

Lemma enum_rank_pairE a b (i : 'I_a) (j : 'I_b) : nat_of_ord (enum_rank (i, j)) = i * b + j.
Proof.
rw val_enum_rank enumT unlock /= /prod_enum.
by rw index_allpairs ?mem_enum // !index_enum_ord size_enum_ord.
Qed.
Lemma tensormx_indexE (u : {posnum nat}) k (u_ : k.-tuple {posnum nat})
  (i : 'I_u%:num) (j : 'I_(\prod_(l < k) (u_ l)%:num)) :
  nat_of_ord (@tensormx_index u k u_ (i, j)) = i * \prod_(l < k) (u_ l)%:num + j.
Proof. by rw /tensormx_index /= enum_rank_pairE. Qed.

Lemma prod_tuple1 (m : {posnum nat}) : \prod_(l < 1) ([tuple m] l)%:num = m%:num.
Proof. by rw big_ord1 ffunE. Qed.

Lemma prod_tuple0 : \prod_(l < 0) (([tuple] : 0.-tuple {posnum nat}) l)%:num = 1.
Proof. by rw big_ord0. Qed.

Lemma enum_ord2 : fintype.enum 'I_2 = [:: ord0; ord_max].
Proof. by apply: (inj_map val_inj); rw val_enum_ord. Qed.

Lemma enum_ord1 : fintype.enum 'I_1 = [:: ord0].
Proof. by apply: (inj_map val_inj); rw val_enum_ord. Qed.

(** Entries of a tensor depend only on the value of the flat index. *)
Lemma val_nT_ord {R k} (us : {posnum nat} ^ k) (t : 'nT[R]_(us)) r1 r2
  (c1 c2 : 'I_(\prod_(j < 0) (([tuple] : 0.-tuple {posnum nat}) j)%:num)) :
  nat_of_ord r1 = nat_of_ord r2 -> \val t r1 c1 = \val t r2 c2.
Proof.
have c0 (c : 'I_(\prod_(j < 0) (([tuple] : 0.-tuple {posnum nat}) j)%:num)) :
    c = cast_ord prod_nil ord0.
  by apply: val_inj; case: c => m /=; rw big_ord0 ltnS leqn0 => /eqP.
by move=> /val_inj ->; rw (c0 c1) (c0 c2).
Qed.

(** Entry [r] of the data of a tensor. *)
Lemma nth_T_dataE {R k} (us : {posnum nat} ^ k) (t : 'nT[R]_(us)) x0 r
  (lt_r : r < \prod_(i < k) (us i)%:num) :
  nth x0 (T_data (existT _ k (existT _ us t))) r = \val t (Ordinal lt_r) (cast_ord prod_nil ord0).
Proof.
rw /T_data /= (nth_map (Ordinal lt_r)) ?size_enum_ord // /nT_flat.
by apply: val_nT_ord; rw nth_enum_ord.
Qed.

Lemma nth_T_data_val {R k} (us : {posnum nat} ^ k) (t : 'nT[R]_(us)) x0 r c :
  \val t r c = nth x0 (T_data (existT _ k (existT _ us t))) r.
Proof. by rw (nth_T_dataE _ _ _ _ (ltn_ord r)); apply: val_nT_ord. Qed.

Lemma val_ecast_nT {R k} (u1 u2 : {posnum nat} ^ k) (E : u1 = u2) (t : 'nT[R]_(u1)) r c :
  \val (ecast u 'nT[R]_(u) E t) r c
  = \val t (cast_ord (congr1 (fun u : {posnum nat} ^ k => \prod_(i < k) (u i)%:num) (esym E)) r) c.
Proof. by case: _ / E in r *; rw cast_ord_id. Qed.

(** ** Indices of rank 2 *)

Lemma in_bounds2P n m idx :
  in_bounds [:: n; m] idx -> exists i j, [/\ i < n, j < m & idx = [:: i; j]].
Proof.
case: idx => [|i [|j [|? ?]]] //; rw /in_bounds /= andbT => /andP [lt_i lt_j].
by exists i, j.
Qed.

Lemma flat_index_nil ds : flat_index ds [::] = 0.
Proof. by case: ds. Qed.

Lemma flat_index2 n m i j : flat_index [:: n; m] [:: i; j] = i * m + j.
Proof. by rw /= !big_cons big_nil !muln1 addn0. Qed.

(** ** The output: a matrix as a tensor of rank 2 *)

Lemma T_dims_tensor_of_mx {R} (n m : {posnum nat}) (M : 'M[R]_(n%:num, m%:num)) :
  T_dims (tensor_of_mx M) = [:: n%:num; m%:num].
Proof.
rw /T_dims /=.
have -> : fintype.enum (pred_of_simpl (pred_of_argType 'I_2)) = [:: ord0; ord_max] by exact: enum_ord2.
by rw /= !ffunE.
Qed.

(** Entry [(i, j)] of a matrix sits at [i * m + j] in the data of
    [tensor_of_mx]. *)
Lemma nth_T_data_tensor_of_mx {R} (n m : {posnum nat}) (M : 'M[R]_(n%:num, m%:num))
  x0 (i : 'I_n%:num) (j : 'I_m%:num) :
  nth x0 (T_data (tensor_of_mx M)) (i * m%:num + j) = M i j.
Proof.
set z := cast_ord prod_nil ord0.
set r := @tensormx_index n 1 [tuple m] (i, @tensormx_index m 0 [tuple] (j, z)).
have Er : nat_of_ord r = i * m%:num + j.
  rw !tensormx_indexE (_ : nat_of_ord z = 0) //.
  by rw prod_tuple1 prod_tuple0 muln1 addn0.
rw -Er /T_data nth_mktuple /nT_flat /ntensor_of_matrix /nstack /=.
by rw !mxE {Er}/r tensormx_indexK /= tensormx_indexK.
Qed.

Lemma fget_tensor_of_mx {R} (x0 : R) (n m : {posnum nat}) (M : 'M[R]_(n%:num, m%:num)) F i j :
  mx_is M F -> i < n%:num -> j < m%:num ->
  fget x0 (of_T (tensor_of_mx M)) [:: i; j] = F i j.
Proof.
move=> HM lt_i lt_j; rw /fget /= T_dims_tensor_of_mx flat_index2.
by have := nth_T_data_tensor_of_mx _ _ M x0 (Ordinal lt_i) (Ordinal lt_j); rw /= => ->; exact: HM.
Qed.

(** ** An input: a tensor of rank at most 2 read as a matrix

Entry [(i, j)] of [mx_of_tensor_le2 A] is the entry of [A] at [i, j] with
the missing leading dims dropped, as [mat_of_dims] reads it. *)

Definition gemm_idx (k i j : nat) : seq nat :=
  match k with 0 => [::] | 1 => [:: j] | _ => [:: i; j] end.

Lemma mx_is_le2 {R} (x0 : R) (A : T R) (H : projT1 A <= 2) :
  mx_is (mx_of_tensor_le2 A H) (fun i j => fget x0 (of_T A) (gemm_idx (projT1 A) i j)).
Proof.
case: A H => k [us t] /=; case: k us t => [|[|[|k]]] // us t H i j.
- rw /= /mx_of_tensor0 mxE /tensor_nil val_ecast_nT /fget.
  have lt : 0 < \prod_(l < 0) (us l)%:num by rw big_ord0.
  rw flat_index_nil.
  by rw (nth_T_dataE _ _ _ _ lt); apply: val_nT_ord.
- rw /= /mx_of_tensor1 mxE /tensor_nil /nindex /= mxE val_ecast_nT /fget.
  have Ed : fdims (of_T (existT _ 1 (existT _ us t))) = [:: (us ord0)%:num].
    rw /of_T /T_dims /=.
    by have -> : fintype.enum (pred_of_simpl (pred_of_argType 'I_1)) = [:: ord0] by exact: enum_ord1.
  rw Ed /= big_nil muln1 addn0.
  have lt : j < \prod_(l < 1) (us l)%:num by rw big_ord1.
  rw (nth_T_dataE _ _ _ _ lt); apply: val_nT_ord.
  by rw /= enum_rank_pairE (_ : nat_of_ord (cast_ord prod_nil _) = 0) // big_ord0 muln1 addn0.
- rw /= /mx_of_tensor mxE /tensor_nil /nindex /= !mxE val_ecast_nT /fget.
  have Ed : fdims (of_T (existT _ 2 (existT _ us t))) = [:: (us ord0)%:num; (us ord_max)%:num].
    rw /of_T /T_dims /=.
    by have -> : fintype.enum (pred_of_simpl (pred_of_argType 'I_2)) = [:: ord0; ord_max] by exact: enum_ord2.
  rw (nth_T_data_val _ _ x0) Ed flat_index2; congr nth.
  rw /= enum_rank_pairE /= enum_rank_pairE (_ : nat_of_ord (cast_ord prod_nil _) = 0) //.
  by rw big_ord1 big_ord0 ffunE muln1 addn0.
Qed.

Lemma mx_is_bcast2 {R} (x0 : R) (A : T R) (H : projT1 A <= 2) :
  mx_is (matrix_of_ntensor (projT2 (projT2 (bcast2 A H))))
        (fun i j => fget x0 (of_T A) (gemm_idx (projT1 A) i j)).
Proof. by move=> i j; rw ntensor_of_matrixK; exact: mx_is_le2. Qed.

(** ** Transformations of matrices *)

(** The dims and entries that the attribute transA / transB selects. *)
Definition tr_dims (t : int64) (hw : nat * nat) : nat * nat :=
  if Z_of_int64 t is 0%Z then hw else (hw.2, hw.1).

Definition tr_f {A} (t : int64) (F : nat -> nat -> A) : nat -> nat -> A :=
  if Z_of_int64 t is 0%Z then F else fun i j => F j i.

Lemma trans_shape1 t (n m : {posnum nat}) :
  (trans_shape t (n, m)).1%:num = (tr_dims t (n%:num, m%:num)).1.
Proof. by rw /trans_shape /tr_dims; case: (Z_of_int64 t). Qed.

Lemma trans_shape2 t (n m : {posnum nat}) :
  (trans_shape t (n, m)).2%:num = (tr_dims t (n%:num, m%:num)).2.
Proof. by rw /trans_shape /tr_dims; case: (Z_of_int64 t). Qed.

Lemma mx_is_trans {R} {n m : {posnum nat}} (t : int64) (M : 'M[R]_(n%:num, m%:num)) F :
  mx_is M F -> mx_is (trans_mx t M) (tr_f t F).
Proof.
move=> HM; rw /trans_mx /tr_f /trans_shape.
by case: (Z_of_int64 t) => [|p|p] i j /=; rw ?mxE; exact: HM.
Qed.

Lemma mx_is_cast {R m n m' n'} (E : (m = m') * (n = n')) (M : 'M[R]_(m, n)) F :
  mx_is M F -> mx_is (castmx E M) F.
Proof. by move=> HM i j; rw castmxE HM. Qed.

Lemma mx_is_map2 {R S U m n} (f : R -> S -> U) (A : 'M[R]_(m, n)) (B : 'M[S]_(m, n)) F G :
  mx_is A F -> mx_is B G -> mx_is (map2_mx f A B) (fun i j => f (F i j) (G i j)).
Proof. by move=> HA HB i j; rw mxE HA HB. Qed.

Lemma val_bidx_pos (m : {posnum nat}) k :
  nat_of_ord (bidx_pos m k) = if k < m%:num then k else 0.
Proof.
suff H : forall b (e : (k < m%:num) = b),
    nat_of_ord (match b as b0 return (k < m%:num) = b0 -> 'I_m%:num with
                | true => fun E => Ordinal E
                | false => fun _ => Ordinal (posnat_gt0 m)
                end e) = if b then k else 0.
  exact: H.
by move=> [] e.
Qed.

(** C broadcast to n by p (each dim of C is 1 or the target dim): along a
    dim of size 1 every index reads index 0, so that row or column is
    copied, and [[x]] becomes the n by p matrix of x. *)
Lemma mx_is_bcast_mx {R} {h w : {posnum nat}} {n p : nat} (C : 'M[R]_(h%:num, w%:num))
  (H : bcast_ok h%:num w%:num n p) F :
  mx_is C F ->
  mx_is (@bcast_mx R h w n p C H)
        (fun i j => F (if h%:num == 1 then 0 else i) (if w%:num == 1 then 0 else j)).
Proof.
move=> HC i j; rw mxE HC !val_bidx_pos.
move: H; rw /bcast_ok => /andP [Hh Hw]; congr F.
- case: (h%:num =P 1) => [-> | ne]; first by case: (nat_of_ord i).
  by move: Hh; rw (introF eqP ne) /= => /eqP ->; rw ltn_ord.
- case: (w%:num =P 1) => [-> | ne]; first by case: (nat_of_ord j).
  by move: Hw; rw (introF eqP ne) /= => /eqP ->; rw ltn_ord.
Qed.

(** ** Sums *)

(** A [\big] sum over ordinals is the [foldr] over [iota] that the
    evaluator computes, in the same order. *)
Lemma big_ord_foldr {A} (op : A -> A -> A) (idx : A) n (F : 'I_n -> A) (G : nat -> A) :
  (forall j : 'I_n, F j = G j) ->
  \big[op/idx]_(j < n) F j = foldr (fun l acc => op (G l) acc) idx (iota 0 n).
Proof.
have big_nat (H : nat -> A) :
    \big[op/idx]_(j < n) H j = foldr (fun l acc => op (H l) acc) idx (iota 0 n).
  rw -(big_mkord xpredT H) /index_iota subn0.
  by elim: (iota 0 n) => [|x s IH]; rw ?big_nil ?big_cons ?IH.
move=> FG; rw -big_nat; apply: eq_bigr => j _; exact: FG.
Qed.

(** ** Example: an entry of the semantics of Gemm with two inputs *)

Lemma fget_interp_gemm2 {R : validOpType} (x0 : R) (A B : M2 R) alpha beta tA tB Hk FA FB i j :
  mx_is (matrix_of_ntensor (projT2 (projT2 A))) FA ->
  mx_is (matrix_of_ntensor (projT2 (projT2 B))) FB ->
  i < (trans_shape tA (projT1 A, projT1 (projT2 A))).1%:num ->
  j < (trans_shape tB (projT1 B, projT1 (projT2 B))).2%:num ->
  fget x0 (of_T (interp_gemm_gen A B None alpha beta tA tB Hk isT)) [:: i; j] =
  add (foldr (fun l acc => add (mul (mul alpha (tr_f tA FA i l)) (tr_f tB FB l j)) acc) zero
             (iota 0 (trans_shape tA (projT1 A, projT1 (projT2 A))).2%:num))
      (mul beta zero).
Proof.
move=> HA HB lt_i lt_j; rw /interp_gemm_gen.
set K := (trans_shape tA _).2%:num.
pose G i j := add (foldr (fun l acc => add (mul (mul alpha (tr_f tA FA i l)) (tr_f tB FB l j)) acc)
                     zero (iota 0 K)) (mul beta zero).
apply: (@fget_tensor_of_mx _ x0 _ _ _ G _ _ _ lt_i lt_j) => i' j'.
rw /gemm_2_inputs mxE /G; congr add; apply: big_ord_foldr => l.
by rw (mx_is_trans _ _ _ HA) (mx_is_cast _ _ _ (mx_is_trans _ _ _ HB)).
Qed.
