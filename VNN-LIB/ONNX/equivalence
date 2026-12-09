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
From ONNXFormalization.VNNLIB.ONNX Require Import inst_syntax inst_sem.
From ONNXFormalization.ONNXEvaluator Require Import onnx_evaluator op_comp op_add op_matmul op_neg apply_op.
Import Order.TTheory.
Import Order.DefaultSeqProdOrder.
Import Order.DefaultProdOrder.
Open Scope order_scope.
Import EqNotations.
Open Scope quotient_scope.

Definition pos_dims {R} (x : tensor R) := all (fun x : int64 => (0 < int64_to_dim x)%nat) (tdims x).
Definition dims_match {R} (x : tensor R) := size (tdata x) == dims_prod (tdims x).
Definition well_sized {R} (t : tensor R) := (pos_dims t) && (dims_match t).

Record sized_t {R} := Sized {tval : tensor R; _ : well_sized tval}.
Arguments sized_t : clear implicits.

HB.instance Definition _ {R} := [isSub for (@tval R)].

Lemma well_sized_map {R S} (f : R -> S) (t : tensor R) :
  well_sized t -> well_sized (map_t f t).
Proof. by case: t => ds d; rw /well_sized /pos_dims /dims_match /= size_map. Qed.

Definition interp_dims (dims : seq int64) : {posnum nat} ^ (size dims) :=
  [ffun i => dim_pos (int64_to_dim (tnth (in_tuple dims) i))].

Lemma interp_dims_prod (dims : seq int64) (n : nat) :
  all (fun x : int64 => (0 < int64_to_dim x)%nat) dims -> n == dims_prod dims ->
  (\prod_(i < size dims) (interp_dims dims i)%:num)%R = n.
Proof.
move=> pos /eqP ->; rw dims_prodE [RHS]big_tnth.
have /all_tnthP pos' : all (fun x : int64 => (0 < int64_to_dim x)%nat) (in_tuple dims) := pos.
by apply: eq_bigr => i _; rw ffunE; exact/dimc_id/pos'.
Qed.


Definition interp_tensor {R : Type} (x : tensor R)
  (pos : all (fun x : int64 => (0 < int64_to_dim x)%nat) (tdims x))
  (sz : size (tdata x) == dims_prod (tdims x)) : T R.
Proof.
exists (size (tdims x)), (interp_dims (tdims x)).
exact: tensor_of_seq (tdata x) (interp_dims_prod _ _ pos sz).
Defined.

Definition interp {R} (t : sized_t R) : T R :=
  interp_tensor (val t) (andP (valP t)).1 (andP (valP t)).2.

Definition interp_t {k : nat} {R : validOpType}
  : k.-tuple (sized_t R) -> k.-tuple (T R)
  := map_tuple interp.

Record ft (R : Type) := FT { fdims : seq nat; fdata : seq R }.

Arguments fdims {R} f.
Arguments fdata {R} f.
Arguments FT {R} fdims fdata.

Definition ft_wf {R} (t : ft R) : bool :=
  all (fun d => 0 < d)%nat (fdims t) &&
    (size (fdata t) == \prod_(d <- fdims t) d)%nat.

Definition of_sized {R} (t : sized_t R) : ft R :=
  FT (map int64_to_dim (tdims (val t))) (tdata (val t)).

Definition T_dims {R} (t : T R) : seq nat := map val (projT1 (projT2 t)).

Definition nT_flat {R k} {us : {posnum nat} ^ k} (t : 'nT[R]_(us))
  (i : 'I_(\prod_(i < k) (us i)%:posnum)) : R :=
  val t i (cast_ord prod_nil ord0).

Definition T_data {R} (t : T R) : seq R :=
  mktuple (nT_flat (projT2 (projT2 t))).

Definition of_T {R} (t : T R) : ft R := FT (T_dims t) (T_data t).

Lemma map_tnth_cast {A n} (s : seq A) (E : n = size s) :
  [seq tnth (in_tuple s) (cast_ord E i) | i <- fintype.enum 'I_n] = s.
Proof.
subst n; rw -[RHS](map_tnth_enum (in_tuple s)); apply: eq_map => i.
by rw cast_ord_id.
Qed.

Lemma T_data_interp {R} (t : sized_t R) : T_data (interp t) = tdata (val t).
Proof.
rw /T_data /interp /interp_tensor /=.
set E := interp_dims_prod _ _ _ _; rw -[RHS](map_tnth_cast _ E).
by apply: eq_map => i; rw /nT_flat /= mxE.
Qed.

Lemma T_dims_interp {R} (t : sized_t R) :
  T_dims (interp t) = map int64_to_dim (tdims (val t)).
Proof.
rw /T_dims /interp /interp_tensor /= -map_comp.
rw -[X in _ = map _ X](map_tnth_enum (in_tuple _)) -map_comp.
have /all_tnthP pos : all (fun x : int64 => (0 < int64_to_dim x)%nat)
    (in_tuple (tdims (val t))) := (andP (valP t)).1.
by apply: eq_map => i /=; rw ffunE; exact/dimc_id/pos.
Qed.

Lemma interp_equiv {R} (t : sized_t R) : of_T (interp t) = of_sized t.
Proof.
rw /of_T /of_sized.
f_equal.
by rw T_dims_interp.
by rw T_data_interp.
Qed.

Lemma size_T_data {R} (B : T R) : size (T_data B) = (\prod_(d <- T_dims B) d)%nat.
Proof.
case: B => k [ds B]; rw /T_data /T_dims /= size_map size_enum_ord.
by rw !big_map -enumT big_enum.
Qed.

Lemma of_T_ft_wf {R} (t : T R) : ft_wf (of_T t).
Proof.
rw /ft_wf.
apply/andP.
split.
apply/allP => /=.
rw /T_dims.
case: t => [k [us t]] /= x.
case/mapP => /= x' xin ->.
exact: posnat_gt0.
by apply/eqP/size_T_data.
Qed.

Fixpoint flat_index (ds idx : seq nat) : nat :=
  match ds, idx with
  | _ :: ds', i :: idx' => i * \prod_(d <- ds') d + flat_index ds' idx'
  | _, _ => 0
  end.

Definition in_bounds (ds idx : seq nat) : bool :=
  (size idx == size ds) && all2 (fun i d => i < d)%nat idx ds.

Definition fget {R} (x0 : R) (t : ft R) (idx : seq nat) : R :=
  nth x0 (fdata t) (flat_index (fdims t) idx).

Fixpoint unflat_index (ds : seq nat) (i : nat) : seq nat :=
  match ds with
  | [::] => [::]
  | _ :: ds' => let p := (\prod_(d <- ds') d)%nat in
                (i %/ p)%nat :: unflat_index ds' (i %% p)%nat
  end.

Lemma unflat_indexK ds i : (i < \prod_(d <- ds) d)%nat ->
                           flat_index ds (unflat_index ds i) = i.
Proof.
elim: ds i => [|d ds IH] i /=; first by rw big_nil ltnS leqn0 => /eqP.
rw big_cons => lt_i.
have p_gt0 : (0 < \prod_(d <- ds) d)%nat.
by rw lt0n; apply: contraTneq lt_i => ->; rw muln0.
by rw IH ?ltn_pmod // -divn_eq.
Qed.

Lemma unflat_index_in_bounds ds i : (i < \prod_(d <- ds) d)%nat ->
                                    in_bounds ds (unflat_index ds i).
Proof.
elim: ds i => [|d ds IH] i //=; rw big_cons => lt_i.
have p_gt0 : (0 < \prod_(d <- ds) d)%nat.
by rw lt0n; apply: contraTneq lt_i => ->; rw muln0.
have /andP [/eqP sz bnd] := IH (i %% \prod_(d <- ds) d)%nat (ltn_pmod _ p_gt0).
by rw /in_bounds /= eqSS sz eqxx bnd andbT ltn_divLR.
Qed.

Lemma ft_ext {R} (x0 : R) (t u : ft R) :
  ft_wf t -> ft_wf u -> fdims t = fdims u ->
  (forall idx, in_bounds (fdims t) idx -> fget x0 t idx = fget x0 u idx) ->
  t = u.
Proof.
case: t => [tdims tdata].
case: u => [udims udata].
rw /=.
move=> t_wf u_wf dims_eq f.
f_equal => //.
apply: (@eq_from_nth _ x0).
move/andP: t_wf => [_ /eqP ->].
move/andP: u_wf => [_ /eqP ->] /=.
by rw dims_eq.
move/andP: t_wf => [_ /eqP /= ->].
move=> i i_sized.
have := f _ (unflat_index_in_bounds _ _ i_sized).
by rw /fget /= -dims_eq unflat_indexK //.
Qed.

Definition ft_map {R S} (g : R -> S) (t : ft R) : ft S :=
  FT (fdims t) (map g (fdata t)).

Definition smap {R S} (g : R -> S) (t : sized_t R) : sized_t S :=
  Sized S (map_t g (val t)) (well_sized_map g _ (valP t)).

Definition T_map {R S} (g : R -> S) (A : T R) : T S :=
  existT _ (projT1 A) (existT _ (projT1 (projT2 A))
                         (@mathcomp.algebra.tensor.Tensor _ _ _ [tuple] _ (map_mx g (\val (projT2 (projT2 A)))))).

Lemma of_sized_map {R S} (g : R -> S) t : of_sized (smap g t) = ft_map g (of_sized t).
Proof. by case: t => -[]. Qed.

Lemma of_T_map {R S} (g : R -> S) A : of_T (T_map g A) = ft_map g (of_T A).
Proof.
case: A => k [ds A]; rw /of_T /ft_map /T_data /=; congr FT.
by rw -map_comp; apply: eq_map => i; rw /nT_flat /= mxE.
Qed.

Lemma nT_flatP {R} {k} {us : {posnum nat} ^ k} (t u : 'nT[R]_(us))
  : (forall i, nT_flat t i = nT_flat u i) -> t = u.
Proof.
move=> H.
apply: val_inj => /=.
apply: val_inj => /=.
apply/ffunP => /= [[i j]].
move: H => /(_ i).
rw /nT_flat /=.
have -> : j = cast_ord prod_nil ord0 => //.
apply: val_inj; case: j => m Hm /=.
by move: Hm; rewrite big_ord0 ltnS leqn0 => /eqP.
Qed.

Lemma T_eqP {R} (t u : T R) : T_dims t = T_dims u -> T_data t = T_data u -> t = u.
Proof.
case: t => k [ds t]; case: u => k' [ds' u]; rw /T_dims /T_data /= => dimseq.
have keqk' : k = k'.
by move/(congr1 size): dimseq; rw !size_map -!enumT !size_enum_ord.
case: _ / keqk' in ds' u dimseq *.
have dseq : ds = ds'.
apply/ffunP => i; apply/val_inj.
move: dimseq; rw -!map_comp => /eq_in_map/(_ i) /= -> //.
by rw -enumT mem_enum.
case: _ / dseq in u {dimseq} *.
move=> /eq_in_map dataeq.
congr existT; congr existT; apply: nT_flatP => i.
by apply: dataeq; rw mem_enum.
Qed.

Lemma of_T_inj {R} : injective (@of_T R).
Proof. by move=> t u [dE pE]; exact: T_eqP. Qed.

Lemma interp_morph {R S} (f : sized_t R -> sized_t S) (f' : T R -> T S) :
  (forall x, of_T (f' (interp x)) = of_sized (f x)) ->
  forall x, interp (f x) = f' (interp x).
Proof. by move=> H x; apply: of_T_inj; rw interp_equiv H. Qed.

Lemma interp_t_morph {k m} {R S : validOpType}
  (f : k.-tuple (sized_t R) -> m.-tuple (sized_t S))
  (f' : k.-tuple (T R) -> m.-tuple (T S)) :
  (forall xs, map_tuple of_T (f' (interp_t xs)) = map_tuple of_sized (f xs)) ->
  forall xs, interp_t (f xs) = f' (interp_t xs).
Proof.
move=> H xs; apply: eq_from_tnth => i; apply: of_T_inj.
by have := congr1 (fun ts => tnth ts i) (H xs); rw !tnth_map interp_equiv => ->.
Qed.

Lemma map_tuple_morph {k} {R S : validOpType}
  (f : sized_t R -> sized_t S) (f' : T R -> T S) :
  (forall x, interp (f x) = f' (interp x)) ->
  forall xs : k.-tuple _, interp_t (map_tuple f xs) = map_tuple f' (interp_t xs).
Proof.
move=> H; apply: interp_t_morph => xs; apply: eq_from_tnth => i.
by rw /interp_t !tnth_map -H interp_equiv.
Qed.

Lemma map_morph {R S} (g g' : R -> S)
  : g =1 g' ->
    forall x, interp (smap g x) = T_map g' (interp x).
Proof.
move=> gg'; apply: interp_morph => x.
rw of_T_map interp_equiv of_sized_map /ft_map; congr FT.
by apply: eq_map => y; rw gg'.
Qed.

Definition well_sized_relu_valid {R : validType} (t : sized_t R)
  : sized_t R := Sized R (map_t relu_valid (val t)) (well_sized_map relu_valid (val t) (valP t)).

Definition well_sized_relu_op {R : validType} (ts : 1.-tuple (sized_t R))
  : 1.-tuple (sized_t R) := map_tuple well_sized_relu_valid ts.

Definition wrapped_interp_relu {R : validOpType} (xs : 1.-tuple (T R))
  : 1.-tuple (T R) := map_tuple interp_relu xs.

Lemma interp_reluE {R : validOpType} :
  @interp_relu R =1 T_map (fun x => if is_neg x then zero else x).
Proof. by []. Qed.

Lemma relu_interp_morph {R : validOpType} :
  {morph interp : x / @well_sized_relu_valid R x >-> interp_relu x}.
Proof. by move=> x; rw interp_reluE; exact: map_morph. Qed.

Lemma relu_morph {R : validOpType}
  : {morph interp_t : x / well_sized_relu_op x >-> @wrapped_interp_relu R x}.
Proof.
move=> xs.
apply: map_tuple_morph => x.
apply: relu_interp_morph.
Qed.

Definition wrapped_interp_gemm3 {R : validOpType} (alpha beta : R) (transA transB : int64)
  (xs : 3.-tuple (M2 R))
  (Hk : (trans_shape transB (projT1 [tnth xs 1], projT1 (projT2 [tnth xs 1]))).1%:num
        = (trans_shape transA (projT1 [tnth xs 0], projT1 (projT2 [tnth xs 0]))).2%:num)
  (Hc : gemm_c_ok [tnth xs 0] [tnth xs 1] (Some [tnth xs 2]) transA transB)
  : 1.-tuple (T R) :=
  [tuple ((interp_gemm_gen [tnth xs 0] [tnth xs 1] (Some [tnth xs 2]) alpha beta transA transB Hk Hc))].

Definition wrapped_interp_gemm2 {R : validOpType} (alpha beta : R) (transA transB : int64)
  (xs : 2.-tuple (M2 R))
  (Hk : (trans_shape transB (projT1 [tnth xs 1], projT1 (projT2 [tnth xs 1]))).1%:num
        = (trans_shape transA (projT1 [tnth xs 0], projT1 (projT2 [tnth xs 0]))).2%:num)
  : 1.-tuple (T R) :=
  [tuple (interp_gemm_gen [tnth xs 0] [tnth xs 1] None alpha beta transA transB Hk isT)].

(* Definition well_sized_gemm2 {R : validOpType} (attribs : seq AttributeProto) *)
(*   (xs : 3.-tuple (sized_t R)) : sized_t R := *)
(*   match gemm_3 attribs (map val xs) with *)
(*   | Success xs => xs *)
(*   | Error _ => _ *)
(*   end. *)

(* Lemma gemm2_morph {R: validOpType} *)
(*   : {morph interp_t : x / well_sized_gemm x >-> *)
