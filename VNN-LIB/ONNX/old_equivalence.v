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

(** The dims of an evaluator tensor as a shape.  [dim_pos] is structural, so
    the shape computes and carries no proof. *)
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

Definition interp_tensor : forall {R : Type} (x : tensor R),
    all (fun x : int64 => (0 < int64_to_dim x)%nat) (tdims x)
    -> size (tdata x) == dims_prod (tdims x) -> T R.
Proof.
move=> R x pos sz; exists (size (tdims x)), (interp_dims (tdims x)).
exact: tensor_of_seq (tdata x) (interp_dims_prod _ _ pos sz).
Defined.

Definition ten_eq {R : eqType} : rel (tensor R) :=
  fun x y => (tdims x == tdims y) && (tdata x == tdata y).

Lemma ten_eqP {R : eqType} : Equality.axiom (@ten_eq R).
Proof.
move=> [xdims xdata] [ydims ydata].
apply: (iffP idP).
by move=> /andP /= [/eqP -> /eqP ->].
move=> ->.
by apply/andP; split; apply /eqP.
Qed.

HB.instance Definition _ {R : eqType} := hasDecEq.Build (tensor R) ten_eqP.

Definition pos_dims {R} (x : tensor R) := all (fun x : int64 => (0 < int64_to_dim x)%nat) (tdims x).
Definition dims_match {R} (x : tensor R) := size (tdata x) == dims_prod (tdims x).
Definition well_sized {R} (t : tensor R) := (pos_dims t) && (dims_match t).

Record sized_t {R} := Sized {tval : tensor R; _ : well_sized tval}.
Arguments sized_t : clear implicits.

HB.instance Definition _ {R} := [isSub for (@tval R)].

(* Definition sized_t R := {t : tensor R | a t && ab t}. *)
Definition eapp {aT rT : Type} (f : aT -> rT) (x : rT) (u : error_option aT)
  : rT :=
  if u is Success y then f y else x.

Definition interp {R} (t : sized_t R) : T R :=
  interp_tensor (val t) (andP (valP t)).1 (andP (valP t)).2.

Definition interp_t {k : nat} {R : validOpType}
  : k.-tuple (sized_t R) -> k.-tuple (T R)
  := map_tuple interp.

Definition wrapped_interp_relu {R : validOpType} (xs : 1.-tuple (T R))
  : 1.-tuple (T R) := [tuple (interp_relu (thead xs))].

Lemma relu_op_well_sized {R : validType} (ts : 1.-tuple (tensor R))
  : all well_sized ts -> all well_sized (relu_op _ ts).
Proof.
have [t Ets] :exists t, ts = [tuple t].
by case/tupleP: ts => t ts0; exists t; apply:val_inj; rw (tuple0 ts0).
rw Ets.
rw /= !Bool.andb_true_r.
move=> {Ets} /= Ht.
apply/andP; split.
rw /= /map_t /= theadE.
case: t Ht => tdims tdata /andP [+ _].
by rw listmap_map /pos_dims /=.
case: t Ht => tdims tdata /andP [_].
by rw theadE /map_t listmap_map /dims_match /= size_map.
Qed.

Definition raise_tuples {R : eqType} {k} (ts : k.-tuple (tensor R))
  (H : all well_sized ts) : k.-tuple (sized_t R) :=
mktuple (fun i => (Sized R (tnth ts i) ((allP H) (tnth ts i) (mem_tnth i ts)))).

Definition nT_flat {R k} {us : {posnum nat} ^ k} (t : 'nT[R]_(us))
  (i : 'I_(\prod_(i < k) (us i)%:posnum)) : R :=
  val t i (cast_ord prod_nil ord0).

Definition T_dims {R} (t : T R) : seq nat := map val (projT1 (projT2 t)).

Definition T_data {R} (t : T R) : seq R :=
  mktuple (nT_flat (projT2 (projT2 t))).

Definition tensor_flat {R} (t : sized_t R)
  (i : 'I_(dims_prod (tdims (tval t)))) : R :=
  tnth (in_tuple (tdata (tval t)))
    (cast_ord (esym (eqP (andP (valP t)).2)) i).

(** [t =T t']: the declared sizes agree, and then so do the entries. *)
Definition tensors_eq {R} (t : sized_t R) (t' : T R) : Prop :=
  exists E : dims_prod (tdims (tval t))
             = (\prod_(i < projT1 t') (projT1 (projT2 t') i)%:num)%R,
    tensor_flat t =1 nT_flat (projT2 (projT2 t')) \o cast_ord E.

Definition tensors_eqb {R : eqType} (t : sized_t R) (t' : T R) : bool :=
  if dims_prod (tdims (tval t))
     =P (\prod_(i < projT1 t') (projT1 (projT2 t') i)%:num)%R is ReflectT E
  then [forall i, tensor_flat t i == nT_flat (projT2 (projT2 t')) (cast_ord E i)]
  else false.

Notation "t =T t'" := (tensors_eqb t t') (at level 70, no associativity).

Lemma tensors_eqP {R : eqType} (t : sized_t R) (t' : T R) :
  reflect (tensors_eq t t') (t =T t').
Proof.
rw /tensors_eqb; case: eqP => [E|nE]; last by constructor=> -[].
apply: (iffP forallP) => [H|[E' H] i]; first by exists E => i; apply/eqP.
by rw (H i) /= (eq_irrelevance E' E).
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

(* ---- reading an interpreted tensor back ---- *)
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

Lemma size_T_data {R} (B : T R) : size (T_data B) = (\prod_(d <- T_dims B) d)%nat.
Proof.
case: B => k [ds B]; rw /T_data /T_dims /= size_map size_enum_ord.
by rw !big_map -enumT big_enum.
Qed.

(* ---- the pointwise principle ---- *)
Lemma interp_eqP {R} (a : sized_t R) (B : T R) :
  map int64_to_dim (tdims (val a)) = T_dims B ->
  (forall x0 i, (i < size (tdata (val a)))%nat ->
     nth x0 (tdata (val a)) i = nth x0 (T_data B) i) ->
  interp a = B.
Proof.
move=> dE pE; apply: T_eqP; rw ?T_dims_interp ?T_data_interp //.
have sz : size (tdata (val a)) = size (T_data B).
  rw size_T_data -dE big_map -dims_prodE.
  by have /andP [_ /eqP] := valP a.
case: (tdata _) sz pE => [|x0 s] sz pE; first by rw (size0nil (esym sz)).
exact: (eq_from_nth (x0:=x0) sz (pE x0)).
Qed.

(* ---- elementwise operations on the mathcomp side ---- *)
Definition T_map {R S} (f : R -> S) (A : T R) : T S :=
  existT _ (projT1 A) (existT _ (projT1 (projT2 A))
    (mathcomp.algebra.tensor.Tensor (map_mx f (tensor_val (projT2 (projT2 A)))))).

Lemma T_dims_map {R S} (f : R -> S) A : T_dims (T_map f A) = T_dims A.
Proof. by []. Qed.

Lemma T_data_map {R S} (f : R -> S) A : T_data (T_map f A) = map f (T_data A).
Proof.
case: A => k [ds A]; rw /T_data /T_map /= -map_comp.
by apply: eq_map => i; rw /nT_flat /= mxE.
Qed.

Lemma well_sized_map {R S} (f : R -> S) (t : tensor R) :
  well_sized t -> well_sized (map_t f t).
Proof. by case: t => ds d; rw /well_sized /pos_dims /dims_match /= size_map. Qed.

Definition smap {R S} (f : R -> S) (t : sized_t R) : sized_t S :=
  Sized S (map_t f (val t)) (well_sized_map f _ (valP t)).

(* every elementwise op: only the scalar functions need to agree *)
Lemma interp_map {R S} (f g : R -> S) : f =1 g ->
  forall t, interp (smap f t) = T_map g (interp t).
Proof.
move=> fg t; apply: interp_eqP.
  by rw T_dims_map T_dims_interp; case: t => -[].
move=> x0 i _; rw T_data_map T_data_interp; case: t => -[ds d] ws.
by congr nth; apply: eq_map.
Qed.

Lemma interp_reluE {R : validOpType} (A : T R) :
  interp_relu A = T_map (fun x => if le x zero then zero else x) A.
Proof. by []. Qed.

Lemma all_val {T : Type} {P : pred T} {sT : subType P} (s : seq sT) :
  all P (map val s).
Proof. by elim: s => //= x s ->; rewrite valP. Qed.

Definition relu_op' {R : validOpType} (xs : 1.-tuple (sized_t R))
  : 1.-tuple (sized_t R) :=
  raise_tuples (relu_op R (map val xs))
    (relu_op_well_sized (map val xs) (all_val xs)).


Axiom test : forall {R : validOpType} (t : sized_t R) (t' : T R), t =T t' ->
                                                      interp t = t'.

Axiom test' : forall {R : validOpType} (t : 1.-tuple (sized_t R)),
   all2 tensors_eqb (relu_op' t) (wrapped_interp_relu (interp_t t)).

Lemma op_morph {R : validOpType} {k}
  (f : (S k).-tuple (sized_t R) -> (S k).-tuple (sized_t R))
  (f' : (S k).-tuple (T R) -> (S k).-tuple (T R))
  : (forall t, all2 tensors_eqb (f t) (f' (interp_t t))) ->
    {morph interp_t : x / f x >-> f' x}.
Proof.
move=> H x.
rw /interp_t.
apply: eq_from_tnth => i.
rw !tnth_map.
move: (H x).
rw all2E => /andP [/eqP sizes].
move=> /all_nthP.
HB.about T.
move=> /allP.


Lemma relu_morph {R : validOpType}
  : {morph interp_t : x / relu_op' x >-> @wrapped_interp_relu R x}.
Proof.
move=> ts.
have [t Ets] :exists t, ts = [tuple t].
by case/tupleP: ts => t ts0; exists t; apply:val_inj; rw (tuple0 ts0).
rw Ets => {Ets ts}.
rw /interp_t.
apply: eq_from_tnth => i.
rw tnth_mktuple /=.

Lemma f_morph {R : validOpType} {k}
  (f : (S k).-tuple (sized_t R) -> (S k).-tuple (sized_t R))
  (f' : (S k).-tuple (T R) -> (S k).-tuple (T R))
 : {morph interp_t : x / f x >-> f' x}.
Proof.
move=> x.
rw /interp_t /=.
apply: eq_from_tnth => i.
rw tnth_mktuple /=.

Lemma idk {R : validOpType} : {morph (interp_t 1 R) : x / @relu_op R x >-> wrapped_interp_relu x}.
Proof.
move=> x.

Definition ZEqP : Equality.axiom Z.eqb.
Proof.
move=> x y.
apply: (iffP idP) => [|-> //]; last by rw Z.eqb_refl.
by rw -Z.eqb_eq => ->.
Qed.

HB.instance Definition _ := hasDecEq.Build Z ZEqP.

(** [op_relu.relu] on the underlying TensorProto.  The [Error] branch is never
    taken on a sized tensor (see [relu_success]). *)
Definition relu_proto (t : TensorProto) : TensorProto :=
  if op_relu.relu t is Success t' then t' else t.

Lemma relu_proto_canon (t : TensorProto) :
  canon_tensor t == t -> canon_tensor (relu_proto t) == relu_proto t.
Proof.
rewrite /relu_proto; case E: (op_relu.relu t) => [t'|e] // _.
move: E; rewrite /op_relu.relu.
repeat match goal with
       | |- context [match ?x with _ => _ end] => destruct x
       end => //; case=> <-.
all: by [].
Qed.

Lemma relu_proto_sized (t : TensorProto) :
  tensorProtoSized t -> tensorProtoSized (relu_proto t).
Proof.
move=> St; rewrite /relu_proto.
by case E: (op_relu.relu t) => [t'|e] //; exact: relu_sized St E.
Qed.

Definition relu_tp (x : sized_tensor) : sized_tensor :=
  exist _ (@QTensor _ (relu_proto_canon _ (valP (val x)))) (relu_proto_sized _ (valP x)).

(** On the underlying TensorProto, [relu_tp] is exactly [op_relu.relu]. *)
Lemma relu_tpE (x : sized_tensor) : op_relu.relu (val (val x)) = Success (val (val (relu_tp x))).
Proof.
rewrite /= /relu_proto; have := relu_success _ (valP x).
by case: (op_relu.relu _).
Qed.

(** A sized tensor read as a mathcomp tensor, with the element type and the
    shape it carries. *)
Definition sized_sem (x : sized_tensor) : {e : Elem & T (denote e)} :=
  tensorProto_elem (val (val x)) (valP x).

(** Reading a sized tensor as a mathcomp tensor commutes with relu. *)
Lemma relu_mono : {morph sized_sem : x / relu_tp x >-> interp_relu x}.
Proof.
move=> x.
rw /sized_sem /=.
