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
From ONNXFormalization.ONNXEvaluator Require Import onnx_evaluator.
Import Order.TTheory.
Import Order.DefaultSeqProdOrder.
Import Order.DefaultProdOrder.
Open Scope order_scope.
Import EqNotations.
Open Scope quotient_scope.

Definition supported_types : seq DataType_TensorProto :=
  [:: FLOAT_TensorProto; INT32_TensorProto; INT64_TensorProto].

Definition Elem : eqType := { x in supported_types }.

Definition value_info_name (v : ValueInfoProto) : string :=
  match v with
  | ValueInfoProto.constructor (Some nm) _ _ _ => nm
  | ValueInfoProto.constructor None _ _ _ => ""%string
  end.

Definition graph_of (m : ModelProto) : option GraphProto :=
  match m with
  | ModelProto.constructor _ _ _ _ _ _ _ g _ _ _ _ => g
  end.

Definition graph_inputs (m : ModelProto) : list ValueInfoProto :=
  match graph_of m with
  | Some (GraphProto.constructor _ _ _ _ _ values _ _ _ _) => values
  | _ => nil
  end.

Definition graph_outputs (m : ModelProto) : list ValueInfoProto :=
  match graph_of m with
  | Some (GraphProto.constructor _ _ _ _ _ _ outp _ _ _) => outp
  | None => nil
  end.

Definition value_tensor_type (v : ValueInfoProto) : option DataType_TensorProto :=
match v with
| ValueInfoProto.constructor _ typeP _ _ =>
    match typeP with
    | Some (TypeProto.constructor (Some (value_TypeProto.tensor_type t)) _) =>
        match t with
        | Tensor_TypeProto.constructor type _ =>  obind DataType_TensorProto_of_int32 type
        end
    | _ => None
    end
end.

(** The concrete dims a value declares, provided every dimension is a dim_value. *)
Definition value_dims (v : ValueInfoProto) : option (seq int64) :=
  let: ValueInfoProto.constructor _ ty _ _ := v in
  if ty is Some (TypeProto.constructor (Some (value_TypeProto.tensor_type
       (Tensor_TypeProto.constructor _ (Some (TensorShapeProto.constructor ds))))) _) then
    let dv d := if d is Dimension_TensorShapeProto.constructor
                          (Some (value_Dimension_TensorShapeProto.dim_value i)) _
                then Some i else None in
    if all (fun d => isSome (dv d)) ds then Some (pmap dv ds) else None
  else None.

(** A declared value has the dtype and the dims of a network tensor type. *)
Definition value_has_type (x : TensorType Elem) (v : ValueInfoProto) : bool :=
  (value_tensor_type v == Some (tag (tensorTypes _ x))) &&
  (omap (map int64_to_dim) (value_dims v) ==
   Some (map (fun q : {posnum nat} => q%:num) (tval (projT2 (tensorDims _ x))))).

(** The model's graph inputs and outputs have the types of the network type. *)
Definition network_dim_match (m : ModelProto) (n : NetworkType Elem) : bool :=
match n with
| networkType (exist inps inpsgt0) (exist outs outsgt0) =>
    all2 value_has_type inps (graph_inputs m) &&
    all2 value_has_type outs (graph_outputs m)
end.

Lemma finds_in {items : seq vertex} {name : string} {x : vertex}
  : find_vertex items name = [:: x] -> x \in items.
Proof.
elim: items => //= v vs IHv.
case: (vertex_has_name name v) => //=.
case=> -> _.
rewrite inE.
apply/orP.
by left.
move=> /IHv H.
rewrite inE.
apply/orP.
by right.
Qed.

Lemma app_cat {T} (s1 s2 : seq T) : (s1 ++ s2)%list = cat s1 s2.
Proof. by elim: s1 => //= x s1 ->. Qed.

Lemma length_size {T} (s : seq T) : Datatypes.length s = size s.
Proof. by elim: s => //= _ s ->. Qed.

Lemma listmap_map {T1 T2} {f : T1 -> T2} (s : seq T1) : ListDef.map f s = map f s.
Proof. by elim: s => //. Qed.

Lemma rev_is_rev {T} (xs : seq T) : List.rev xs = rev xs.
Proof.
elim: xs => //= x xs ->.
rewrite app_cat /=.
by rewrite rev_cons cats1.
Qed.

Definition node_inputs (n : NodeProto) : seq string :=
  let: NodeProto.constructor ins _ _ _ _ _ _ _ _ _ := n in ins.

Definition node_outputs (n : NodeProto) : seq string :=
  let: NodeProto.constructor _ outs _ _ _ _ _ _ _ _ := n in outs.

Definition value_name (v : ValueInfoProto) : option string :=
  let: ValueInfoProto.constructor n _ _ _ := v in n.

Definition tensor_name (t : TensorProto) : option string :=
  let: TensorProto.constructor _ _ _ _ _ _ _ n _ _ _ _ _ _ _ := t in n.

(** [defined] holds every name produced so far.  Each node may only read
    names that are already defined and must define fresh ones. *)
Fixpoint topo_sorted (defined : seq string) (nodes : seq NodeProto) : bool :=
  if nodes is n :: ns then
    [&& all (fun i => i \in defined) (node_inputs n),
        all (fun o => o \notin defined) (node_outputs n),
        uniq (node_outputs n) &
        topo_sorted (node_outputs n ++ defined) ns]
  else true.

Definition graph_acyclic (nodes : seq NodeProto) (inputs : seq ValueInfoProto)
  (initialisers : seq TensorProto) : bool :=
  let names := (pmap value_name inputs ++ pmap tensor_name initialisers)%SEQ in
  uniq names && topo_sorted names nodes.

Definition graph_items (nodes : seq NodeProto) (inputs : seq ValueInfoProto)
  (initialisers : seq TensorProto) : seq vertex :=
  ([seq node x0 | x0 <- List.rev nodes] ++ [seq input x0 | x0 <- inputs] ++
     [seq tensor x0 | x0 <- initialisers])%SEQ.

(** The operation and number of inputs are supported. *)
Definition valid_op (n : NodeProto) : bool :=
  if n is NodeProto.constructor ins _ _ (Some s) _ _ _ _ _ _ then
    if (s =? """Gemm""")%string then (size ins == 2%N) || (size ins == 3%N)
    else if (s =? """Relu""")%string then size ins == 1%N
    else false
  else false.

(** The names a vertex is found under by [find_vertex]. *)
Definition vnames (v : vertex) : seq string :=
  match v with
  | node n => node_outputs n
  | tensor t => oapp (fun x => [:: x]) [::] (tensor_name t)
  | input v | output v => oapp (fun x => [:: x]) [::] (value_name v)
  end.

Lemma Inb_mem s l : onnx_evaluator.Inb s l = (s \in l).
Proof.
elim: l => //= h t ->; rewrite in_cons.
have -> : (s == h) = String.eqb s h by [].
by case: (String.eqb s h).
Qed.

Lemma vertex_has_nameE name v : vertex_has_name name v = (name \in vnames v).
Proof.
case: v => [[? outs ? ? ? ? ? ? ? ?]|[? ? ? ? ? ? ? [nm|] ? ? ? ? ? ? ?]|[[nm|] ? ? ?]|[[nm|] ? ? ?]] //=.
- exact: Inb_mem.
all: by rewrite inE.
Qed.

Lemma find_vertexE s name : find_vertex s name = filter (vertex_has_name name) s.
Proof. by elim: s => //= v s ->. Qed.

Lemma find_vertex_uniq s v name :
  uniq (flatten (map vnames s)) -> v \in s -> name \in vnames v ->
  find_vertex s name = [:: v].
Proof.
rewrite find_vertexE.
elim: s => //= w s IH; rewrite cat_uniq => /and3P [_ dis us].
have notin u : u \in s -> name \in vnames u -> name \notin vnames w.
  move=> uin nu; move/hasPn: dis; apply.
  by apply/flattenP; exists (vnames u) => //; exact: map_f.
rewrite in_cons => /orP [/eqP ->|vin] nv.
  rewrite vertex_has_nameE nv; congr (_ :: _); apply/eqP.
  rewrite -[_ == _]negbK -has_filter; apply/hasPn => u uin.
  by rewrite vertex_has_nameE; apply: contraTN nv => /(notin _ uin).
by rewrite vertex_has_nameE (negbTE (notin _ vin nv)); exact: IH.
Qed.

Lemma vnames_items nodes inputs initialisers :
  flatten (map vnames (graph_items nodes inputs initialisers)) =
  (flatten (map node_outputs (rev nodes)) ++
     pmap value_name inputs ++ pmap tensor_name initialisers)%SEQ.
Proof.
rewrite /graph_items rev_is_rev !map_cat !flatten_cat.
congr (_ ++ (_ ++ _))%SEQ.
- by elim: (rev nodes) => //= ? ? ->.
- by elim: inputs => //= i ? ->; case: (value_name i).
- by elim: initialisers => //= t ? ->; case: (tensor_name t).
Qed.

(** Membership in [graph_items], one lemma per kind of vertex. *)
Lemma mem_graph_items_node nodes inputs initialisers m :
  (node m \in graph_items nodes inputs initialisers) = (m \in nodes).
Proof.
rewrite /graph_items !mem_cat rev_is_rev mem_map ?mem_rev; first by move=> ? ? [].
have -> : node m \in [seq input x | x <- inputs] = false by apply/negbTE/mapP => -[? _].
have -> : node m \in [seq tensor x | x <- initialisers] = false.
  by apply/negbTE/mapP => -[? _].
by rewrite !orbF.
Qed.

Lemma mem_graph_items_input nodes inputs initialisers i :
  (input i \in graph_items nodes inputs initialisers) = (i \in inputs).
Proof.
rewrite /graph_items !mem_cat mem_map; first by move=> ? ? [].
have -> : input i \in [seq node x | x <- List.rev nodes] = false.
  by apply/negbTE/mapP => -[? _].
have -> : input i \in [seq tensor x | x <- initialisers] = false.
  by apply/negbTE/mapP => -[? _].
by rewrite !orbF.
Qed.

Lemma mem_graph_items_tensor nodes inputs initialisers t :
  (tensor t \in graph_items nodes inputs initialisers) = (t \in initialisers).
Proof.
rewrite /graph_items !mem_cat [tensor t \in [seq tensor _ | _ <- _]]mem_map; first by move=> ? ? [].
have -> : tensor t \in [seq node x | x <- List.rev nodes] = false.
  by apply/negbTE/mapP => -[? _].
have -> : tensor t \in [seq input x | x <- inputs] = false.
  by apply/negbTE/mapP => -[? _].
by [].
Qed.

Lemma topo_sorted_uniq defined nodes :
  topo_sorted defined nodes -> uniq defined ->
  uniq (flatten (map node_outputs (rev nodes)) ++ defined)%SEQ.
Proof.
elim: nodes defined => //= n ns IH defined /and4P [_ fresh uo ts] ud.
rewrite rev_cons -cats1 map_cat flatten_cat /= cats0 -catA.
by apply: IH ts _; rewrite cat_uniq uo ud andbT has_sym -all_predC.
Qed.

(** [acyclic_at items v] : the subgraph below [v] is acyclic.  A node is
    the only vertex named by each of its outputs, every input names exactly
    one vertex, and that child is again acyclic in the graph with the parent
    removed.  A cycle through [v] would need a lookup to find an ancestor
    that has already been removed. *)
Inductive acyclic_at (items : seq vertex) : vertex -> Prop :=
  | acyclic_leaf v : (forall n, v <> node n) -> acyclic_at items v
  | acyclic_node n :
      (forall o, o \in node_outputs n -> find_vertex items o = [:: node n]) ->
      (forall i, i \in node_inputs n ->
         exists2 w, find_vertex items i = [:: w] & acyclic_at (rem (node n) items) w) ->
      acyclic_at items (node n).

Lemma flatten_map_rem_sub {T U : eqType} (f : T -> seq U) x s z :
  z \in flatten (map f (rem x s)) -> z \in flatten (map f s).
Proof.
move=> /flattenP [l /mapP [y /mem_rem yin ->] zin].
by apply/flattenP; exists (f y) => //; exact: map_f.
Qed.

Lemma uniq_flatten_rem {T U : eqType} (f : T -> seq U) x s :
  uniq (flatten (map f s)) -> uniq (flatten (map f (rem x s))).
Proof.
elim: s => //= y s IH; rewrite cat_uniq => /and3P [uy dis us].
case: ifP => _ //=; rewrite cat_uniq uy IH // andbT.
by apply: contra dis => /hasP [z zin zy]; apply/hasP; exists z => //; exact: flatten_map_rem_sub zin.
Qed.

(** A node whose inputs are already defined and whose outputs are fresh is
    acyclic, given that every vertex defining an earlier name is. *)
Lemma acyclic_at_fresh_node (its : seq vertex) (D : seq string) n (U : seq vertex) :
  (forall U : seq vertex, {subset U <= its} -> uniq (flatten (map vnames U)) ->
     (forall s, s \in D -> exists2 v, v \in U & s \in vnames v) ->
     forall s v, s \in D -> v \in U -> s \in vnames v -> acyclic_at U v) ->
  all (fun i => i \in D) (node_inputs n) -> all (fun o => o \notin D) (node_outputs n) ->
  {subset U <= its} -> uniq (flatten (map vnames U)) ->
  (forall s, s \in D -> exists2 v, v \in U & s \in vnames v) ->
  node n \in U -> acyclic_at U (node n).
Proof.
move=> G ins fresh sub uU HD nU; apply: acyclic_node.
  by move=> o oin; exact: find_vertex_uniq uU nU oin.
move=> i iin; have iD := allP ins i iin.
have nf s : s \in D -> s \notin vnames (node n).
  by move=> sD; apply/negP => /(allP fresh); rewrite sD.
have [w wU iw] := HD i iD.
exists w; first exact: find_vertex_uniq uU wU iw.
have remU u s : s \in D -> u \in U -> s \in vnames u -> u \in rem (node n) U.
  move=> sD uin su; apply: rem_mem uin; apply/eqP => un.
  by move: su; rewrite un; apply/negP; exact: nf.
apply: (G (rem (node n) U) _ _ _ i w iD (remU _ _ iD wU iw) iw).
- by move=> u /mem_rem /sub.
- exact: uniq_flatten_rem.
- by move=> s sD; have [v vU sv] := HD s sD; exists v => //; exact: remU vU sv.
Qed.

Lemma acyclic_at_topo (its : seq vertex) (D : seq string) (ns : seq NodeProto) :
  uniq (flatten (map vnames its)) -> topo_sorted D ns ->
  (forall m, m \in ns -> node m \in its) ->
  (forall U : seq vertex, {subset U <= its} -> uniq (flatten (map vnames U)) ->
     (forall s, s \in D -> exists2 v, v \in U & s \in vnames v) ->
     forall s v, s \in D -> v \in U -> s \in vnames v -> acyclic_at U v) ->
  (forall s, s \in D -> exists2 v, v \in its & s \in vnames v) ->
  forall n, n \in ns -> acyclic_at its (node n).
Proof.
elim: ns D => //= m ns IH D uI /and4P [ins fresh _ ts] Hm G HD n.
have mI : node m \in its by apply: Hm; exact: mem_head.
rewrite in_cons => /orP [/eqP -> | nin].
  by apply: (acyclic_at_fresh_node its D) => //; move=> u.
apply: (IH (node_outputs m ++ D)%SEQ) => //.
- by move=> m' m'in; apply: Hm; rewrite in_cons m'in orbT.
- move=> U sub uU HD' s v; rewrite mem_cat => /orP [so|sD] vU sv; last first.
    apply: (G U sub uU _ s v sD vU sv) => s' s'D; apply: HD'.
    by rewrite mem_cat s'D orbT.
  have -> : v = node m.
    have := find_vertex_uniq _ _ _ uI (sub _ vU) sv.
    by rewrite (find_vertex_uniq _ _ _ uI mI so) => -[->].
  have sin : s \in (node_outputs m ++ D)%SEQ by rewrite mem_cat so.
  have [v' v'U sv'] := HD' s sin.
  have mU : node m \in U.
    have := find_vertex_uniq _ _ _ uI (sub _ v'U) sv'.
    by rewrite (find_vertex_uniq _ _ _ uI mI so) => -[->].
  apply: (acyclic_at_fresh_node its D) => // s' s'D; apply: HD'.
  by rewrite mem_cat s'D orbT.
- move=> s; rewrite mem_cat => /orP [so|sD]; last exact: HD.
  by exists (node m).
Qed.

(** The computable check implies the subgraph below every vertex is acyclic. *)
Lemma graph_acyclic_at {nodes inputs initialisers} v :
  graph_acyclic nodes inputs initialisers ->
  v \in graph_items nodes inputs initialisers ->
  acyclic_at (graph_items nodes inputs initialisers) v.
Proof.
rewrite /graph_acyclic => /andP [ub ts] vin.
set its := graph_items nodes inputs initialisers in vin *.
have uI : uniq (flatten (map vnames its)).
  by rewrite /its vnames_items; exact: topo_sorted_uniq.
set base := (pmap value_name inputs ++ pmap tensor_name initialisers)%SEQ in ts.
have leaf s : s \in base ->
    exists2 u, u \in its & (s \in vnames u) /\ (forall m, u <> node m).
  rewrite mem_cat !mem_pmap => /orP [/mapP [i iin E]|/mapP [t tin E]].
    by exists (input i); rewrite ?mem_graph_items_input //= -E inE.
  by exists (tensor t); rewrite ?mem_graph_items_tensor //= -E inE.
case: v vin => [n|t|i|o] vin; try by apply: acyclic_leaf.
apply: (acyclic_at_topo its base nodes) => //.
- by move=> m min; rewrite /its mem_graph_items_node.
- move=> U sub uU HD s v sD vU sv; apply: acyclic_leaf => m vm.
  have [u uI' [su nu]] := leaf s sD.
  have := find_vertex_uniq _ _ _ uI (sub _ vU) sv.
  by rewrite (find_vertex_uniq _ _ _ uI uI' su) vm => -[/nu].
- by move=> s /leaf [u uin [su _]]; exists u.
- by rewrite -(mem_graph_items_node _ inputs initialisers).
Qed.

(** An acyclic node is the only vertex named by each of its outputs. *)
Lemma acyclic_at_owns {items n o} :
  acyclic_at items (node n) -> o \in node_outputs n ->
  find_vertex items o = [:: node n].
Proof.
case E: _ / => [v nv|m Ho _]; first by case: (nv n).
by case: E Ho => -> Ho /Ho.
Qed.

(* does p's actual dims list match the declared shape d? *)
Definition dims_match (p : TensorProto) (d : {k : nat & {posnum nat} ^ k}) : bool :=
  match p, d with
  | TensorProto.constructor dims _ _ _ _ _ _ _ _ _ _ _ _ _ _, existT _ shape =>
      map int64_to_dim dims == map (fun q : {posnum nat} => q%:num) (tval shape)
  end.

Definition Tensor_has_type (t : TensorProto) (x : DataType_TensorProto) : bool :=
match t with
| TensorProto.constructor _ (Some data_type) _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    match (DataType_TensorProto_of_int32 data_type) with
    | Some y => x == y
    | _ => false
    end
| _ => false
end.

Definition tensorNamed (t : TensorProto) : bool :=
  match t with
  | TensorProto.constructor _ _ _ _ _ _ _ s _ _ _ _ _ _ _ => s
  end.

(** A [sized_qTensor] with the dims and dtype that [t] declares. *)
Definition well_formed_tensor (t : TensorType Elem) : eqType :=
  { q : sized_qTensor | dims_match q (tensorDims _ t)
                        && Tensor_has_type q (tag (tensorTypes _ t))}.

Definition tensor_dtype (t : TensorProto) : option DataType_TensorProto :=
  let: TensorProto.constructor _ ty _ _ _ _ _ _ _ _ _ _ _ _ _ := t in
  if ty is Some ty then DataType_TensorProto_of_int32 ty else None.

Definition dims_correct (xs : seq int64) : bool :=
  if xs is [::] then true
  else if xs is [:: h] then (0 <? (Z_of_int64 h))%Z
       else if xs is [:: h; w] then (0 <? (Z_of_int64 h))%Z && (0 <? (Z_of_int64 w))%Z
            else false.

Variant dims_correct_spec (xs : seq int64) : Prop :=
  | Scalar of xs = [::]
  | Vector h of xs = [:: h] &
      (0 <? (Z_of_int64 h))%Z
| Matrix h w of xs = [:: h; w] &
    (0 <? (Z_of_int64 h))%Z &
      (0 <? (Z_of_int64 w))%Z.

Lemma dims_correctP {xs : seq int64} : dims_correct xs -> dims_correct_spec xs.
case: xs => [_|x [H|y [/andP [H0 H1]|//]]]; first exact: Scalar.
by apply: (Vector _ x).
by apply: (Matrix _ x y).
Qed.

Definition get_dims (t : TensorProto) : list int64 :=
  match t with
  | TensorProto.constructor x _ _ _ _ _ _ _ _ _ _ _ _ _ _ => x
  end.

Definition mat_dims (dims : seq int64) : nat * nat :=
  match dims with
  | [::] => (1, 1)%nat
  | [:: w] => (1%nat, int64_to_dim w)
  | [:: h; w] => (int64_to_dim h, int64_to_dim w)
  | _ => (0, 0)%nat
  end.

(** [mat_dims] on dims already read as naturals: a scalar is a 1x1 matrix, a
    vector a row, rank 3 and above is not a matrix at all. *)
Definition mat_of_dims (ds : seq nat) : nat * nat :=
  match ds with
  | [::] => (1, 1)%nat
  | [:: w] => (1%nat, w)
  | [:: h; w] => (h, w)
  | _ => (0, 0)%nat
  end.

Lemma mat_dims_map dims : mat_dims dims = mat_of_dims (map int64_to_dim dims).
Proof. by case: dims => [|h [|w [|? ?]]]. Qed.

(** The shape of the matrix Gemm actually multiplies: transposed when the
    transA/transB attribute is set. *)
Definition trans_dims (t : int64) (hw : nat * nat) : nat * nat :=
  if Z_of_int64 t is 0%Z then hw else (hw.2, hw.1).

Lemma convert_dims_mat dims :
  dims_correct dims -> convert_dims dims = Success (mat_dims dims).
Proof.
rewrite /mat_dims /int64_to_dim.
case/dims_correctP => [|h|h w] -> //=; first by case: (Z_of_int64 h).
by case: (Z_of_int64 h) => //; case: (Z_of_int64 w).
Qed.

Definition gemm_int_attrs_ok (a : seq AttributeProto) : bool :=
  let: (alpha, beta, _, _) := get_gemm_attributes a in
  isSome (Z_of_float32 alpha) && isSome (Z_of_float32 beta).

(** An h by w matrix broadcasts to n by p (ONNX unidirectional broadcasting)
    when each of its dims is 1 or the target dim. *)
Definition bcast_ok (h w n p : nat) : bool :=
  ((h == 1%nat) || (h == n)) && ((w == 1%nat) || (w == p)).

Definition get_attributes (n : NodeProto) : seq AttributeProto :=
  let : NodeProto.constructor _ _ _ _ _ _ a _ _ _ := n in a.

(** * Dimensions stored as int64 *)

Lemma byte_of_toN (x : Z) :
  Z.of_N (to_N (match of_N (Z.to_N (x mod 256)) with Some b => b | None => Byte.x00 end)) =
  (x mod 256)%Z.
Proof.
have [H0 H1] : (0 <= x mod 256 < 256)%Z by apply: Z.mod_pos_bound.
case E: (of_N _) => [b|].
  by rewrite (to_of_N _ E) Z2N.id.
move/of_N_None_iff/N2Z.inj_lt: E; rewrite Z2N.id //=; lia.
Qed.

Lemma Z_of_uint64_of_Z z :
  Z_of_uint64 (uint64_of_Z z) = (z mod 18446744073709551616)%Z.
Proof.
rewrite /Z_of_uint64 /uint64_of_Z; cbv zeta beta iota.
rewrite !byte_of_toN.
rewrite -!Z.div_div; try lia.
set q1 := (z / 256)%Z; set q2 := (q1 / 256)%Z; set q3 := (q2 / 256)%Z.
set q4 := (q3 / 256)%Z; set q5 := (q4 / 256)%Z; set q6 := (q5 / 256)%Z.
set q7 := (q6 / 256)%Z.
have E0 := Z.div_mod z 256; have E1 := Z.div_mod q1 256; have E2 := Z.div_mod q2 256.
have E3 := Z.div_mod q3 256; have E4 := Z.div_mod q4 256; have E5 := Z.div_mod q5 256.
have E6 := Z.div_mod q6 256; have E7 := Z.div_mod q7 256.
have Hq : (z / 18446744073709551616 = q7 / 256)%Z.
  rewrite /q7 /q6 /q5 /q4 /q3 /q2 /q1 !Z.div_div; try lia; by [].
rewrite (Z.mod_eq z 18446744073709551616) ?Hq; lia.
Qed.

Lemma Z_of_uint64_bound i : (0 <= Z_of_uint64 i <= 18446744073709551615)%Z.
Proof.
case: i => [[[[[[[b7 b6] b5] b4] b3] b2] b1] b0]; rewrite /Z_of_uint64.
have B b : (0 <= Z.of_N (to_N b) <= 255)%Z.
  by split; [lia|]; have := to_N_bounded b; lia.
have := B b0; have := B b1; have := B b2; have := B b3;
have := B b4; have := B b5; have := B b6; have := B b7.
move: (Z.of_N (to_N b7)) (Z.of_N (to_N b6)) (Z.of_N (to_N b5)) (Z.of_N (to_N b4))
      (Z.of_N (to_N b3)) (Z.of_N (to_N b2)) (Z.of_N (to_N b1)) (Z.of_N (to_N b0)).
move=> x7 x6 x5 x4 x3 x2 x1 x0; lia.
Qed.

Lemma int64_max_val : int64_max = 9223372036854775807%Z.
Proof. by []. Qed.

Lemma uint64_max_val : uint64_max = 18446744073709551615%Z.
Proof. by []. Qed.

Lemma Z_of_int64_of_Z z :
  (0 <= z <= int64_max)%Z -> Z_of_int64 (int64_of_Z z) = z.
Proof.
rewrite int64_max_val => Hz.
rewrite /Z_of_int64 /int64_of_Z Z_of_uint64_of_Z Z.mod_small; try lia.
by rewrite int64_max_val; case: Z.leb_spec; lia.
Qed.

Lemma Z_of_int64_le_max i : (Z_of_int64 i <= int64_max)%Z.
Proof.
rewrite /Z_of_int64; have := Z_of_uint64_bound i.
by rewrite int64_max_val uint64_max_val; case: Z.leb_spec; lia.
Qed.

(** A dimension stored back as an int64 reads back unchanged. *)
Lemma int64_to_dim_of_nat n :
  (Z.of_nat n <= int64_max)%Z -> int64_to_dim (int64_of_Z (Z.of_nat n)) = n.
Proof.
move=> Hn; rewrite /int64_to_dim Z_of_int64_of_Z ?Nat2Z.id //; lia.
Qed.

Lemma int64_to_dim_le_max d : (Z.of_nat (int64_to_dim d) <= int64_max)%Z.
Proof.
rewrite /int64_to_dim; have := Z_of_int64_le_max d.
by case: (Z_of_int64 d) => [|p|p] //=; rewrite ?positive_nat_Z //; lia.
Qed.

Lemma filterE {T} (p : pred T) (s : seq T) : List.filter p s = filter p s.
Proof. by elim: s => //= x s ->. Qed.

(** * Static dims

    The predicates below work on the exact declared dims of every value: each
    operator says which input dims it accepts and which output dims it
    produces, and a node is well typed when its output names are declared
    with exactly those dims.  Gemm reads its inputs as matrices (the matrix
    view of [mat_dims] above, where a vector is a row and a scalar a 1x1
    matrix) and produces a rank-2 tensor; Relu keeps the dims of its input,
    whatever its rank.  So a graph is only restricted to matrices by the
    nodes that need them. *)

(** The declared dims of a value name, as naturals: an initialiser's own dims,
    otherwise its first declaration.  [None] if the name is undeclared or its
    declaration is not fully static. *)
Definition name_dims (initialisers : seq TensorProto) (decls : seq ValueInfoProto)
  (s : string) : option (seq nat) :=
  if List.find (tensor_has_name s) initialisers is Some t
  then Some (map int64_to_dim (get_dims t))
  else if List.find (fun v => value_name v == Some s) decls is Some v
  then omap (map int64_to_dim) (value_dims v)
  else None.

(** Shape inference for Gemm, as op_gemm computes it: A and B are read as
    matrices (rank at most 2, a vector being a row), transposed as transA and
    transB say, and must agree on the inner dimension; C, if present, must
    broadcast to the result; the result is the rank-2 tensor [N; P]. *)
Definition gemm_out_dims (attrs : seq AttributeProto) (da db : seq nat)
  (dc : option (seq nat)) : option (seq nat) :=
  let: (_, _, tA, tB) := get_gemm_attributes attrs in
  let: (n, k) := trans_dims tA (mat_of_dims da) in
  let: (k', p) := trans_dims tB (mat_of_dims db) in
  let c_ok := if dc is Some dc then
                let: (h, w) := mat_of_dims dc in
                (size dc <= 2)%nat &&
                bcast_ok h w n p
              else true in
  if [&& (size da <= 2)%nat, (size db <= 2)%nat, k == k' & c_ok]
  then Some [:: n; p] else None.

(** The dims a node's outputs have, from the dims of its input names. *)
Definition node_out_dims (shn : string -> option (seq nat)) (n : NodeProto)
  : option (seq nat) :=
  if n is NodeProto.constructor ins _ _ (Some s) _ _ attrs _ _ _ then
    if (s =? """Gemm""")%string then
      match ins with
      | [:: a; b] =>
          if (shn a, shn b) is (Some da, Some db) then gemm_out_dims attrs da db None
          else None
      | [:: a; b; c] =>
          if (shn a, shn b, shn c) is (Some da, Some db, Some dc)
          then gemm_out_dims attrs da db (Some dc) else None
      | _ => None
      end
    else if (s =? """Relu""")%string then
      if ins is [:: a] then shn a else None
    else None
  else None.

(** A node is well typed when its inputs have dims the operator accepts and
    every output name is declared with the dims the operator produces. *)
Definition node_dims_ok (shn : string -> option (seq nat)) (n : NodeProto) : bool :=
  if node_out_dims shn n is Some ds then
    (node_outputs n != [::]) && all (fun o => shn o == Some ds) (node_outputs n)
  else false.

(** A well typed node is a supported operation with the right arity. *)
Lemma node_dims_ok_valid_op shn n : node_dims_ok shn n -> valid_op n.
Proof.
rewrite /node_dims_ok /node_out_dims /valid_op.
case: n => ins outs ? [s|] ? ? attrs ? ? ? //=.
case: ifP => _; first by case: ins => [|a [|b [|c [|? ?]]]].
by case: ifP => // _; case: ins => [|a [|? ?]].
Qed.

Lemma gemm_out_dimsP attrs da db dc ds :
  gemm_out_dims attrs da db dc = Some ds ->
  let: (_, _, tA, tB) := get_gemm_attributes attrs in
  let n := (trans_dims tA (mat_of_dims da)).1 in
  let p := (trans_dims tB (mat_of_dims db)).2 in
  [/\ (size da <= 2)%nat, (size db <= 2)%nat,
      (trans_dims tA (mat_of_dims da)).2 = (trans_dims tB (mat_of_dims db)).1,
      ds = [:: n; p] &
      if dc is Some dc then
        let: (h, w) := mat_of_dims dc in
        (size dc <= 2)%nat &&
        bcast_ok h w n p
      else true].
Proof.
rewrite /gemm_out_dims; case: (get_gemm_attributes attrs) => [[[? ?] tA] tB].
case: (trans_dims tA _) => n k; case: (trans_dims tB _) => k' p /=.
case: dc => [dc|] /=.
- case: ifP => // /and4P [sa sb /eqP kk cok] [<-].
  by split => //; move: cok; case: (mat_of_dims dc).
- by case: ifP => // /and4P [sa sb /eqP kk _] [<-]; split.
Qed.

(** * Inferred dims

    The dims of a value name are the dims its producer gives it: an
    initialiser its own dims, a graph input its declared dims, and a node the
    dims [node_out_dims] computes from its inputs.  Nodes are read in list
    order, which [graph_acyclic] makes a topological order, so the inputs of
    a node are inferred before the node is. *)
Fixpoint infer_dims_rec (env : string -> option (seq nat)) (nodes : seq NodeProto)
  : string -> option (seq nat) :=
  if nodes is n :: ns then
    infer_dims_rec (fun s => if s \in node_outputs n then node_out_dims env n else env s) ns
  else env.

Definition infer_dims (nodes : seq NodeProto) (inputs : seq ValueInfoProto)
  (initialisers : seq TensorProto) : string -> option (seq nat) :=
  infer_dims_rec (name_dims initialisers inputs) nodes.

(** A name no node produces keeps the dims of its declaration. *)
Lemma infer_dims_rec_notin env nodes s :
  s \notin flatten (map node_outputs nodes) -> infer_dims_rec env nodes s = env s.
Proof.
elim: nodes env => //= n ns IH env; rewrite mem_cat negb_or => /andP [sn sns].
by rewrite IH // (negbTE sn).
Qed.

(** In an acyclic graph no node produces the name of a graph input or of an
    initialiser. *)
Lemma graph_acyclic_notin nodes inputs initialisers s :
  graph_acyclic nodes inputs initialisers ->
  s \in (pmap value_name inputs ++ pmap tensor_name initialisers)%SEQ ->
  s \notin flatten (map node_outputs nodes).
Proof.
rewrite /graph_acyclic => /andP [_]; move: (_ ++ _)%SEQ => names.
elim: nodes names => //= n ns IH names /and4P [_ fresh _ ts] sin.
rewrite mem_cat negb_or; apply/andP; split.
  by apply/negP => so; move: (allP fresh _ so); rewrite sin.
by apply: IH ts _; rewrite mem_cat sin orbT.
Qed.

Lemma tensor_has_nameE s t : tensor_has_name s t = (tensor_name t == Some s).
Proof. by case: t => [? ? ? ? ? ? ? [n|] ? ? ? ? ? ? ?] //=; rewrite eq_sym. Qed.

Lemma List_find_none {T} (p : pred T) (xs : seq T) :
  ~~ has p xs -> List.find p xs = None.
Proof. by elim: xs => //= x xs IH; rewrite negb_or => /andP [/negbTE -> /IH]. Qed.

(** Among elements with unique names, [List.find] on a name finds the
    element that has it. *)
Lemma List_find_name {T : eqType} (nm : T -> option string) (p : pred T) (s : string)
  (xs : seq T) (x : T) :
  (forall y, p y = (nm y == Some s)) ->
  uniq (pmap nm xs) -> x \in xs -> nm x = Some s -> List.find p xs = Some x.
Proof.
move=> pE; elim: xs => //= y ys IH U; rewrite in_cons pE => /orP [/eqP -> E|xin E].
  by rewrite E eqxx.
move: U; case E': (nm y) => [s'|] U.
  rewrite /= in U; case: eqP => [[ss']|_]; last by apply: IH => //; case/andP: U.
  by exfalso; case/andP: U => /negP s'n _; apply: s'n; rewrite mem_pmap ss' -E; apply/mapP; exists x.
by case: eqP => [//|_]; exact: IH.
Qed.

(** An initialiser's inferred dims are its own dims. *)
Lemma infer_dims_initialiser nodes inputs initialisers t s :
  graph_acyclic nodes inputs initialisers ->
  t \in initialisers -> tensor_name t = Some s ->
  infer_dims nodes inputs initialisers s = Some (map int64_to_dim (get_dims t)).
Proof.
move=> ac tin ts; have sin : s \in (pmap value_name inputs ++ pmap tensor_name initialisers)%SEQ.
  by rewrite mem_cat; apply/orP; right; rewrite mem_pmap; apply/mapP; exists t.
rewrite /infer_dims (infer_dims_rec_notin _ _ _ (graph_acyclic_notin _ _ _ _ ac sin)).
have U : uniq (pmap tensor_name initialisers).
  by move: ac => /andP [+ _]; rewrite cat_uniq => /and3P [].
by rewrite /name_dims (List_find_name _ _ _ _ _ (tensor_has_nameE s) U tin ts).
Qed.

(** A graph input's inferred dims are its declared dims. *)
Lemma infer_dims_input nodes inputs initialisers i s ds :
  graph_acyclic nodes inputs initialisers ->
  i \in inputs -> value_name i = Some s -> value_dims i = Some ds ->
  infer_dims nodes inputs initialisers s = Some (map int64_to_dim ds).
Proof.
move=> ac iin is_ ds_.
have sin : s \in (pmap value_name inputs ++ pmap tensor_name initialisers)%SEQ.
  by rewrite mem_cat; apply/orP; left; rewrite mem_pmap; apply/mapP; exists i.
rewrite /infer_dims (infer_dims_rec_notin _ _ _ (graph_acyclic_notin _ _ _ _ ac sin)).
have /and3P [U D _] : [&& uniq (pmap value_name inputs),
    ~~ has (mem (pmap value_name inputs)) (pmap tensor_name initialisers) &
    uniq (pmap tensor_name initialisers)].
  by move: ac => /andP [+ _]; rewrite cat_uniq.
have N : ~~ has (tensor_has_name s) initialisers.
  apply/hasPn => t tin; rewrite tensor_has_nameE; apply/negP => /eqP ts.
  have s_init : s \in pmap tensor_name initialisers.
    by rewrite mem_pmap; apply/mapP; exists t.
  have s_in : s \in pmap value_name inputs.
    by rewrite mem_pmap; apply/mapP; exists i.
  by move/negP: D; apply; apply/hasP; exists s.
rewrite /name_dims (List_find_none _ _ N).
by rewrite (List_find_name _ _ _ _ _ (fun _ => erefl) U iin is_) ds_.
Qed.

Lemma tensorProtoSized_pos t :
  tensorProtoSized t -> all (fun x => 0 < int64_to_dim x)%nat (get_dims t).
Proof. by case: t => dims ? ? ? ? ? ? ? ? ? ? ? ? ? ? /andP []. Qed.

(** Positive dims of rank at most 2 are what op_gemm reads as a matrix. *)
Lemma dims_correct_sized_rank dims :
  all (fun x => 0 < int64_to_dim x)%nat dims -> (size dims <= 2)%nat -> dims_correct dims.
Proof.
case: dims => [|h [|w [|? ?]]] //=; rewrite /int64_to_dim.
- by case: (Z_of_int64 h).
- move=> /andP [A /andP [B _]] _; move: A B.
  by case: (Z_of_int64 h) => // ?; case: (Z_of_int64 w).
Qed.

(** * Tensor types of static dims

    The semantics of a vertex is a mathcomp tensor whose dims are the declared
    dims of the vertex's name.  The dims are built from [cons_tuple]s, so a rank-2
    tensor coerces to a matrix and back. *)

(** A dimension as a positive number: [x] if positive, otherwise 1.  It is
    structural, so it computes on closed dims. *)
Definition dim_pos (x : nat) : {posnum nat} :=
  if x is S m then (S m)%:posnat else 1%:posnat.

Definition dimc (x : nat) : nat := (dim_pos x)%:num.

Lemma dimc_id x : (0 < x)%nat -> dimc x = x.
Proof. by case: x. Qed.

Fixpoint pos_tuple (ds : seq nat) : (size ds).-tuple {posnum nat} :=
  match ds as ds0 return (size ds0).-tuple {posnum nat} with
  | [::] => [tuple]
  | d :: ds' => cons_tuple (dim_pos d) (pos_tuple ds')
  end.

(** The tensor dims of a dims list: every entry as a positive number. *)
Definition dims_type (ds : seq nat) : {k : nat & {posnum nat} ^ k} :=
  existT _ (size ds) (finfun_of_tuple (pos_tuple ds)).

Lemma map_pos_tuple ds :
  map (fun q : {posnum nat} => q%:num) (tval (pos_tuple ds)) = map dimc ds.
Proof. by elim: ds => //= d ds ->. Qed.

Lemma dims_type_num ds (i : 'I_(size ds)) :
  (projT2 (dims_type ds) i)%:num = dimc (tnth (in_tuple ds) i).
Proof.
have -> : projT2 (dims_type ds) i = tnth (pos_tuple ds) i.
  by rewrite /dims_type /= /finfun_of_tuple ffunE.
rewrite (tnth_nth 1%:posnat) (tnth_nth 0%nat) /=.
rewrite -(nth_map 1%:posnat (1%:posnat)%:num) ?size_tuple // map_pos_tuple.
by rewrite (nth_map 0%nat).
Qed.

(** Positive dims are the dims of their tensor type. *)
Lemma dims_typeE (ds : seq nat) k (sh : {posnum nat} ^ k) :
  map (fun q : {posnum nat} => q%:num) (tval sh) = ds -> existT _ k sh = dims_type ds.
Proof.
move=> E; have Hk : k = size ds by rewrite -E size_map size_tuple.
subst k; rewrite /dims_type; congr existT.
apply/ffunP => i; apply: val_inj => /=.
change (val (sh i) = (projT2 (dims_type ds) i)%:num).
rewrite dims_type_num.
have -> : tnth (in_tuple ds) i = (sh i)%:num.
  rewrite (tnth_nth 0%nat) -[X in nth _ X _]E (nth_map (sh i)) ?size_tuple //.
  by rewrite -tnth_nth /tuple_of_finfun tnth_mktuple.
rewrite dimc_id //.
by case: (sh i) => v /=; rewrite /Itv.nat_sem /= in_itv /= ?andbT ?ltz_nat.
Qed.

Definition valid_opset (opset : OperatorSetIdProto) : bool :=
match opset with
| OperatorSetIdProto.constructor _ (Some ops) => int64_eq ops (int64_of_Z 23)
| _ => false
end.

(** * Well-formed models

    A model is well formed when its graph is acyclic, every graph output is a
    node of the graph, its inputs, outputs and initialisers are named and
    share one dtype, and the dims of every value are correct for its
    producer and its consumers: every node accepts the dims its inputs are
    given by their producers and gives its outputs the dims it produces, and
    every graph output is declared with the dims its producer gives it.  Dims
    are inferred from producers by [infer_dims], so intermediate values need
    no declaration.  The matrix view of Gemm is a requirement of that
    consumer alone, inside [node_out_dims]; Relu accepts any rank. *)
Definition model_well_formed (m : ModelProto) : bool :=
  if m is ModelProto.constructor _ [:: opset] _ _ _ _ _ (Some graph) _ _ _ _ then
    valid_opset opset &&
  let : GraphProto.constructor nodes _ initialisers _ _ inputs outputs _ _ _ := graph in
  let items := graph_items nodes inputs initialisers in
  let dt := if outputs is o :: _ then value_tensor_type o else None in
  let shn := infer_dims nodes inputs initialisers in
  [&& (** names are unique and every node input is defined before it is used **)
      graph_acyclic nodes inputs initialisers,
      (** every output names exactly one vertex, and that vertex is a node **)
      all (fun x => if value_name x is Some s then
                      if find_vertex items s is [:: node _] then true else false
                    else false) outputs,
      (** inputs and outputs have a supported dtype and positive dims, are named,
          declare their dims, and share one dtype dt **)
      all (fun v => [&& if value_tensor_type v is Some t then t \in supported_types else false,
                        all (fun x => 0 < int64_to_dim x)%nat (odflt [::] (value_dims v)),
                        value_tensor_type v != None, value_tensor_type v == dt,
                        value_name v != None & value_dims v != None]) (inputs ++ outputs),
      (** initialisers are named, have dtype dt, and their data fills their dims **)
      all (fun t => [&& tensor_dtype t == dt, tensorProtoSized t & tensor_name t != None])
          initialisers,
      (** every node accepts the dims its producers give its inputs and gives
          its outputs the dims it produces **)
      all (node_dims_ok shn) nodes,
      (** every output is declared with the dims its producer gives it **)
      all (fun v => if (value_name v, value_dims v) is (Some s, Some ds)
                    then shn s == Some (map int64_to_dim ds) else false) outputs &
      (** our evaluator needs integral alpha and beta on a Gemm over ints **)
      all (fun n => (dt == Some FLOAT_TensorProto) || gemm_int_attrs_ok (get_attributes n)) nodes]
  else false.

Definition well_formed_model (d : NetworkType Elem) : eqType :=
  { m : ModelProto | network_dim_match m d && model_well_formed m}.
