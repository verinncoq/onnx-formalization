(** * The evaluator against the semantics, for a whole model

[onnx_evaluator_correct]: on a well-formed model and user inputs that mean
the semantic inputs, the evaluator succeeds and its outputs mean the
outputs of [interp_model].

The proof is generic in the operators.  What it needs of each operator is
an operator-level contract: on inputs that mean the semantic inputs, the
evaluator's operator succeeds and its output means the semantic output.
The contracts are [relu_correct], [gemm2_correct] and [gemm3_correct] of
[proto_bridge], proved from the morph lemmas on [sized_t]. *)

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
From ONNXFormalization.VNNLIB.ONNX Require Import equivalence proto_bridge.
From ONNXFormalization.ONNXEvaluator Require Import onnx_evaluator.
Import Order.TTheory.
Import Order.DefaultSeqProdOrder.
Import Order.DefaultProdOrder.
Open Scope order_scope.
Import EqNotations.
Open Scope quotient_scope.
Local Open Scope nat_scope.

(** ** The evaluator on one node *)

(** Pointwise relation of two lists. *)
Fixpoint rel2 {A B} (P : A -> B -> Prop) (s : seq A) (t : seq B) : Prop :=
  match s, t with
  | [::], [::] => True
  | a :: s, b :: t => P a b /\ rel2 P s t
  | _, _ => False
  end.

(** What the evaluator does with the values of a node's inputs, as in its
Node case. *)
Definition eval_op (n : NodeProto) (ts : seq TensorProto) : error_option TensorProto :=
  match n with
  | NodeProto_constructor _ _ _ (Some s) _ _ attrs _ _ _ =>
      if String.eqb s """Gemm""" then
        match ts with
        | [:: A; B; C] => gemm A B C attrs
        | [:: A; B] => gemm_two_inputs A B attrs
        | _ => Error "Gemm must have 2-3 inputs"
        end
      else if String.eqb s """Relu""" then
        match ts with
        | [:: A] => op_relu.relu A
        | _ => Error "Relu must have exactly one input"
        end
      else Error "not a supported operation"
  | _ => Error "op_type of NodeProto must be non-empty"
  end.

(** The Node case: once each input is found and evaluated, the node is
[eval_op] of the values. *)
Lemma eval_nodeE k xs items n ts : valid_op n ->
  rel2 (fun t i => exists w, find_vertex items i = [:: w] /\
                             onnx_evaluator_recursive k xs items w = Success t)
       ts (node_inputs n) ->
  onnx_evaluator_recursive k.+1 xs items (node n) = eval_op n ts.
Proof.
case: n => ins outs nm [s|] dom ov attrs doc meta dev //=.
case: (String.eqb s """Gemm""").
  case: ins => [|a [|b [|c [|? ?]]]] //= _; case: ts => [|ta [|tb [|tc [|? ?]]]] //=;
    try by do ![case=> _].
  - by case=> [[wa [-> ->]] [[wb [-> ->]] _]].
  - by case=> [[wa [-> ->]] [[wb [-> ->]] [[wc [-> ->]] _]]].
case: (String.eqb s """Relu""") => //.
case: ins => [|a [|? ?]] //= _; case: ts => [|ta [|? ?]] //=; try by do ![case=> _].
by case=> [[wa [-> ->]] _].
Qed.

(** ** Operators on nodes *)

(** A node is correct when, on input values that mean its semantic inputs,
the evaluator succeeds with a tensor that means the value [interp_node]
binds to the node's outputs. *)
Definition node_correct (n : NodeProto) : Prop :=
  forall (gamma : {fmap string -> {x : Elem & T (denote x)}}) Hv Hin Hok (ts : seq TensorProto),
    rel2 (fun t i => exists2 v, gamma.[? i] = Some v & vrel t v) ts (node_inputs n) ->
    exists t, eval_op n ts = Success t /\
      exists v : {x : Elem & T (denote x)},
        interp_node gamma n Hv Hin Hok = bind_outputs gamma (node_outputs n) (projT2 v) /\
        vrel t v.

(** The value of an input in gamma, by its membership proof. *)
Lemma fnd_valE (gamma : {fmap string -> {x : Elem & T (denote x)}}) s v (Hs : s \in domf gamma) :
  gamma.[? s] = Some v -> gamma.[Hs] = v.
Proof. by rewrite in_fnd => -[]. Qed.

Lemma relu_node_correct ins outs nm dom ov attrs doc meta dev :
  node_correct (NodeProto_constructor ins outs nm (Some """Relu""") dom ov attrs doc meta dev).
Proof.
move=> gamma Hv Hin Hok ts.
case: ins Hv Hin Hok => [|A [|? ?]] //= Hv Hin Hok.
case: ts => [|t [|? ?]] //=; try by do ![case=> _].
case=> [[v Ev Rv] _]; have [t' [E' R']] := relu_correct _ _ Rv.
exists t'; split=> //; exists (existT _ (projT1 v) (interp_relu (projT2 v))); split=> //.
by rewrite (fnd_valE _ _ _ _ Ev).
Qed.

Lemma gemm_node_correct ins outs nm dom ov attrs doc meta dev :
  node_correct (NodeProto_constructor ins outs nm (Some """Gemm""") dom ov attrs doc meta dev).
Proof.
move=> gamma Hv Hin Hok ts.
case: ins Hv Hin Hok => [|A [|B [|C [|? ?]]]] //= Hv Hin Hok.
- case: ts => [|ta [|tb [|? ?]]] //=; try by do ![case=> _].
  case=> [[va Ea Ra] [[vb Eb Rb] _]].
  set HA := proj1 (andP Hin); set HB := proj1 (andP (proj2 (andP Hin))).
  rewrite -(fnd_valE _ _ _ HA Ea) in Ra; rewrite -(fnd_valE _ _ _ HB Eb) in Rb.
  have [t [E R]] := gemm2_correct attrs _ _ (Hok HA HB) _ _ Ra Rb.
  by exists t; split=> //; eexists; split; last exact: R.
- case: ts => [|ta [|tb [|tc [|? ?]]]] //=; try by do ![case=> _].
  case=> [[va Ea Ra] [[vb Eb Rb] [[vc Ec Rc] _]]].
  set HA := proj1 (andP Hin); set HB := proj1 (andP (proj2 (andP Hin))).
  set HC := proj1 (andP (proj2 (andP (proj2 (andP Hin))))).
  rewrite -(fnd_valE _ _ _ HA Ea) in Ra; rewrite -(fnd_valE _ _ _ HB Eb) in Rb.
  rewrite -(fnd_valE _ _ _ HC Ec) in Rc.
  have [t [E R]] := gemm3_correct attrs _ _ _ (Hok HA HB HC) _ _ _ Ra Rb Rc.
  by exists t; split=> //; eexists; split; last exact: R.
Qed.

Lemma rel2_impl {A B} (P Q : A -> B -> Prop) s t :
  (forall a b, P a b -> Q a b) -> rel2 P s t -> rel2 Q s t.
Proof. by move=> PQ; elim: s t => [|a s IH] [|b t] //= [/PQ ? /IH ?]. Qed.

(** ** Gamma and the evaluator, through the nodes *)

Section Model.

Lemma valid_node_correct n : valid_op n -> node_correct n.
Proof.
case: n => ins outs nm [s|] dom ov attrs doc meta dev //=.
case: (String.eqb_spec s """Gemm""") => [-> _|_]; first exact: gemm_node_correct.
by case: (String.eqb_spec s """Relu""") => [-> _|//]; exact: relu_node_correct.
Qed.

Variables (xs : seq TensorProto) (items : seq vertex).

(** Every name bound in gamma is found as one vertex, which the evaluator
evaluates, with any fuel from d on, to a tensor that means its value. *)
Definition env_inv (d : nat) (gamma : {fmap string -> {x : Elem & T (denote x)}}) : Prop :=
  forall s v, gamma.[? s] = Some v ->
    exists w t, [/\ find_vertex items s = [:: w],
                    (forall k, d <= k -> onnx_evaluator_recursive k xs items w = Success t)
                  & vrel t v].

Lemma env_inv_node d gamma n Hv Hin Hok :
  (forall o, o \in node_outputs n -> find_vertex items o = [:: node n]) ->
  env_inv d gamma -> env_inv d.+1 (interp_node gamma n Hv Hin Hok).
Proof.
move=> own inv.
have [ts [Rv Re]] : exists ts,
    rel2 (fun t i => exists2 v, gamma.[? i] = Some v & vrel t v) ts (node_inputs n) /\
    rel2 (fun t i => exists w, find_vertex items i = [:: w] /\
            forall k, d <= k -> onnx_evaluator_recursive k xs items w = Success t) ts (node_inputs n).
  move: Hin; elim: (node_inputs n) => [|i ins IH] /=; first by exists [::].
  case/andP => Hi /IH [ts [R1 R2]].
  have [w [t [F E R]]] := inv _ _ (in_fnd Hi).
  by exists (t :: ts); split; split=> //; [exists gamma.[Hi] => //; exact: in_fnd | exists w].
have [t [Et [[x v] [-> Rt]]]] := valid_node_correct n Hv gamma Hv Hin Hok ts Rv.
move=> s u; rewrite bind_outputs_fnd; case: ifP => [so [<-] | _ /inv [w [t' [F E R]]]].
- exists (node n), t; split=> //; first exact: own.
  case=> [//|k] dk; rewrite (eval_nodeE _ _ _ _ ts Hv) //.
  by apply: rel2_impl Re => a b [w [F E]]; exists w; split=> //; exact: E.
- by exists w, t'; split=> // k dk; apply: E; exact: ltnW.
Qed.

Lemma env_inv_nodes dt shn defined gamma ns Hts Hd Hi ok d :
  (forall n, n \in ns -> forall o, o \in node_outputs n -> find_vertex items o = [:: node n]) ->
  env_inv d gamma ->
  env_inv (d + size ns) (sval (interp_nodes dt shn defined gamma ns Hts Hd Hi ok)).
Proof.
elim: ns defined gamma Hts Hd Hi ok d => [|n ns IH] defined gamma Hts Hd Hi ok d own inv /=.
  by rewrite addn0.
rewrite addnS -addSn; apply: IH; first by move=> m mi; apply: own; rewrite in_cons mi orbT.
by apply: env_inv_node => //; apply: own; exact: mem_head.
Qed.

End Model.

(** ** The start of the graph: inputs and initialisers *)

Lemma graph_items_uniq nodes inps inits : graph_acyclic nodes inps inits ->
  uniq (flatten (map vnames (graph_items nodes inps inits))).
Proof. by case/andP => ub ts; rewrite vnames_items; exact: topo_sorted_uniq. Qed.

(** The user inputs given for the graph inputs mean the semantic inputs:
each named input has exactly one user tensor of its name, which means it. *)
Definition inputs_mean {inps : seq ValueInfoProto}
  (Hv : forall i : 'I_(size inps), value_info_ok (tnth (in_tuple inps) i))
  (xs : seq TensorProto)
  (X : {dffun forall i : 'I_(size inps), value_info_tensor (tnth (in_tuple inps) i) (Hv i)}) : Prop :=
  forall i nm, value_name (tnth (in_tuple inps) i) = Some nm ->
    exists2 t, filter (tensor_has_name nm) xs = [:: t] & vrel t (value_info_elem _ (Hv i) (X i)).

Lemma env_inv_initial xs nodes inps inits Hn Hv X H :
  graph_acyclic nodes inps inits -> @inputs_mean inps Hv xs X ->
  env_inv xs (graph_items nodes inps inits) 1 (@inputs_fmap inps Hn Hv X (inits_fmap inits H)).
Proof.
move=> ac Xok s v /inputs_fmap_fnd [[i [nm ->]] | /inits_fmap_fnd [t [tin tnm [Ht ->]]]].
- set vi := tnth (in_tuple inps) i.
  have [t Ft Rt] := Xok i s nm.
  exists (input vi), t; split=> //.
  + apply: find_vertex_uniq; first exact: graph_items_uniq.
      by rewrite mem_graph_items_input; exact: mem_tnth.
    by rewrite /vi /= nm inE.
  + case=> [//|k] _; move: nm; rewrite /vi; case: (tnth _ i) => [[nm'|] ? ? ?] //= [->].
    by rewrite filterE Ft.
- exists (tensor t), t; split=> //; last by exists Ht.
  + apply: find_vertex_uniq; first exact: graph_items_uniq.
      by rewrite mem_graph_items_tensor.
    by rewrite /= tnm inE.
  + by case.
Qed.

(** ** Reading an output back through its declared type *)

(** Casting a value along an equality of element types and of shapes, and
packing it again, gives the value back. *)
Lemma existT_cast (x y : Elem) (Ex : x = y) (p q : {k : nat & {posnum nat} ^ k}) (Es : p = q)
  (tt : 'nT[denote x]_(projT2 p)) :
  existT (fun x : Elem => T (denote x)) y
    (existT _ (projT1 q) (existT _ (projT2 q)
       (ecast r ('nT[denote y]_(projT2 r)) Es (ecast z ('nT[denote z]_(projT2 p)) Ex tt))))
  = existT _ x (existT _ (projT1 p) (existT _ (projT2 p) tt)).
Proof. by case: y / Ex; case: q / Es. Qed.

Lemma value_type_elem_of o ods H v Ht Hd :
  value_type_elem o ods H (value_type_of o ods H v Ht Hd) = v.
Proof.
case: o ods H Ht Hd => [t|] [ds|] H Ht Hd;
  [ | by have /and3P [_ _] := H; rewrite eqxx | by have /and3P [] := H | by have /and3P [] := H].
rewrite /value_type_elem /value_type_of.
case: v Ht Hd => x [k [us tt]] /= Ht Hd.
exact: (existT_cast x _ _ (existT _ k us) (existT _ (size ds) (value_type_shape ds))).
Qed.

Lemma value_info_elem_of o Ho v Ht Hd :
  value_info_elem o Ho (value_info_of o Ho v Ht Hd) = v.
Proof. exact: value_type_elem_of. Qed.

(** ** Fuel *)

Lemma valid_op_inputs n : valid_op n -> 0 < size (node_inputs n).
Proof.
case: n => ins ? ? [s|] ? ? ? ? ? ? //=.
by case: (String.eqb s _); [|case: (String.eqb s _)] => //; case: ins.
Qed.

(** A graph with a node has an input or an initialiser, so there is fuel for
one more step than there are nodes. *)
Lemma graph_fuel nodes inps inits :
  graph_acyclic nodes inps inits -> all valid_op nodes -> nodes != [::] ->
  (size nodes).+1 <= size (graph_items nodes inps inits).
Proof.
case/andP => _; case: nodes => // n ns /= /and4P [Hin _ _ _] /andP [vn _] _.
rewrite /graph_items rev_is_rev !size_cat !size_map size_rev /= -addn1 leq_add2l.
have := valid_op_inputs n vn; case: (node_inputs n) Hin => //= i _ /andP [iin _] _.
have : 0 < size (pmap value_name inps ++ pmap tensor_name inits) by case: (pmap value_name inps ++ pmap tensor_name inits)%SEQ iin.
rewrite size_cat; move/leq_trans; apply; apply: leq_add.
- by rewrite size_pmap count_size.
- by rewrite size_pmap count_size.
Qed.

(** The fuel the evaluator gives an output's vertex is enough. *)
Lemma fuel_ok nodes inps inits s w :
  graph_acyclic nodes inps inits -> all valid_op nodes ->
  find_vertex (graph_items nodes inps inits) s = [:: w] ->
  1 + size nodes <= size (graph_items nodes inps inits).
Proof.
move=> ac va F; case: (altP (nodes =P [::])) => [n0|nn]; last exact: graph_fuel.
by move: (finds_in F); rewrite n0; case: (graph_items _ _ _).
Qed.

(** ** The outputs *)

Lemma list_eo_rel {A B} (f : A -> error_option B) (l : seq A) :
  (forall a, List.In a l -> isSuccess (f a)) ->
  exists ys, escapeSequenceExtractor.list_error_option_to_error_option_list (ListDef.map f l)
             = Success ys /\ rel2 (fun y a => f a = Success y) ys l.
Proof.
elim: l => [|a l IH] H /=; first by exists [::].
have [ys [-> R]] := IH (fun b bin => H b (or_intror bin)).
by case E: (f a) (H a (or_introl erefl)) => [y|] //= _; exists (y :: ys).
Qed.

Lemma rel2_size {A B} (P : A -> B -> Prop) s t : rel2 P s t -> size s = size t.
Proof. by elim: s t => [|a s IH] [|b t] //= [_ /IH ->]. Qed.

Lemma rel2_nth {A B} (P : A -> B -> Prop) s t a0 b0 i :
  rel2 P s t -> i < size t -> P (nth a0 s i) (nth b0 t i).
Proof. by elim: s t i => [|a s IH] [|b t] [|i] //= [Pab R] Hi; last exact: IH. Qed.

(** The evaluator on a model with the supported opset: each graph output's
vertex, with one step of fuel per vertex and one more. *)
Lemma onnx_evaluatorE ir opd opv pn pv dom mv doc nodes nm inits sp ds inps outs vi qa mp meta tr fs cfg xs :
  int64_eq opv (int64_of_Z 23) ->
  onnx_evaluator (ModelProto_constructor ir [:: OperatorSetIdProto_constructor opd (Some opv)] pn pv dom mv doc
                    (Some (GraphProto_constructor nodes nm inits sp ds inps outs vi qa mp)) meta tr fs cfg) xs
  = escapeSequenceExtractor.list_error_option_to_error_option_list
      (ListDef.map (onnx_evaluator_recursive (size (graph_items nodes inps inits)).+1 xs
                      (graph_items nodes inps inits))
                   (ListDef.map output outs)).
Proof.
move=> Hop; rewrite /onnx_evaluator; cbv beta iota zeta; rewrite Hop.
by rewrite /graph_items length_size !listmap_map !app_cat.
Qed.

(** * The evaluator against the semantics *)

Section Correctness.

(** One output: the evaluator evaluates its vertex to a tensor that means
the value [interp_model] gives it. *)
Lemma output_correct ir opd opv pn pv dom mv doc nodes nm inits sp ds inps outs vi qa mp meta tr fs cfg
  (M := ModelProto_constructor ir [:: OperatorSetIdProto_constructor opd opv] pn pv dom mv doc
          (Some (GraphProto_constructor nodes nm inits sp ds inps outs vi qa mp)) meta tr fs cfg)
  (Hm : model_well_formed M) xs inputs (i : 'I_(size outs)) :
  inputs_mean (fun i => input_value_info_ok Hm (mem_tnth i (in_tuple (graph_inputs M)))) xs inputs ->
  exists t, onnx_evaluator_recursive (size (graph_items nodes inps inits)).+1 xs
              (graph_items nodes inps inits) (output (tnth (in_tuple outs) i)) = Success t /\
            vrel t (value_info_elem _ _ (interp_model M Hm inputs i)).
Proof.
move=> Xok; rewrite /interp_model ffunE value_info_elem_of.
set G := sval _.
have va : all valid_op nodes.
  by apply/allP => n /(allP (model_dims Hm)); exact: node_dims_ok_valid_op.
have inv : env_inv xs (graph_items nodes inps inits) (1 + size nodes) G.
  apply: env_inv_nodes; last by apply: env_inv_initial; [exact: (model_acyclic Hm) | exact: Xok].
  move=> n nin o oin; apply: (acyclic_at_owns _ oin); apply: (graph_acyclic_at _ (model_acyclic Hm)).
  by rewrite mem_graph_items_node.
set Hs := gamma_ok_mem _ _ _.
have [w [t [F Ew R]]] := inv _ _ (in_fnd Hs).
exists t; split=> //.
have fuel := fuel_ok _ _ _ _ _ (model_acyclic Hm) va F.
move: (output_value_named _ _) F; case: (tnth _ i) => [[s|] ? ? ?] Hn //= F.
by rewrite -/(find_vertex _ s) F; exact: Ew.
Qed.

Theorem onnx_evaluator_correct (m : ModelProto) (Hm : model_well_formed m) (xs : seq TensorProto)
  inputs :
  inputs_mean (fun i => input_value_info_ok Hm (mem_tnth i (in_tuple (graph_inputs m)))) xs inputs ->
  exists ts : (size (graph_outputs m)).-tuple TensorProto,
    onnx_evaluator m xs = Success (val ts) /\
    forall i, vrel (tnth ts i) (value_info_elem _ _ (interp_model m Hm inputs i)).
Proof.
case: m Hm inputs => ir [|[opd [opv|]] [|? ?]] pn pv dom mv doc [[nodes nm inits sp ds inps outs vi qa mp]|]
  meta tr fs cfg Hm; try by move: Hm; rewrite /model_well_formed /=.
move=> inputs Xok.
have Hop : valid_opset (OperatorSetIdProto_constructor opd (Some opv)) by case/andP: (Hm).
set items := graph_items nodes inps inits.
have [ys [Eys R]] : exists ys,
    escapeSequenceExtractor.list_error_option_to_error_option_list
      (ListDef.map (onnx_evaluator_recursive (size items).+1 xs items) (ListDef.map output outs)) = Success ys /\
    rel2 (fun y a => onnx_evaluator_recursive (size items).+1 xs items a = Success y) ys (ListDef.map output outs).
  apply: list_eo_rel => a /List.in_map_iff [o [<- /In_mem /tnth_index [i ->]]].
  by have [t [-> _]] := output_correct _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hm _ _ i Xok.
have sz : size ys == size outs by rewrite (rel2_size _ _ _ R) listmap_map size_map.
exists (Tuple sz); split; first by rewrite onnx_evaluatorE.
move=> i; have [t [Et Rt]] := output_correct _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hm _ _ i Xok.
have := rel2_nth _ _ _ t (output (tnth (in_tuple outs) i)) i R.
have -> : nth (output (tnth (in_tuple outs) i)) (ListDef.map output outs) i = output (tnth (in_tuple outs) i).
  by rewrite listmap_map (nth_map (tnth (in_tuple outs) i)) // -(tnth_nth _ (in_tuple outs)).
rewrite listmap_map size_map Et => /(_ (ltn_ord i)) [E].
by rewrite (tnth_nth t) /= -E.
Qed.

End Correctness.
