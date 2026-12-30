Set Warnings "-notation-overridden,-ambiguous-paths".
From mathcomp Require Import boot algebra order.
From mathcomp Require Import interval_inference tensor.
From HB Require Import structures.
From Stdlib Require Import Strings.String JMeq.
From ONNXFormalization.VNNLIB.ONNX Require Import Syntax.

Open Scope ring_scope.

(* Strings are an eqType via String.eqb, so names compare with == below. *)
HB.instance Definition _ := hasDecEq.Build string String.eqb_spec.

Definition Name : Set := string.
Identity Coercion Name_to_string : Name >-> string.
#[warnings="-redundant-canonical-projection"]
HB.instance Definition _ := Equality.copy Name string.

Section Decls.
Context {n : NetworkTheorySyntax}.

Record InputDeclaration : Type :=
  declareInput {
      inputName : Name;
      inputType : TensorType (ElementType n)
    }.

Definition InputDeclarationEq : rel InputDeclaration :=
  fun d1 d2 =>
match d1, d2 with
| declareInput inputName1 inputType1,
  declareInput inputName2 inputType2 =>
    (inputName1 == inputName2) && (inputType1 == inputType2)
end.

Lemma InputDeclarationEqP : Equality.axiom InputDeclarationEq.
Proof.
move=> d1 d2.
apply: (iffP idP).
case: d1.
case: d2 => // n1 t1 n2 t2.
by rewrite /InputDeclarationEq => /andP [] /eqP -> /eqP ->.
move=> <-.
case: d1 => n1 t1.
rewrite /InputDeclarationEq.
apply/andP.
by split.
Qed.

HB.instance Definition _ := hasDecEq.Build InputDeclaration InputDeclarationEqP.

Record HiddenDeclaration : Type :=
  declareHidden {
      hiddenName : Name;
      hiddenType : TensorType (ElementType n);
      nodeOutputName : NodeOutputName n
    }.
    
Definition HiddenDeclarationEq : rel HiddenDeclaration :=
  fun d1 d2 =>
    match d1, d2 with
    | declareHidden hiddenName1 hiddenType1 nodeOutputName1,
      declareHidden hiddenName2 hiddenType2 nodeOutputName2 =>
        [&& (hiddenName1 == hiddenName2),
          hiddenType1 == hiddenType2 &
          nodeOutputName1 == nodeOutputName2]
    end.

Lemma HiddenDeclarationEqP : Equality.axiom HiddenDeclarationEq.
Proof.
move=> d1 d2.
apply: (iffP idP).
case: d1.
case: d2 => // n1 t1 nn1 n2 t2 nn2.
by rewrite /InputDeclarationEq => /and3P [] /eqP -> /eqP -> /eqP ->.
move=> <-.
case: d1 => n1 t1 nn1.
rewrite /InputDeclarationEq.
apply/and3P.
by split.
Qed.

HB.instance Definition _ := hasDecEq.Build HiddenDeclaration HiddenDeclarationEqP.

Record OutputDeclaration : Type :=
  declareOutput {
      outputName : Name;
      outputType : TensorType (ElementType n)
    }.

Definition OutputDeclarationEq : rel OutputDeclaration :=
  fun d1 d2 =>
match d1, d2 with
| declareOutput outputName1 outputType1,
  declareOutput outputName2 outputType2 =>
    (outputName1 == outputName2) && (outputType1 == outputType2)
end.

Lemma OutputDeclarationEqP : Equality.axiom OutputDeclarationEq.
Proof.
move=> d1 d2.
apply: (iffP idP).
case: d1.
case: d2 => // n1 t1 n2 t2.
by rewrite /OutputDeclarationEq => /andP [] /eqP -> /eqP ->.
move=> <-.
case: d1 => n1 t1.
rewrite /OutputDeclarationEq.
apply/andP.
by split.
Qed.

HB.instance Definition _ := hasDecEq.Build OutputDeclaration OutputDeclarationEqP.

Inductive NetworkEquivalence : Set :=
| none : NetworkEquivalence
| equal_to : Name -> NetworkEquivalence
| isomorphic_to : Name -> NetworkEquivalence.

Definition NetworkEquivalenceEq : rel NetworkEquivalence :=
  fun n1 n2 =>
    match n1, n2 with
    | none, none => true
    | equal_to name1, equal_to name2 => (name1 == name2)
    | isomorphic_to name1, isomorphic_to name2 => (name1 == name2)
    | _, _ => false
    end.

Definition NetworkEquivalenceEqP : Equality.axiom NetworkEquivalenceEq.
Proof.
move=>x y.
apply: (iffP idP).
case: x;
case: y => //=;
by move=> n' m => /eqP ->.
move=> ->.
by case: y => //=.
Qed.

HB.instance Definition _ := hasDecEq.Build NetworkEquivalence NetworkEquivalenceEqP.

Record NetworkDeclaration : Type :=
  declareNetwork {
      networkName : Name;
      inputDeclarations : seq1 InputDeclaration;
      hiddenDeclarations : seq HiddenDeclaration;
      outputDeclarations : seq1 OutputDeclaration;
      equivalence : NetworkEquivalence
  }.

Definition NetworkDeclarationEq : rel NetworkDeclaration :=
  fun n1 n2 =>
match n1, n2 with
| declareNetwork networkName1 inputDeclarations1
    hiddenDeclarations1 outputDeclarations1 equivalence1,
  declareNetwork networkName2 inputDeclarations2
    hiddenDeclarations2 outputDeclarations2 equivalence2 =>
    [&& (networkName1 == networkName2),
      inputDeclarations1 == inputDeclarations2,
      hiddenDeclarations1 == hiddenDeclarations2,
      outputDeclarations1 == outputDeclarations2 &
      equivalence1 == equivalence2]
end.

Lemma NetworkDeclarationEqP : Equality.axiom NetworkDeclarationEq.
Proof.
move=> d1 d2.
apply: (iffP idP).
case: d1.
case: d2 => //.
move=> n1 i1 h1 o1 e1 n2 i2 h2 o2 e2.
rewrite /NetworkDeclarationEq => /and5P [] /eqb_spec ->.
by repeat move=> /eqP ->.
move=> <-.
case: d1 => n1 i1 h1 o1 e1.
rewrite /NetworkDeclarationEq.
apply/and5P.
by split.
Qed.

HB.instance Definition _ := hasDecEq.Build NetworkDeclaration NetworkDeclarationEqP.

Definition typeOfInputs (d : NetworkDeclaration) : InputTypes (ElementType n) :=
  map1 inputType (inputDeclarations d).

Definition typeOfHiddenNodes (d : NetworkDeclaration) : HiddenNodeTypes (ElementType n) :=
  map hiddenType (hiddenDeclarations d).

Definition typeOfOutputs (d : NetworkDeclaration) : OutputTypes (ElementType n) :=
  map1 outputType (outputDeclarations d).

Definition typeOfNetwork (d : NetworkDeclaration) : NetworkType (ElementType n) :=
  networkType _ (typeOfInputs d) (typeOfOutputs d).

Definition NetworkDeclarations := seq NetworkDeclaration.
Identity Coercion NetworkDeclarations_to_seq : NetworkDeclarations >-> seq.

Definition NetworkPredicate := NetworkDeclaration -> bool.

Definition HasInputDeclarationMatching (type : TensorType (ElementType n)) :
  NetworkPredicate :=
  fun network : NetworkDeclaration => type \in (typeOfInputs network).

Definition HasHiddenDeclarationMatching (type : TensorType (ElementType n)) :
  NetworkPredicate :=
  fun network : NetworkDeclaration => type \in (typeOfHiddenNodes network).

Definition HasOutputDeclarationMatching (type : TensorType (ElementType n)) :
  NetworkPredicate :=
  fun network : NetworkDeclaration => type \in (typeOfOutputs network).

Definition HiddenNodePairCompatible (h1 h2 : HiddenDeclaration) : bool :=
  (nodeOutputName h1 != nodeOutputName h2) && (hiddenType h1 == hiddenType h2).

Record ValidEqualToTarget (name : Name) (d target : NetworkDeclaration) : Prop :=
  validEqualTo {
      targetIsNotAnEquivalence : equivalence target = none;
      targetTypesMatch : NetworkTypesMatch (typeOfNetwork d) (typeOfNetwork target);
      targetNamesMatch : name = networkName target;
      targetHiddenNodesCompatible :
      ((size (hiddenDeclarations d)) == (size (hiddenDeclarations target)))
      && all (uncurry HiddenNodePairCompatible)
           (zip (hiddenDeclarations d) (hiddenDeclarations target))
    }.

Definition is_valid_equal_to_target (name : Name) (d target : NetworkDeclaration) : bool :=
  [&& (equivalence target == none),
    NetworkTypesMatch (typeOfNetwork d) (typeOfNetwork target),
    (name == networkName target),
    size (hiddenDeclarations d) == size (hiddenDeclarations target) &
     all (uncurry HiddenNodePairCompatible)
       (zip (hiddenDeclarations d) (hiddenDeclarations target))].

Lemma ValidEqualToTargetP  name d target :
  reflect (ValidEqualToTarget name d target) (is_valid_equal_to_target name d target).
Proof.
apply: (iffP idP) => [ /and5P [H1 H2 H3 H4 H5] | [H1 H2 H3 /andP [H4 H5]]].
  split => //.
  - by apply/eqP.
  - by apply/eqP.
  - apply/andP.
    by split.
apply/and5P.
split => //.
by apply/eqP.
by apply/eqP.
Qed.

(* TODO: Drop to bool *)
Record ValidIsomorphicToTarget (name : Name) (d target : NetworkDeclaration) : Prop :=
  validIsomorphicTo {
      targetIsNotAnEquivalence' : equivalence target = none;
      targetShapesMatch : NetworkShapesMatch (typeOfNetwork d) (typeOfNetwork target);
      targetNamesMatch' : name = networkName target
    }.

Definition is_valid_isomorphic_to_target (name : Name)
  (d target : NetworkDeclaration) : bool :=
  [&& (equivalence target == none),
    NetworkShapesMatch (typeOfNetwork d) (typeOfNetwork target) &
    (name == networkName target)].

Lemma ValidIsomorphicToTargetP name d target :
  reflect (ValidIsomorphicToTarget name d target) (is_valid_isomorphic_to_target name d target).
Proof.
apply: (iffP idP) => [ /and3P [H1 H2 H3] | [H1 H2 H3] ].
split => //.
by apply/eqP.
by apply/eqP.
apply/and3P.
split => //.
by apply/eqP.
by apply/eqP.
Qed.

Inductive ValidNetworkEquivalence (G : NetworkDeclarations)
  (d : NetworkDeclaration)
  : NetworkEquivalence -> Prop :=
| valid_none : ValidNetworkEquivalence G d none
| valid_equal_to : forall {name}, has (is_valid_equal_to_target name d) G ->
                       ValidNetworkEquivalence G d (equal_to name)
| valid_isomorphic_to : forall {name}, has (is_valid_isomorphic_to_target name d) G ->
                            ValidNetworkEquivalence G d (isomorphic_to name).

Definition is_valid_network_equivalence (G : NetworkDeclarations) (d : NetworkDeclaration) : NetworkEquivalence -> bool :=
  fun e =>
match e with
| none => true
| equal_to name => has (is_valid_equal_to_target name d) G
| isomorphic_to name =>
    has (is_valid_isomorphic_to_target name d) G
end.

Lemma ValidNetworkEquivalenceP (G : NetworkDeclarations) (d : NetworkDeclaration)
  (e : NetworkEquivalence) :
  reflect (ValidNetworkEquivalence G d e) (is_valid_network_equivalence G d e).
Proof.
apply: (iffP idP).
case: e => name //=;
by constructor.
by case.
Qed.

Fixpoint ValidNetworkEquivalences (ds : NetworkDeclarations) : bool :=
  match ds with
  | [::] => true
  | d :: ds' => is_valid_network_equivalence ds d (equivalence d)
             && ValidNetworkEquivalences ds'
  end.

Definition TensorVariableType :=
  NetworkDeclarations -> TensorType (ElementType n) -> eqType.

Definition InputVariable : TensorVariableType :=
  fun G T => {i : 'I_(size G) &
                 {j : 'I_(size (typeOfInputs (tnth (in_tuple G) i))) |
                   tnth (in_tuple (typeOfInputs (tnth (in_tuple G) i))) j == T}}.

  Definition HiddenVariable : TensorVariableType :=
    fun G T => {i : 'I_(size G) &
                   {j : 'I_(size (hiddenDeclarations (tnth (in_tuple G) i))) |
                     hiddenType (tnth (in_tuple (hiddenDeclarations (tnth (in_tuple G) i))) j) == T}}.

Definition OutputVariable : TensorVariableType :=
  fun G T => {i : 'I_(size G) &
                 {j : 'I_(size (typeOfOutputs (tnth (in_tuple G) i))) |
                   tnth (in_tuple (typeOfOutputs (tnth (in_tuple G) i ))) j == T}}.

Record ElementVariable (TensorVariable : TensorVariableType)
                       (G : NetworkDeclarations)
                       (t : ElementType n) :=
  elementVar {
      shape : {k : nat & {posnum nat}^k} ;  (* ^ k}; *)
      node : TensorVariable G (tensorType _ t shape);
      indices : 'I_(\prod_(i < projT1 shape) ((projT2 shape) i)%:posnum)
    }.

Definition InputElementVariable : NetworkDeclarations -> ElementType n -> Type :=
  ElementVariable InputVariable.

Definition HiddenElementVariable : NetworkDeclarations -> ElementType n -> Type :=
  ElementVariable HiddenVariable.

Definition OutputElementVariable : NetworkDeclarations -> ElementType n -> Type :=
  ElementVariable OutputVariable.

(* TODO: Update tensor library and replace with [dims] notation *)
(* This didnt work *)
Local Notation "[ 'dims' ]" := (finfun_of_tuple [tuple]).
Definition NumericLiteral (t : ElementType n) : eqType :=
  TheoryTensor n (tensorType _ t (existT _ 0 [dims])).

Inductive ArithExpr (G : NetworkDeclarations) (t : ElementType n) :=
| constant : NumericLiteral t -> ArithExpr G t
| negate : ArithExpr G t -> ArithExpr G t
| inputVar : InputElementVariable G t -> ArithExpr G t
| hiddenVar : HiddenElementVariable G t -> ArithExpr G t
| outputVar : OutputElementVariable G t -> ArithExpr G t
| add : ArithExpr G t -> seq (ArithExpr G t) -> ArithExpr G t
| sub : ArithExpr G t -> seq (ArithExpr G t) -> ArithExpr G t
| mul : ArithExpr G t -> seq (ArithExpr G t) -> ArithExpr G t.

Inductive CompExpr (G : NetworkDeclarations) (t : ElementType n) :=
| greaterThan : ArithExpr G t -> ArithExpr G t -> CompExpr G t
| lessThan : ArithExpr G t -> ArithExpr G t -> CompExpr G t
| greaterEqual : ArithExpr G t -> ArithExpr G t -> CompExpr G t
| lessEqual : ArithExpr G t -> ArithExpr G t -> CompExpr G t
| notEqual : ArithExpr G t -> ArithExpr G t -> CompExpr G t
| equal : ArithExpr G t -> ArithExpr G t -> CompExpr G t.

Inductive BoolExpr (G : NetworkDeclarations) :=
| literal : bool -> BoolExpr G
| comparason : forall {t}, CompExpr G t -> BoolExpr G
| and : BoolExpr G -> seq (BoolExpr G) -> BoolExpr G
| or : BoolExpr G -> seq (BoolExpr G) -> BoolExpr G.
(* TODO: For these, I would prefer to use seq1, but I get an error I dont understand *)

Inductive Assertion (G : NetworkDeclarations) : Type :=
| assert : BoolExpr G -> Assertion G.

Record Query : Type :=
  query {
      networks : NetworkDeclarations;
      assertions : seq (Assertion networks);
      equivalences : ValidNetworkEquivalences networks;
    }.

Definition CorrespondingHiddenNode
  {y} (model : Model n y) (h : HiddenDeclaration) : Type :=
  NodeOutput n model (nodeOutputName h) (hiddenType h).

Record NetworkImplementation (d : NetworkDeclaration) : Type :=
  networkImplementation {
      model : Model n (typeOfNetwork d);
      hiddenNodeMapping : forall i : 'I_(size (hiddenDeclarations d)),
        CorrespondingHiddenNode model (tnth (in_tuple (hiddenDeclarations d)) i);
    }.

Definition NetworkImplementations (G : NetworkDeclarations) : Type :=
  forall i : 'I_(size G), NetworkImplementation (tnth (in_tuple G) i).

Definition ModelsEqual {name : Name} {d1 d2 : NetworkDeclaration}
  (current : NetworkImplementation d1)
  (pair : NetworkImplementation d2 * ValidEqualToTarget name d1 d2)
  : bool :=
  Syntax.equal (model d1 current) (targetTypesMatch _ _ _ pair.2) (model d2 pair.1).

Definition ModelsIsomorphic {name : Name} {d1 d2 : NetworkDeclaration}
  (current : NetworkImplementation d1)
  (pair : NetworkImplementation d2 * ValidIsomorphicToTarget name d1 d2)
  : bool := iso n (model d1 current) (targetShapesMatch _ _ _ pair.2) (model d2 (fst pair)).

Definition NetworkImplementationsP {x xs} (I : NetworkImplementations (x :: xs)) :
  NetworkImplementation x * NetworkImplementations xs :=
  (I ord0,
   fun j => eq_rect _ NetworkImplementation (I (fintype.lift ord0 j)) _
     (etrans (tnth_nth x (in_tuple (x :: xs)) (fintype.lift ord0 j))
             (esym (tnth_nth x (in_tuple xs) j)))).

Definition ModelsEquivalent {G} {d} (models : NetworkImplementations G)
  (i : NetworkImplementation d) {e : NetworkEquivalence} :
  is_valid_network_equivalence G d e -> bool :=
  match e return is_valid_network_equivalence G d e -> bool with
  | none => fun _ => true
  | equal_to name => fun H =>
                      let Q := is_valid_equal_to_target name d in
                      let j := Ordinal (etrans (esym (has_find Q G)) H) in
                      let t := tnth (in_tuple G) j in
                      let Qt : Q t := eq_ind_r Q (nth_find t H) (tnth_nth t (in_tuple G) j) in
                      ModelsEqual i (models j, ValidEqualToTargetP _ _ _ Qt)
  | isomorphic_to name => fun H =>
                           let Q := is_valid_isomorphic_to_target name d in
                           let j := Ordinal (etrans (esym (has_find Q G)) H) in
                           let t := tnth (in_tuple G) j in
                           let Qt : Q t := eq_ind_r Q (nth_find t H) (tnth_nth t (in_tuple G) j) in
                           ModelsIsomorphic i (models j, ValidIsomorphicToTargetP _ _ _ Qt)
  end.

(* At every position of the equivalence telescope, the declared equivalence *)
(* holds of the corresponding model, relative to the models of the          *)
(* remaining declarations.                                                  *)
(* A network with an equivalence is never its own target, so the target of *)
(* the head is always found in the tail.                                    *)
Lemma valid_equivalence_tail {G : NetworkDeclarations} {d : NetworkDeclaration} :
  is_valid_network_equivalence (d :: G) d (equivalence d) ->
  is_valid_network_equivalence G d (equivalence d).
Proof.
case E: (equivalence d) => [//|name|name] /=.
- by rewrite /is_valid_equal_to_target E.
- by rewrite /is_valid_isomorphic_to_target E.
Qed.

Fixpoint ImplementationsRespectEquivalences {G : NetworkDeclarations} :
  ValidNetworkEquivalences G -> NetworkImplementations G -> bool :=
  match G return ValidNetworkEquivalences G -> NetworkImplementations G -> bool with
  | [::] => fun _ _ => true
  | d :: G' => fun es I =>
      let: (i, I') := NetworkImplementationsP I in
      let: conj e es' := andP es in
      ModelsEquivalent I' i (e := equivalence d)
        (valid_equivalence_tail e)
      && ImplementationsRespectEquivalences es' I'
  end.

Record QueryModels (q : Query) : Type :=
  queryModels {
      networkImplementations : NetworkImplementations (networks q);
      implementationsRespectEquivalences : @ImplementationsRespectEquivalences _ (equivalences q) networkImplementations
    }.

(* Logically, this is not a predicate *)
Definition InputAssignment (d : NetworkDeclaration) : Type :=
  forall i : 'I_(size (typeOfInputs d)),
    TheoryTensor n (tnth (in_tuple (typeOfInputs d)) i).

Definition InputAssignments (ds : NetworkDeclarations) : Type :=
  forall i : 'I_(size ds), InputAssignment (tnth (in_tuple ds) i).

End Decls.
