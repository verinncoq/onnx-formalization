From HB Require Import structures.
From Stdlib Require Import Strings.String.
From Stdlib Require Import Lists.List. Import ListNotations.
From Stdlib Require Import ZArith.
From mathcomp Require Import tuple.
(* see https://github.com/rocq-prover/stdlib/blob/master/theories/Vectors/Vector.v *)

From Flocq Require Import Bits.

From ONNXFormalization.External Require Export error_option.
From ONNXFormalization.ONNXEvaluator Require Export valid_types.

Record tensor (R : Type) := Tensor { tdims : list int64; tdata : list R }.
Arguments Tensor {R}. Arguments tdims {R}. Arguments tdata {R}.

Definition ebind {A B} (m : error_option A) (f : A -> error_option B)
  : error_option B :=
  match m with Success a => f a | Error e => Error e end.
Notation "x <- m ;; k" := (ebind m (fun x => k))
                           (at level 61, m at next level, right associativity).

Definition emap {A B} (f : A -> B) (m : error_option A) : error_option B :=
match m with
| Success x => Success (f x)
| Error x => Error x
end.

Definition dispatch (dt : option int32) : error_option validType :=
  match option_map Z_of_int32 dt with
  | Some 1%Z => Success (ValidType.clone float32 _)
  | Some 6%Z => Success (ValidType.clone int32 _)
  | Some 7%Z => Success (ValidType.clone int64 _)
  | Some _ => Error "Tensor Datatype must either be float32, int32 or int64"
  | None   => Error "Tensor must have a given Datatype"
  end.

Definition same_dtype (a b : option int32) : bool :=
  match a, b with
  | Some x, Some y => Z.eqb (Z_of_int32 x) (Z_of_int32 y)
  | _, _ => false
  end.

Fixpoint mapM {A B} (f : A -> error_option B) (s : list A)
  : error_option (list B) :=
  match s with
  | nil => Success nil
  | x :: s' => y <- f x ;; ys <- mapM f s' ;; Success (y :: ys)
  end.

Fixpoint mapM_tuple {A B} (f : A -> error_option B) {k}
  : k.-tuple A -> error_option (k.-tuple B) :=
  match k with
  | O => fun _ => Success (nil_tuple B)
  | S k' => fun t =>
              y  <- f (thead t) ;;
              ys <- mapM_tuple f (behead_tuple t) ;;
              Success (cons_tuple y ys)
  end.

Definition dims_of (X : TensorProto) : list int64 :=
  let: TensorProto_constructor d _ _ _ _ _ _ _ _ _ _ _ _ _ _ := X in d.
Definition dtype_of (X : TensorProto) : option int32 :=
  let: TensorProto_constructor _ t _ _ _ _ _ _ _ _ _ _ _ _ _ := X in t.

Definition apply_op {k l}
  (op : forall R : validType, (S k).-tuple (tensor R) -> error_option ((S l).-tuple (tensor R)))
  (Xs : (S k).-tuple TensorProto) : error_option ((S l).-tuple (TensorProto)) :=
  let X0 := thead Xs in
  if negb (forallb (fun X => same_dtype (dtype_of X) (dtype_of X0)) Xs)
  then Error "All inputs must have the same data type"
  else
    R    <- dispatch (dtype_of X0) ;;
    args <- mapM_tuple (fun X => d <- typed_field X ;; Success (Tensor (dims_of X) d)) Xs ;;
    out  <- op R args ;;
    Success (map_tuple (fun x => (to_tensor (tdims x) (tdata x))) out).

