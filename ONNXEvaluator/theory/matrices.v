From Stdlib Require Import Strings.String.
From Stdlib Require Import Lists.List. Import ListNotations.
From Stdlib Require Import ZArith.

From Flocq Require Import Bits.

From ONNXFormalization.External Require Export error_option.
From ONNXFormalization.ONNXEvaluator Require Export valid_types.
From ONNXFormalization.ONNXConverter Require Export conversion_functions.

(*general definitions*)

(*
Returns a matrix Type with entries of Type T. Matrix is defined row-major (row-by-row).
Each inner list represents a row, while the outer list combines them.
*)
Definition matrix (T: Type) := list (list T).

(*
Returns the shape of the matrix as
1. number of rows
2. number of columns
*)
Definition shape {T: Type} (m: matrix T) : (nat * nat) :=
  match m with
  | [] => (0%nat, 0%nat)
  | []::_ => (0%nat, 0%nat)
  | h::_ => ((length m), (length h))
  end.

(*converts a matrix given as a one-dimensional row-major list into a matrix given as a list of rows*)
Fixpoint convert_from_row_major {T: Type} (l: list T) (height width: nat) : matrix T :=
  match height with
  | O => []
  | S n => (firstn width l) :: (convert_from_row_major (skipn width l) n width)
  end.

(*converts a matrix given as a list of rows into a matrix given as a one-dimensional row-major list*)
Fixpoint convert_to_row_major {T: Type} (m: matrix T) : list T :=
  match m with
  | [] => []
  | h::t => h ++ (convert_to_row_major t)
  end.

(*with the help of chat-gpt; returns the j'th column of m*)
Fixpoint get_column {T: Type} (m : matrix T) (j : nat) : error_option (list T) :=
  match m with
  | [] => Success []
  | row :: rows =>
      match nth_error row j with
      | Some x => match get_column rows j with
        | Success recursive => Success (x::recursive)
        | Error e => Error e
        end
      | None => Error "Cannot get column: matrix is not wide enought (probably wrong dimension)"
      end
  end.

(*returns the first element of the list, if there is some*)
Definition head {T: Type} (l: list T) : option T :=
  match l with
  | [] => None
  | h::t => Some h
  end.

(*
This is a helper function.
If all elements of the input list are Some, the result is Some, with all the values of the elements.
If not, the result is None.
*)
Fixpoint option_list_of_list_option {T: Type} (l: list (option T)) : option (list T) :=
  match l with
  | [] => Some []
  | h::t => match h with
    | Some h' => match option_list_of_list_option t with
      | Some t' => Some (h'::t')
      | None => None
      end
    | None => None
    end
  end.

(*with the help of chat-gpt, recursive helper to transpose a matrix*)
Fixpoint transpose_rec {T: Type} (d: nat) (m : matrix T) : option (matrix T) :=
  match d with
  | O => None
  | S n => match m with
    | [] => Some []
    | [] :: _ => Some []
    | _ => match option_list_of_list_option (map head m) with
      | Some first_column => let rest_matrix := map (fun l => tl l) m in
        match transpose_rec n rest_matrix with
        | Some recursive => Some (first_column :: recursive)
        | None => None
        end
      | None => None
      end
    end
  end.

(*transposes a matrix m*)
Definition transpose {T: Type} (m: matrix T) : matrix T :=
  match (transpose_rec ((snd (shape m)) + 1) m) with
  | Some out => out
  | None => m (*due to the call of transpose_rec with the given shape, this case should never be true*)
  end.

Open Scope nat_scope.

(*helper for broadcast_2d*)
Definition broadcast_2d_vector {T: Type} (dim1_a dim2_a: nat) (b: matrix T) : error_option (matrix T) :=
  match shape b with
  | (1%nat, defined_dim_b) => (*b is a row vector*)
    match b with
    | [row] => match defined_dim_b =? dim2_a with
      | true => Success (repeat row dim1_a)
      | false => Error "Broadcast: Dimension which is not one must match at least one given dimension"
      end
    | _ => Error "Cannot happen, because of shape check"
    end
  | (defined_dim_b, 1%nat) => (*b is a column vector*)
    match transpose b with
    | [row] => let result := transpose (repeat row dim2_a) in
      match defined_dim_b =? dim1_a with
      | true => Success result
      | false => Error "Broadcast: Dimension which is not one must match at least one given dimension"
      end
    | _ => Error "Transpose should lead to exactly one dimension"
    end
  | _ => Error "Broadcast: Vector matrices must have at least one dimension which is one"
  end.

(*unidirectional broadcasting for two dimensions, by the dims of b (scalars only as dims [])*)
Definition broadcast_2d_dims {T: Type} (dim1_a dim2_a: nat) (dims_b: list nat) (b: matrix T) : error_option (matrix T) :=
  match dims_b with
  | [] => (*b is a scalar*)
    match b with
    | [[scale]] => Success (repeat (repeat scale dim2_a) dim1_a)
    | _ => Error "Broadcast: Scalar matrices must have exactly one element"
    end
  | _::[] => (*b is a vector*)
    broadcast_2d_vector dim1_a dim2_a b
  | 1::_::[] => (*b is a vector*)
    broadcast_2d_vector dim1_a dim2_a b
  | _::1::[] => (*b is a vector*)
    broadcast_2d_vector dim1_a dim2_a b
  | dim1_b::dim2_b::[] => (*b is a matrix*)
    match dim1_a =? dim1_b, dim2_a =? dim2_b with
    | true, true => Success b
    | _, _ => Error "Broadcast: Matrices must have matching shape"
    end
  | _ => (*b is a tensor, but not a scalar, vector or matix*)
    Error "Broadcast: Can only broadcast scalars, vectors and matrices"
  end.

(*unidirectional broadcasting for two dimensions, as needed in Gemm and defined in ONNX' semantics.
  A b with exactly one element is a scalar whatever its dims ([], [1] or [1; 1]) and is
  broadcast to every shape; otherwise b is broadcast by its dims.*)
Definition broadcast_2d {T: Type} (dim1_a dim2_a: nat) (dims_b: list nat) (b: matrix T) : error_option (matrix T) :=
  match b with
  | [[scale]] => Success (repeat (repeat scale dim2_a) dim1_a)
  | _ => broadcast_2d_dims dim1_a dim2_a dims_b b
  end.

Close Scope nat_scope.

(*arithmetic, for entries of any validType*)

(*scales the matrix by a factor a*)
Definition scale_matrix {R : validType} (m : matrix R) (a : R) : matrix R :=
  map (map (mul a)) m.

(*computes the pairwise sum of two lists*)
Fixpoint add_lists {R : validType} (a b: list R) : error_option (list R) :=
  match a, b with
  | [], [] => Success []
  | h1::t1, h2::t2 => match add_lists t1 t2 with
                      | Success recursive =>
                          let new := add h1 h2 in
                          Success (new::recursive)
                      | Error e => Error e
                      end
  | _, _ => Error "Add lists: lists must have the same length"
  end.

(*computes the pairwise sum of two matrices*)
Fixpoint matrix_addition {R : validType} (a b : matrix R) : error_option (matrix R) :=
  match a, b with
  | [], [] => Success []
  | ha::ta, hb::tb => match add_lists ha hb with
    | Success new => match matrix_addition ta tb with
      | Success recursive => Success (new::recursive)
      | Error e => Error e
      end
    | Error e => Error e
    end
  | _, _ => Error "Matrix addition: matrices must have the same shape"
  end.

(*with the help of chat-gpt, computes the dot product of two lists*)
Fixpoint list_product {R : validType} (a b : list R) : error_option R :=
  match a, b with
  | x::xs, y::ys =>
      match list_product xs ys with
      | Success recursive =>
          let result := add (mul x y) recursive in
          Success result
      | Error e => Error e
      end
  | [], [] => Success zero
  | _, _ => Error "Cannot compute dot product: row and column have not the same length (problably wrong dimension)"
  end.

(*computes one entry of the product: the dot product of row with column j of b*)
Definition matrix_multiplicaiton_helper {R : validType} (a b : matrix R)
  (row: list R) (j: nat) : error_option R :=
  match get_column b j with
  | Success c => list_product row c
  | Error e => Error e
  end.

(*with the help of chat-gpt, computes the product of two matrices, returns error if shapes do not match*)
Fixpoint matrix_multiplication {R : validType} (a b : matrix R)
  : error_option (matrix R) :=
  match a with
  | [] => Success []
  | row_a :: rows_a =>
      let num_columns_b := match b with
                           | [] => 0%nat
                           | row :: _ => length row
                           end in
      match list_error_option_to_error_option_list 
              (map (matrix_multiplicaiton_helper a b row_a) (seq 0 num_columns_b))
    [] with
    | Success new_row => match matrix_multiplication rows_a b with
      | Success recursive => Success (new_row::recursive)
      | Error e => Error e
      end
    | Error e => Error e
    end
  end.

(*comparison of entries*)

(*float comparisons follow IEEE-754 semantics: they are false whenever either operand is NaN*)
Section Binary.
Context {prec emax : Z}.

Definition binary_lt (x y: Binary.binary_float prec emax) : bool :=
  match Binary.Bcompare prec emax x y with
  | Some Lt => true
  | _ => false
  end.

Definition binary_le (x y: Binary.binary_float prec emax) : bool :=
  match Binary.Bcompare prec emax x y with
  | Some Lt | Some Eq => true
  | _ => false
  end.

End Binary.

Definition int64_eq (x y: int64) : bool := Z.eqb (Z_of_int64 x) (Z_of_int64 y).
