From HB Require Import structures.
From Stdlib Require Import Strings.String.
From Stdlib Require Import Lists.List. Import ListNotations.
From Stdlib Require Import ZArith.

From Flocq Require Import Bits.

From ONNXFormalization.External Require Export error_option.
From ONNXFormalization.ONNXConverter Require Export model bytes_converter.

HB.mixin Record isValidType T := {
    zero : T;
    add : T -> T -> T;
    mul : T -> T -> T;
    neg : T -> T;
    is_neg : T -> bool;
    of_bytes : bytes -> error_option (list T);
    name : string;
    typed_field : TensorProto -> error_option (list T);
    to_tensor : list int64 -> list T -> TensorProto;
    of_float32 : float32 -> option T;
  }.

#[short(type="validType")]
  HB.structure Definition ValidType := {T of isValidType T}.

Definition is_neg_int32 (i: int32) : bool :=
  match Z_of_int32 i with
  | Zneg _ => true (*i is less than zero*)
  | Z0 => false (* i is zero*)
  | _ => false (*i is more than zero*)
  end.

Definition get_int32 (X : TensorProto) : error_option (list int32) :=
  match X with
  | TensorProto.constructor _ _ _ _ int32 _ _ _ _ raw_data _ _ _ _ _ =>
      match int32 with
      | nil =>
          match raw_data with
          | Some b => int32_of_bytes b
          | None => Error ("TensorProto with type int32
                            must have non-empty int32_data or raw_data")
          end
      | xs => Success xs
      end
  end.

Definition int32_to_tensor (dims : list int64) (int_data : list int32)
  : TensorProto :=
  TensorProto.constructor dims (Some (int32_of_Z 6%Z)) None nil int_data nil nil
    None None None nil None nil nil nil.

Definition int32_of_float32 (x : float32) : option int32 :=
  match Z_of_float32 x with
  | Some y => Some (int32_of_Z y)
  | None => None
  end.

HB.instance Definition _ := isValidType.Build int32
  (int32_of_Z 0%Z)
  (fun x y => int32_of_Z ((Z_of_int32 x) + (Z_of_int32 y))%Z)
  (fun x y => int32_of_Z ((Z_of_int32 x) * (Z_of_int32 y))%Z)
  (fun x => int32_of_Z (- (Z_of_int32 x)))
  is_neg_int32
  int32_of_bytes
  "int32"
  get_int32
  int32_to_tensor
  int32_of_float32.

Definition is_neg_int64 (i: int64) : bool :=
  match Z_of_int64 i with
  | Zneg _ => true (*i is less than zero*)
  | Z0 => false (* i is zero*)
  | _ => false (*i is more than zero*)
  end.

Definition get_int64 (X : TensorProto) : error_option (list int64) :=
  match X with
  | TensorProto.constructor _ _ _ _ _ _ int64 _ _ raw_data _ _ _ _ _ =>
      match int64 with
      | nil =>
          match raw_data with
          | Some b => int64_of_bytes b
          | None => Error ("TensorProto with type int64
                            must have non-empty int64_data or raw_data")
          end
      | xs => Success xs
      end
  end.

Definition int64_to_tensor (dims : list int64) (int_data : list int64)
  : TensorProto :=
  TensorProto.constructor dims (Some (int32_of_Z 7%Z)) None nil nil nil int_data
                          None None None nil None nil nil nil.

Definition int64_of_float32 (x : float32) : option int64 :=
  match Z_of_float32 x with
  | Some y => Some (int64_of_Z y)
  | None => None
  end.

HB.instance Definition _ := isValidType.Build int64
  (int64_of_Z 0%Z)
  (fun x y => int64_of_Z ((Z_of_int64 x) + (Z_of_int64 y))%Z)
  (fun x y => int64_of_Z ((Z_of_int64 x) * (Z_of_int64 y))%Z)
  (fun x => int64_of_Z (- (Z_of_int64 x)))
  is_neg_int64
  int64_of_bytes
  "int64"
  get_int64
  int64_to_tensor
  int64_of_float32.

Definition is_neg_f32 (f: float32) : bool :=
  match f with
  | Binary.B754_zero _ _ _ => false (*f is zero*)
  | Binary.B754_infinity _ _ sign => sign (*f is infinite*)
    (* match sign with *)
    (* | true => (*f is -inf*) *)
    (*    true *)
    (* | false => false (*f is +inf*) *)
    (* end *)
  | Binary.B754_nan _ _ _ _ _ => false (*f is Nan*)
  | Binary.B754_finite _ _ sign _ _ _ =>  sign (*f is finite*)
    (* match sign with *)
    (* | true => (*f is less than zero*) *)
    (*     true *)
    (* | false => false (*f is more or equal zero, result is f*) *)
    (* end *)
  end.

Definition get_float32 (X : TensorProto) : error_option (list float32) :=
  match X with
  | TensorProto.constructor _ _ _ float32 _ _ _ _ _ raw_data _ _ _ _ _ =>
      match float32 with
      | nil =>
          match raw_data with
          | Some b => float32_of_bytes b
          | None => Error ("TensorProto with type float32
                            must have non-empty float32_data or raw_data")
          end
      | xs => Success xs
      end
  end.

Definition float32_to_tensor (dims : list int64) (float_data : list float32)
  : TensorProto :=
  TensorProto.constructor dims (Some (int32_of_Z 1%Z)) None float_data nil nil nil
                          None None None nil None nil nil nil.


HB.instance Definition _ := isValidType.Build float32
  (Binary.binary_normalize 24 128 eq_refl eq_refl BinarySingleNaN.mode_NE 0 0 false)
  (b32_plus BinarySingleNaN.mode_NE)
  (b32_mult BinarySingleNaN.mode_NE)
  b32_opp
  is_neg_f32
  float32_of_bytes
  "float32"
  get_float32
  float32_to_tensor
  Some.
