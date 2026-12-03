(** * Entries of the evaluator's list matrices

The evaluator's matrices are lists of rows.  Every list matrix built by an
evaluator matrix operator is written [lmx h w F]: the h by w matrix with
entry [F i j] at row [i], column [j], for [F] a function on nat indices, as
[mx_is] does on the semantic side.  Each evaluator primitive has one lemma
saying what it does to [F] (and that it succeeds):
- [transposeE], [scale_matrixE], [matrix_multiplicationE],
  [matrix_additionE], [broadcast_2dE], [shape_lmx];
- the bridges to [fget]: [matrix_of_tensorE] reads an input,
  [fget_tensor_of_matrix] reads an output, and [gemm_shape_interp] says the
  semantic side reads an input with the same dims. *)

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
From ONNXFormalization.VNNLIB.ONNX Require Import equivalence pointwise matrix_pointwise.
From ONNXFormalization.ONNXEvaluator Require Import matrices op_gemm.
Import Order.TTheory.
Import Order.DefaultSeqProdOrder.
Import Order.DefaultProdOrder.
Open Scope order_scope.
Import EqNotations.
Open Scope quotient_scope.
Local Open Scope nat_scope.

(** ** List matrices as index functions *)

Definition lmx {A} (h w : nat) (f : nat -> nat -> A) : list (list A) :=
  map (fun i => map (f i) (iota 0 w)) (iota 0 h).

Lemma map_iota_shift {A} (g : nat -> A) a n :
  map g (iota a.+1 n) = map (fun i => g i.+1) (iota a n).
Proof. by elim: n a => //= n IH a; rw IH. Qed.

Lemma lmxS {A} h w (f : nat -> nat -> A) :
  lmx h.+1 w f = map (f 0) (iota 0 w) :: lmx h w (fun i => f i.+1).
Proof. by rw /lmx /= map_iota_shift. Qed.

Lemma eq_lmx {A} h w (f g : nat -> nat -> A) :
  (forall i j, (i < h)%nat -> (j < w)%nat -> f i j = g i j) -> lmx h w f = lmx h w g.
Proof.
move=> fg; apply/eq_in_map => i; rw mem_iota add0n => /andP [_ ltih].
by apply/eq_in_map => j; rw mem_iota add0n => /andP [_ ltjw]; exact: fg.
Qed.

(** The Stdlib list functions the evaluator uses, as their mathcomp twins. *)
Lemma List_mapE {A B} (f : A -> B) s : List.map f s = map f s.
Proof. by elim: s => //= x s ->. Qed.

Lemma List_seqE a n : List.seq a n = iota a n.
Proof. by elim: n a => //= n IH a; rw IH. Qed.

Lemma List_lengthE {A} (s : list A) : List.length s = size s.
Proof. by elim: s => //= x s ->. Qed.

Lemma List_appE {A} (s t : list A) : List.app s t = cat s t.
Proof. by elim: s => //= x s ->. Qed.

Lemma List_repeatE {A} (x : A) n : List.repeat x n = map (fun=> x) (iota 0 n).
Proof. by elim: n => //= n ->; rw -map_iota_shift. Qed.

Lemma firstnE {A} n (s : list A) : List.firstn n s = take n s.
Proof. by elim: n s => [|n IH] [|x s] //=; rw IH. Qed.

Lemma skipnE {A} n (s : list A) : List.skipn n s = drop n s.
Proof. by elim: n s => [|n IH] [|x s] //=; rw IH. Qed.

Lemma take_iota_nth {A} (x0 : A) n (s : list A) : (n <= size s)%nat ->
  take n s = map (nth x0 s) (iota 0 n).
Proof.
move=> le_n; apply: (@eq_from_nth _ x0); first by rw size_takel // size_map size_iota.
move=> i; rw size_takel // => lt_i.
by rw nth_take // (nth_map 0) ?size_iota // nth_iota.
Qed.

(** ** Transposition *)

Lemma option_list_SomeE {A B} (g : A -> B) s :
  option_list_of_list_option (List.map (fun x => Some (g x)) s) = Some (map g s).
Proof. by elim: s => //= x s ->. Qed.

Lemma transpose_rec_step {A} n (x : A) r m :
  transpose_rec n.+1 ((x :: r) :: m) =
  match option_list_of_list_option (List.map matrices.head ((x :: r) :: m)) with
  | Some c =>
      match transpose_rec n (List.map (fun l => List.tl l) ((x :: r) :: m)) with
      | Some rc => Some (c :: rc)
      | None => None
      end
  | None => None
  end.
Proof. by []. Qed.

Lemma head_lmx {A} h w (f : nat -> nat -> A) :
  List.map matrices.head (lmx h w.+1 f) = List.map (fun i => Some (f i 0)) (iota 0 h).
Proof. by rw /lmx !List_mapE -map_comp. Qed.

Lemma tl_lmx {A} h w (f : nat -> nat -> A) :
  List.map (fun l => List.tl l) (lmx h w.+1 f) = lmx h w (fun i j => f i j.+1).
Proof. by rw /lmx List_mapE -map_comp; apply: eq_map => i /=; rw map_iota_shift. Qed.

Lemma transpose_recE {A} h w (f : nat -> nat -> A) :
  transpose_rec w.+1 (lmx h.+1 w f) = Some (lmx w h.+1 (fun i j => f j i)).
Proof.
elim: w f => [|w IH] f; first by [].
have E : lmx h.+1 w.+1 f
         = (f 0 0 :: map (fun j => f 0 j.+1) (iota 0 w)) :: lmx h w.+1 (fun i => f i.+1).
  by rw lmxS /= map_iota_shift.
rw E transpose_rec_step -E head_lmx option_list_SomeE tl_lmx IH.
by rw [in RHS]lmxS.
Qed.

(** [transpose] on a nonempty matrix with nonempty rows. *)
Lemma transposeE {A} h w (F : nat -> nat -> A) : 0 < h -> 0 < w ->
  transpose (lmx h w F) = lmx w h (fun i j => F j i).
Proof.
case: h => // h; case: w => // w _ _; rw /transpose.
have -> : snd (matrices.shape (lmx h.+1 w.+1 F)) = w.+1.
  by rw lmxS /= List_lengthE size_map size_iota.
by rw Nat.add_1_r transpose_recE.
Qed.

(** ** Rows to and from row-major data *)

Lemma convert_from_row_majorE {A} (x0 : A) (s : list A) h w :
  (h * w <= size s)%nat ->
  convert_from_row_major s h w = lmx h w (fun i j => nth x0 s (i * w + j)).
Proof.
elim: h s => [|h IH] s le_s //=.
have le_w : w <= size s by apply: leq_trans _ le_s; rw mulSn leq_addr.
have le_d : h * w <= size (drop w s) by rw size_drop leq_subRL // -mulSn.
rw lmxS firstnE skipnE (take_iota_nth x0) // (IH _ le_d).
congr cons; apply: eq_lmx => i j _ _.
by rw nth_drop mulSn addnA.
Qed.

(** ** Writing a matrix back as row-major data *)
Lemma convert_to_row_majorE {A} h w (f : nat -> nat -> A) :
  convert_to_row_major (lmx h w f) = flatten (lmx h w f).
Proof. by elim: h f => [//|h IH] f; rw lmxS /= IH List_appE. Qed.

Lemma size_flatten_lmx {A} h w (f : nat -> nat -> A) : size (flatten (lmx h w f)) = h * w.
Proof. by elim: h f => [//|h IH] f; rw lmxS /= size_cat size_map size_iota IH mulSn. Qed.

Lemma nth_flatten_lmx {A} (x0 : A) h w (f : nat -> nat -> A) i j :
  (i < h)%nat -> (j < w)%nat -> nth x0 (flatten (lmx h w f)) (i * w + j) = f i j.
Proof.
elim: h f i => // h IH f [|i] lt_i lt_j; rw lmxS /= nth_cat size_map size_iota.
  by rw mul0n add0n lt_j (nth_map 0) ?size_iota // nth_iota.
rw mulSn -addnA ltnNge leq_addr /= addKn; exact: IH.
Qed.

(** ** Arithmetic *)
Section ListArith.
Context {R : validType}.

Lemma scale_matrixE h w (f : nat -> nat -> R) a :
  scale_matrix (lmx h w f) a = lmx h w (fun i j => mul a (f i j)).
Proof.
rw /scale_matrix /lmx !List_mapE -map_comp; apply: eq_map => i /=.
by rw List_mapE -map_comp.
Qed.

Lemma nth_error_map_iota {A} (g : nat -> A) a n j :
  j < n -> List.nth_error (map g (iota a n)) j = Some (g (a + j)).
Proof.
elim: n a j => // n IH a [|j] lt_j /=; first by rw addn0.
by rw IH // addSnnS.
Qed.

Lemma get_columnE h w (g : nat -> nat -> R) j :
  j < w -> get_column (lmx h w g) j = Success (map (fun l => g l j) (iota 0 h)).
Proof.
move=> lt_j; elim: h g => [//|h IH] g.
rw lmxS /= nth_error_map_iota // add0n IH /=.
by rw map_iota_shift.
Qed.

Lemma list_productE {A} (u v : A -> R) (s : seq A) :
  list_product (map u s) (map v s)
  = Success (foldr (fun l acc => add (mul (u l) (v l)) acc) zero s).
Proof. by elim: s => //= x s ->. Qed.

Lemma list_error_option_mapE {A} (s : seq A) buf :
  function_converter.list_error_option_to_error_option_list (List.map Success s) buf
  = Success (List.app (List.rev buf) s).
Proof.
elim: s buf => [|x s IH] buf /=; first by rw List.app_nil_r.
by rw IH /= -List.app_assoc.
Qed.

Lemma matrix_multiplication_step (row : list R) rows b :
  matrix_multiplication (row :: rows) b =
  match function_converter.list_error_option_to_error_option_list
          (List.map (matrix_multiplicaiton_helper (row :: rows) b row)
             (List.seq 0 (match b with [::] => 0 | r :: _ => List.length r end))) [::] with
  | Success new_row =>
      match matrix_multiplication rows b with
      | Success rc => Success (new_row :: rc)
      | Error e => Error e
      end
  | Error e => Error e
  end.
Proof. by []. Qed.

Lemma matrix_multiplicationE_S n k p (f g : nat -> nat -> R) :
  matrix_multiplication (lmx n k.+1 f) (lmx k.+1 p.+1 g)
  = Success (lmx n p.+1 (fun i j =>
      foldr (fun l acc => add (mul (f i l) (g l j)) acc) zero (iota 0 k.+1))).
Proof.
elim: n f => [//|n IH] f.
rw (lmxS n) matrix_multiplication_step.
have -> : (match lmx k.+1 p.+1 g with [::] => 0 | r :: _ => List.length r end) = p.+1.
  by rw lmxS /= List_lengthE size_map size_iota.
set A := (_ :: _); set row := map (f 0) _.
have -> : List.map (matrix_multiplicaiton_helper A (lmx k.+1 p.+1 g) row) (List.seq 0 p.+1)
          = List.map Success (map (fun j =>
              foldr (fun l acc => add (mul (f 0 l) (g l j)) acc) zero (iota 0 k.+1)) (iota 0 p.+1)).
  rw List_seqE !List_mapE -map_comp; apply/eq_in_map => j; rw mem_iota => /andP [_ lt_j].
  by rw /= /matrix_multiplicaiton_helper get_columnE // list_productE.
by rw list_error_option_mapE /= IH [in RHS]lmxS.
Qed.

(** The product: entry [(i, j)] is the [foldr] over [l < k] of
    [F i l * G l j], added in that order. *)
Lemma matrix_multiplicationE n k p (F G : nat -> nat -> R) : 0 < k -> 0 < p ->
  matrix_multiplication (lmx n k F) (lmx k p G)
  = Success (lmx n p (fun i j =>
      foldr (fun l acc => add (mul (F i l) (G l j)) acc) zero (iota 0 k))).
Proof. by case: k => // k; case: p => // p _ _; exact: matrix_multiplicationE_S. Qed.

Lemma add_listsE {A} (u v : A -> R) (s : seq A) :
  add_lists (map u s) (map v s) = Success (map (fun l => add (u l) (v l)) s).
Proof. by elim: s => //= x s ->. Qed.

Lemma matrix_additionE h w (f g : nat -> nat -> R) :
  matrix_addition (lmx h w f) (lmx h w g) = Success (lmx h w (fun i j => add (f i j) (g i j))).
Proof.
elim: h f g => [//|h IH] f g.
by rw (lmxS h w f) (lmxS h w g) [in RHS]lmxS /= add_listsE IH.
Qed.

End ListArith.

Lemma shape_lmx {A} h w (F : nat -> nat -> A) : 0 < h -> 0 < w ->
  matrices.shape (lmx h w F) = (h, w).
Proof.
case: h => // h; case: w => // w _ _.
by rw lmxS /= !List_lengthE size_map size_iota /lmx size_map size_iota.
Qed.

Lemma size_lmx {A} h w (F : nat -> nat -> A) : size (lmx h w F) = h.
Proof. by rw /lmx size_map size_iota. Qed.

(** ** Broadcasting

For an h by w matrix that broadcasts to n by p ([bcast_ok]), [broadcast_2d]
copies along each dim of size 1, as [mx_is_bcast_mx] on the semantic side. *)
Lemma broadcast_2dE {A} n p h w (F : nat -> nat -> A) :
  0 < n -> 0 < p -> 0 < h -> 0 < w -> bcast_ok h w n p ->
  broadcast_2d n p [:: h; w] (lmx h w F)
  = Success (lmx n p (fun i j => F (if h == 1 then 0 else i) (if w == 1 then 0 else j))).
Proof.
move=> n0 p0 h0 w0; rw /bcast_ok.
case: h h0 => [|[|h]] // _; case: w w0 => [|[|w]] // _ /=.
- by move=> _; rw /broadcast_2d /= !List_repeatE.
- by move=> /eqP <-; rw /broadcast_2d_vector shape_lmx // (lmxS 0) /= Nat.eqb_refl List_repeatE.
- move=> /andP [/eqP <- _]; rw /broadcast_2d_vector shape_lmx // transposeE // (lmxS 0).
  rw (_ : lmx 0 _ _ = [::]) // Nat.eqb_refl.
  have -> : List.repeat [seq F j 0 | j <- iota 0 h.+2] p = lmx p h.+2 (fun _ j => F j 0).
    by rw List_repeatE.
  by rw transposeE.
- by move=> /andP [/eqP <- /eqP <-]; rw !Nat.eqb_refl.
Qed.

(** A one-element matrix is broadcast as a scalar, whatever its dims. *)
Lemma broadcast_2d_scalarE {A} n p dims (x : A) :
  broadcast_2d n p dims [:: [:: x]] = Success (lmx n p (fun _ _ => x)).
Proof. by rw /broadcast_2d !List_repeatE. Qed.

(** ** The transA / transB attributes *)

Lemma tr_dims_pos t h w : 0 < h -> 0 < w ->
  0 < (tr_dims t (h, w)).1 /\ 0 < (tr_dims t (h, w)).2.
Proof. by rw /tr_dims; case: (Z_of_int64 t). Qed.

(** The evaluator transposes when the attribute is not 0, as [mx_is_trans]. *)
Lemma trans_lmxE {A} t h w (F : nat -> nat -> A) : 0 < h -> 0 < w ->
  (match Z_of_int64 t with 0%Z => lmx h w F | _ => transpose (lmx h w F) end)
  = lmx (tr_dims t (h, w)).1 (tr_dims t (h, w)).2 (tr_f t F).
Proof.
move=> h0 w0; rw /tr_dims /tr_f.
by case: (Z_of_int64 t) => //= *; exact: transposeE.
Qed.

(** ** Bridges to [fget] *)

(** An input of rank at most 2 is read as the matrix of its [mat_of_dims]
    dims whose entry [(i, j)] is its entry at [gemm_idx], as [mx_is_le2] on
    the semantic side. *)
Lemma matrix_of_tensorE {R : validType} (x0 : R) (t : apply_op.tensor R) :
  well_sized t -> size (tdims t) <= 2 ->
  matrix_of_tensor t =
  Success (lmx (mat_of_dims (map int64_to_dim (tdims t))).1
               (mat_of_dims (map int64_to_dim (tdims t))).2
               (fun i j => fget x0 (of_tensor t) (gemm_idx (size (tdims t)) i j))).
Proof.
case: t => ds d /andP [pos /eqP sz] rk /=.
rw convert_dims_mat ?dims_correct_sized_rank // mat_dims_map.
have Ehw : (mat_of_dims (map int64_to_dim ds)).1 * (mat_of_dims (map int64_to_dim ds)).2 = size d.
  by rw sz /dims_prod; case: ds {sz} pos rk => [|a [|b [|? ?]]] //= _ _; rw ?muln1 ?mul1n.
case E: (mat_of_dims _) Ehw => [h w] /= Ehw.
rw (convert_from_row_majorE x0) ?Ehw //; congr Success; apply: eq_lmx => i j lt_i lt_j.
rw /fget /of_tensor /=.
move: E lt_i lt_j; case: ds {pos rk sz} => [|a [|b [|? ?]]] //= [<- <-].
- by rw !ltnS !leqn0 => /eqP -> /eqP ->.
- by rw ltnS leqn0 => /eqP -> _; rw ?big_nil ?muln1 ?addn0.
- by move=> _ _; rw ?big_cons ?big_nil ?muln1 ?addn0.
- by [].
Qed.

(** The semantic side reads an input with the same dims. *)
Lemma gemm_shape_interp {R} (a : sized_t R) : size (tdims (val a)) <= 2 ->
  ((gemm_shape (projT1 (projT2 (interp a)))).1%:num, (gemm_shape (projT1 (projT2 (interp a)))).2%:num)
  = mat_of_dims (map int64_to_dim (tdims (val a))).
Proof. by move=> rk; rw gemm_shapeE // -T_dims_interp. Qed.

(** The output of an evaluator matrix operator, as a tensor. *)
Lemma of_tensor_tensor_of_matrix {R : validType} n p (F : nat -> nat -> R) :
  0 < n -> 0 < p -> (Z.of_nat n <= int64_max)%Z -> (Z.of_nat p <= int64_max)%Z ->
  of_tensor (tensor_of_matrix (lmx n p F)) = FT [:: n; p] (flatten (lmx n p F)).
Proof.
move=> n0 p0 bn bp; rw /tensor_of_matrix shape_lmx // /of_tensor /=.
by rw (int64_to_dim_of_nat _ bn) (int64_to_dim_of_nat _ bp) convert_to_row_majorE.
Qed.

Lemma tensor_of_matrix_sized {R : validType} n p (F : nat -> nat -> R) :
  0 < n -> 0 < p -> (Z.of_nat n <= int64_max)%Z -> (Z.of_nat p <= int64_max)%Z ->
  well_sized (tensor_of_matrix (lmx n p F)).
Proof.
move=> n0 p0 bn bp; rw /well_sized /pos_dims /dims_match /tensor_of_matrix shape_lmx //=.
rw (int64_to_dim_of_nat _ bn) (int64_to_dim_of_nat _ bp) n0 p0 /=.
by rw convert_to_row_majorE size_flatten_lmx muln1 eqxx.
Qed.

Lemma fget_tensor_of_matrix {R : validType} (x0 : R) n p (F : nat -> nat -> R) i j :
  0 < n -> 0 < p -> (Z.of_nat n <= int64_max)%Z -> (Z.of_nat p <= int64_max)%Z ->
  i < n -> j < p ->
  fget x0 (of_tensor (tensor_of_matrix (lmx n p F))) [:: i; j] = F i j.
Proof.
move=> n0 p0 bn bp lt_i lt_j; rw of_tensor_tensor_of_matrix //.
by rw /fget flat_index2 nth_flatten_lmx.
Qed.

(** ** Example: the evaluator's Gemm on list matrices *)

Lemma mgemm_lmxE {R : validType} hA wA hB wB hC wC (FA FB FC : nat -> nat -> R)
  alpha beta tA tB :
  0 < hA -> 0 < wA -> 0 < hB -> 0 < wB -> 0 < hC -> 0 < wC ->
  (tr_dims tB (hB, wB)).1 = (tr_dims tA (hA, wA)).2 ->
  bcast_ok hC wC (tr_dims tA (hA, wA)).1 (tr_dims tB (hB, wB)).2 ->
  mgemm (lmx hA wA FA) (lmx hB wB FB) (lmx hC wC FC) alpha beta tA tB [:: hC; wC]
  = Success (lmx (tr_dims tA (hA, wA)).1 (tr_dims tB (hB, wB)).2 (fun i j =>
      add (foldr (fun l acc => add (mul (mul alpha (tr_f tA FA i l)) (tr_f tB FB l j)) acc)
                 zero (iota 0 (tr_dims tA (hA, wA)).2))
          (mul beta (FC (if hC == 1 then 0 else i) (if wC == 1 then 0 else j))))).
Proof.
move=> hA0 wA0 hB0 wB0 hC0 wC0 Ek Hc.
have [nA0 kA0] := tr_dims_pos tA _ _ hA0 wA0.
have [kB0 pB0] := tr_dims_pos tB _ _ hB0 wB0.
rw /mgemm (trans_lmxE _ _ _ _ hA0 wA0) (trans_lmxE _ _ _ _ hB0 wB0) scale_matrixE Ek.
rw matrix_multiplicationE //= shape_lmx //= broadcast_2dE //= scale_matrixE.
by rw matrix_additionE.
Qed.
