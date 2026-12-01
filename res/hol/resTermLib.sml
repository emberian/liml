(* Termination for the definitions of res/hol.

   fuel_tac: every function of the clique takes its fuel first and every recursive call is on k
   from SUC k.  The measure is the first component, whichever function is called.

   size_tac [i0, i1, ...]: structural recursion through the nested datatypes of resSyntax (a
   list of pairs inside a constructor, which the automatic prover does not see through).  The
   k-th function of the clique, in the order of the definition, recurses on its argument
   number ik (from 0); the measure is the size of that argument. *)
structure resTermLib :> resTermLib =
struct
open HolKernel boolLib bossLib

fun fuel_measure ty =
  if can sumSyntax.dest_sum ty then
    let val (a, b) = sumSyntax.dest_sum ty
        val x = mk_var ("x", ty)
    in mk_abs (x, sumSyntax.mk_sum_case (fuel_measure a, fuel_measure b, x)) end
  else if ty = numSyntax.num then let val n = mk_var ("n", ty) in mk_abs (n, n) end
  else let val p = mk_var ("p", ty) in mk_abs (p, pairSyntax.mk_fst p) end

fun fuel_tac (g as (_, w)) =
  let val (r, _) = dest_exists w
      val ty = hd (snd (dest_type (type_of r)))
      val m = fuel_measure ty
  in (WF_REL_TAC [QUOTE "measure ", ANTIQUOTE m] >> rw []) g end

(* the size definitions of the datatypes of this development, and the functions they define *)
fun size_thms () =
  List.mapPartial
    (fn ((thy, name), (th, _, _)) =>
        if String.isPrefix "res" thy andalso
           (String.isSuffix "_size_def" name orelse String.isSuffix "_size_eq" name)
        then SOME th else NONE)
    (DB.find "_size_")

(* list_size and pair_size of the element sizes: the form the _size_eq theorems rewrite to *)
fun size_fn ty = TypeBasePure.type_size (TypeBase.theTypeBase ()) ty

fun proj x i n =
  let fun snds t 0 = t | snds t k = snds (pairSyntax.mk_snd t) (k - 1)
      val t = snds x i
  in if i = n - 1 then t else pairSyntax.mk_fst t end

fun size_measure (i :: is) ty =
      if can sumSyntax.dest_sum ty then
        let val (a, b) = sumSyntax.dest_sum ty
            val x = mk_var ("x", ty)
            val (ma, is1) = size_measure (i :: is) a
            val (mb, is2) = size_measure is1 b
        in (mk_abs (x, sumSyntax.mk_sum_case (ma, mb, x)), is2) end
      else
        let val x = mk_var ("x", ty)
            val n = length (pairSyntax.strip_prod ty)
            val p = proj x i n
        in (mk_abs (x, mk_comb (size_fn (type_of p), p)), is) end
  | size_measure [] _ = raise mk_HOL_ERR "resTermLib" "size_measure" "too few argument numbers"

fun size_tac is (g as (_, w)) =
  let val (r, _) = dest_exists w
      val ty = hd (snd (dest_type (type_of r)))
      val (m, _) = size_measure is ty
  in (WF_REL_TAC [QUOTE "measure ", ANTIQUOTE m] >> rw [] >>
      gvs (listTheory.list_size_def :: basicSizeTheory.pair_size_def :: size_thms ())) g end
end
