(* A proof trace for the simply typed lambda fragment used by this example.
   Both outputs carry the same HOL4 proof. The control changes only its claim. *)
open HolKernel;

fun write_article path forge_claim = let
  val stream = TextIO.openOut path
  fun emit token = TextIO.output (stream, token ^ "\n")
  fun name s = emit ("\"" ^ s ^ "\"")
  fun emit_type ty =
    if is_vartype ty then let
      val parameter = String.extract (dest_vartype ty, 1, NONE)
    in name (String.map Char.toUpper parameter); emit "varType" end
    else let
      val (operator, args) = dest_type ty
    in
      name (if operator = "fun" then "->" else operator);
      emit "typeOp"; emit_types args; emit "opType"
    end
  and emit_types [] = emit "nil"
    | emit_types (t :: ts) = (emit_type t; emit_types ts; emit "cons")
  fun emit_variable variable = let
    val (id, ty) = dest_var variable
  in name id; emit_type ty; emit "var" end
  fun emit_term term =
    if is_var term then (emit_variable term; emit "varTerm")
    else if is_abs term then let
      val (binder, body) = dest_abs term
    in emit_variable binder; emit_term body; emit "absTerm" end
    else if is_comb term then let
      val (operator, operand) = dest_comb term
    in emit_term operator; emit_term operand; emit "appTerm" end
    else let val (constant, ty) = dest_const term
    in name constant; emit "const"; emit_type ty; emit "constTerm" end

  fun beta_step redex () = let
    val theorem = Thm.BETA_CONV redex
  in emit_term redex; emit "betaConv"; theorem end
  fun abstract binder proof () = let
    val _ = emit_variable binder
    val theorem = Thm.ABS binder (proof ())
  in emit "absThm"; theorem end

  val predicate = mk_var ("P", alpha --> Type.bool)
  val r = mk_var ("r", beta --> alpha)
  val s = mk_var ("s", gamma --> beta)
  val x = mk_var ("x", gamma)
  val y = mk_var ("y", beta)
  val first_read = mk_abs (y, mk_comb (predicate, mk_comb (r, y)))
  val redex = mk_comb (first_read, mk_comb (s, x))
  val _ = (emit "6"; emit "version")
  val theorem = foldr (fn (v, proof) => abstract v proof)
                      (beta_step redex) [predicate, r, s, x] ()
  val lhs = boolSyntax.lhs (concl theorem)
  val claim = if forge_claim then
                boolSyntax.mk_eq (lhs, mk_var ("forged", type_of lhs))
              else concl theorem
in
  emit "nil"; emit_term claim; emit "thm"; TextIO.closeOut stream
end;

val _ = write_article "reindex.art" false;
val _ = write_article "forged.art" true;
