(* Serialize only the common primitive fragment. The receiver checks each rule. *)
open HolKernel;

fun writer stream share = let
  val next = ref 0
  fun emit token = TextIO.output (stream, token ^ "\n")
  fun cache eq entries build x =
    if not share then build x else
    case List.find (fn (y,_) => eq x y) (!entries) of
      SOME (_,i) => (emit (Int.toString i); emit "ref")
    | NONE => let val _ = build x
                  val i = !next
              in next := i + 1; entries := (x,i)::(!entries);
                 emit (Int.toString i); emit "def" end
  val terms = ref ([] : (term * int) list)
  val types = ref ([] : (hol_type * int) list)
  fun name s = emit ("\"" ^ s ^ "\"")
  fun emit_type t = cache (fn x => fn y => x = y) types build_type t
  and build_type ty =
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
  fun emit_term t = cache (fn x => fn y => aconv x y) terms build_term t
  and build_term term =
    if is_var term then (emit_variable term; emit "varTerm")
    else if is_abs term then let
      val (binder, body) = dest_abs term
    in emit_variable binder; emit_term body; emit "absTerm" end
    else if is_comb term then let
      val (operator, operand) = dest_comb term
    in emit_term operator; emit_term operand; emit "appTerm" end
    else let val (constant, ty) = dest_const term
    in name constant; emit "const"; emit_type ty; emit "constTerm" end

in {emit=emit, term=emit_term, variable=emit_variable} end;

fun write_article path forge_claim = let
  val stream = TextIO.openOut path
  val {emit, term=emit_term, variable=emit_variable} = writer stream false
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

(* Reads may themselves be sections, predicates, or structured values.
   Reconstruction is a declared hypothesis shared by both directions. *)
fun residual_article path forge = let
  val stream = TextIO.openOut path
  val {emit,term,...} = writer stream true
  fun lists put [] = emit "nil"
    | lists put (x::xs) = (put x; lists put xs; emit "cons")
  datatype step = Step of thm * (unit -> unit)
  fun theorem (Step (th,_)) = th
  fun trace (Step (_,run)) = run ()
  fun atom tag rule t = Step (rule t, fn () => (term t; emit tag))
  fun binary tag rule (x,y) =
    Step (rule (theorem x,theorem y), fn () => (trace x; trace y; emit tag))
  val refl = atom "refl" Thm.REFL
  val assume = atom "assume" Thm.ASSUME
  val beta = atom "betaConv" Thm.BETA_CONV
  val app = binary "appThm" Thm.MK_COMB
  val mp = binary "eqMp" (fn (a,b) => Thm.EQ_MP a b)
  fun lhs th = boolSyntax.lhs (concl (theorem th))
  fun sym xy = let val x = lhs xy
                   val eq = rator (rator (concl (theorem xy)))
               in mp (app (app (refl eq,xy),refl x),refl x) end
  fun trans (xy,yz) =
    mp (app (refl (rator (concl (theorem xy))),yz),xy)
  fun antisym (a,b) = Drule.IMP_ANTISYM_RULE
    (Thm.DISCH (concl a) b) (Thm.DISCH (concl b) a)

  val sty = mk_vartype "'S" and oty = mk_vartype "'O" and fty = mk_vartype "'F"
  val old = mk_var ("old",sty --> oty) and fresh = mk_var ("fresh",sty --> fty)
  val join = mk_var ("join",oty --> fty --> sty)
  val u = mk_var ("u",sty) and v = mk_var ("v",sty) and h = mk_var ("h",sty)
  fun read f x = mk_comb (f,x)
  val assemble = mk_abs (h,list_mk_comb (join,[read old h,read fresh h]))
  val identity = mk_abs (h,h)
  val cover = assume (boolSyntax.mk_eq (assemble,identity))
  fun recover x =
    trans (sym (beta (read assemble x)),
           trans (app (cover,refl x),beta (read identity x)))
  fun agreement map = boolSyntax.mk_eq (read map u,read map v)
  val oldeq = assume (agreement old)
  val fresheq = assume (agreement fresh)
  val stitched = app (app (refl join,oldeq),fresheq)
  val back = trans (sym (recover u),trans (stitched,recover v))
  val forth = app (refl fresh,assume (boolSyntax.mk_eq (u,v)))
  val proof = binary "deductAntisym" antisym (back,forth)
  val th = theorem proof
  val target = if forge then boolSyntax.mk_eq (boolSyntax.mk_eq (u,v),agreement old)
                        else concl th
in
  emit "6"; emit "version"; trace proof; lists term (hyp th);
  term target; emit "thm"; TextIO.closeOut stream
end;

val _ = residual_article "residual.art" false;
val _ = residual_article "residual-old-only.art" true;
