(* The replay driver prepends the checked open theorem th and the actual
   five-word targets, eight-word statements, and residual from the fixture. *)
open HolKernel boolLib bossLib;

val parameters = free_varsl (concl th :: hyp th);
fun parameter name = valOf (List.find (fn x => fst (dest_var x) = name) parameters);
val specialized = INST_TYPE
  [type_of (parameter "u") |-> ``:bool # bool``,
   snd (dom_rng (type_of (parameter "old"))) |-> Type.bool,
   snd (dom_rng (type_of (parameter "fresh"))) |-> Type.bool] th;

fun check_archive extra expected = let
  val known = ``MAP (DROP 3) ^statementRows ++ ^extra``
  val held = ``(MEM (EL 0 ^targetRows) ^known, MEM (EL 1 ^targetRows) ^known)``
  val fields = [("u",held),("v",``(T,T)``),("old",``FST : bool # bool -> bool``),
                ("fresh",``SND : bool # bool -> bool``),("join",``\(a:bool) (b:bool). (a,b)``)]
  val instance = INST (map (fn (id,t) => mk_var (id,type_of t) |-> t) fields) specialized
  fun discharge (p,acc) = PROVE_HYP
       (prove (p, SIMP_TAC (srw_ss()) [FUN_EQ_THM] >> EVAL_TAC)) acc
  val closed = foldl discharge instance (hyp instance)
  (* Decide only the fresh read; the imported theorem carries that decision
     to the equality of the whole product of obligations. *)
  val decision = TRANS closed (EVAL (boolSyntax.rhs (concl closed)))
  val _ = if null (hyp decision) andalso
             aconv (concl decision) (boolSyntax.mk_eq (boolSyntax.mk_eq (held,``(T,T)``),expected))
          then () else raise Fail "incorrect archived witness decision"
in () end;

val _ = check_archive ``[]:num list list`` boolSyntax.F;
val _ = check_archive missingRows boolSyntax.T;
val _ = print "HOL4 archived fiber: stale root rejected; supplied residual accepted.\n";
