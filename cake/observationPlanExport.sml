(* From the repository root, load the warm translation theory and verify the shipped bytes.
   Set OBSERVATION_PLAN_REGENERATE=1 to write a new compiler input. *)
val _ = holpathdb.extend_db
  {vname = "CAKEMLDIR", path = OS.FileSys.fullPath (valOf (OS.Process.getEnv "CAKEMLDIR"))};
val _ = loadPath := ["cake", "hol"] @ !loadPath;
val _ = load "observationPlanTranslationTheory";
val _ = let
  open HolKernel
  val ast = boolSyntax.rhs (concl observationPlanTranslationTheory.opp_ast_def)
  val encode = prim_mk_const {Thy = "exportEncoding", Name = "serialize_kernel"}
  val bytes = stringSyntax.fromHOLstring
    (boolSyntax.rhs (concl (bossLib.EVAL (mk_comb (encode, ast)))))
  val file = "cake/observationPlan.sexp"
in
  if OS.Process.getEnv "OBSERVATION_PLAN_REGENERATE" = SOME "1" then
    let val output = TextIO.openOut file
    in TextIO.output (output, bytes); TextIO.closeOut output end
  else
    let val input = TextIO.openIn file
        val stored = TextIO.inputAll input before TextIO.closeIn input
    in if bytes = stored then print "Verified observation plan compiler input.\n"
       else raise Fail (file ^ " differs from the checked declaration") end
end;
