(* Byte-exact export of the HOL-checked CakeML declarations. *)
val _ = holpathdb.extend_db
  {vname = "CAKEMLDIR", path = OS.FileSys.fullPath (valOf (OS.Process.getEnv "CAKEMLDIR"))};
val _ = loadPath := ["cake", "hol"] @ !loadPath;
val _ = load "clockProofChartEqualityExecutionTheory";
val _ = let
  open HolKernel
  val ast = boolSyntax.rhs (concl clockProofChartEqualityExecutionTheory.cpe_ast_def)
  val encode = prim_mk_const {Thy = "exportEncoding", Name = "serialize_kernel"}
  val bytes = stringSyntax.fromHOLstring
    (boolSyntax.rhs (concl (bossLib.EVAL (mk_comb (encode, ast)))))
  val path = "cake/clockProofTransformer.sexp"
in
  if OS.Process.getEnv "CLOCK_PROOF_REGENERATE" = SOME "1" then
    let val out = TextIO.openOut path
    in TextIO.output (out, bytes); TextIO.closeOut out end
  else
    let val input = TextIO.openIn path
        val stored = TextIO.inputAll input before TextIO.closeIn input
    in if bytes = stored then print "Verified clock proof transformer compiler input.\n"
       else raise Fail (path ^ " differs from the checked declaration") end
end;
