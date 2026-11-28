(* After building presentedClockMergeExecutionTheory, run this file
   from the repository root. Set CLOCK_MERGE_REGENERATE=1 to write
   the compiler input or leave it unset to verify the shipped bytes. *)
val _ = holpathdb.extend_db
  {vname = "CAKEMLDIR", path = OS.FileSys.fullPath (valOf (OS.Process.getEnv "CAKEMLDIR"))};
val _ = loadPath := ["cake", "hol"] @ !loadPath;
val _ = load "presentedClockMergeExecutionTheory";
val _ = let
  open HolKernel
  val ast = boolSyntax.rhs (concl presentedClockMergeExecutionTheory.pcm_ast_def)
  val encode = prim_mk_const {Thy = "exportEncoding", Name = "serialize_kernel"}
  val bytes = stringSyntax.fromHOLstring
    (boolSyntax.rhs (concl (bossLib.EVAL (mk_comb (encode, ast)))))
  val path = "cake/clockMerge.sexp"
in
  if OS.Process.getEnv "CLOCK_MERGE_REGENERATE" = SOME "1" then
    let val out = TextIO.openOut path
    in TextIO.output (out, bytes); TextIO.closeOut out end
  else
    let val input = TextIO.openIn path
        val stored = TextIO.inputAll input before TextIO.closeIn input
    in if bytes = stored then print "Verified clock merge compiler input.\n"
       else raise Fail (path ^ " differs from the checked declaration") end
end;
