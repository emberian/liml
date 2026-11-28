(* Regenerate or compare the exact compiler input for the routing closure. *)
val _ = holpathdb.extend_db {vname = "CAKEMLDIR", path = OS.FileSys.fullPath (valOf (OS.Process.getEnv "CAKEMLDIR"))};
val _ = loadPath := ["cake", "hol"] @ !loadPath;
val _ = load "interactionNetExecutionTheory";
val _ = let open HolKernel
  val ast = boolSyntax.rhs (concl interactionNetExecutionTheory.inet_ast_def)
  val encode = prim_mk_const {Thy="exportEncoding", Name="serialize_kernel"}
  val bytes = stringSyntax.fromHOLstring (boolSyntax.rhs (concl (bossLib.EVAL (mk_comb (encode,ast)))))
  val file = "cake/interactionNet.sexp"
  in if OS.Process.getEnv "INET_REGENERATE" = SOME "1" then
       let val out = TextIO.openOut file in TextIO.output (out,bytes); TextIO.closeOut out end
     else let val input = TextIO.openIn file
              val stored = TextIO.inputAll input before TextIO.closeIn input
          in if bytes = stored then print "Verified routing compiler input.\n" else raise Fail file end end;
