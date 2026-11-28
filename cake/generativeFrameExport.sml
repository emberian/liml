(* After building generativeFrameServiceTranslationTheory, compare the portable AST with HOL4:
   "$HOLDIR/bin/hol" --holstate="$CAKEMLDIR/misc/cakeml-heap" < cake/generativeFrameExport.sml
   Set GENERATIVE_FRAME_REGENERATE=1 to write a new AST, then use the pinned v3400
   compiler: CAKE_DIR=/path/to/toolchain cake/generativeFrameWorker --regenerate. *)
val _ = holpathdb.extend_db {vname = "CAKEMLDIR", path = OS.FileSys.fullPath (valOf (OS.Process.getEnv "CAKEMLDIR"))};
val _ = loadPath := ["cake", "hol"] @ !loadPath;
val _ = load "generativeFrameServiceTranslationTheory";
val _ =
  let open HolKernel
      val ast = boolSyntax.rhs (concl generativeFrameServiceTranslationTheory.gfa_ast_def)
      val encode = prim_mk_const {Thy = "exportEncoding", Name = "serialize_kernel"}
      val bytes = stringSyntax.fromHOLstring (boolSyntax.rhs (concl (bossLib.EVAL (mk_comb (encode, ast)))))
      val name = "cake/generativeFrame.sexp"
  in if OS.Process.getEnv "GENERATIVE_FRAME_REGENERATE" = SOME "1" then
       let val out = TextIO.openOut name
       in TextIO.output(out, bytes); TextIO.closeOut out end
     else let val input = TextIO.openIn name
              val stored = TextIO.inputAll input before TextIO.closeIn input
          in if stored = bytes then print "Verified generative frame compiler input.\n" else raise Fail name end
  end;
