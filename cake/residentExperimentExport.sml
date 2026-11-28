(* With the observer theory built, serialize its checked declarations into
   OBSERVER_SEXP. The native harness takes the word-list function rew_wire. *)
fun export_env name = Option.valOf (OS.Process.getEnv name);
val _ = holpathdb.extend_db {vname = "CAKEMLDIR", path = OS.FileSys.fullPath (export_env "CAKEMLDIR")};
val _ = loadPath := ["cake", "hol"] @ !loadPath;
val _ = load "residentExperimentTranslationTheory";
val _ =
  let open HolKernel
      val program = boolSyntax.rhs (concl residentExperimentTranslationTheory.rew_ast_def)
      val serializer = prim_mk_const {Thy="exportEncoding",Name="serialize_kernel"}
      val bytes = stringSyntax.fromHOLstring (boolSyntax.rhs (concl (bossLib.EVAL (mk_comb (serializer,program)))))
      val out = TextIO.openOut (export_env "OBSERVER_SEXP")
  in TextIO.output (out,bytes); TextIO.closeOut out end;
