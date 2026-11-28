(* Export or compare only the declarations implementing package application. *)
fun setting key fallback = getOpt (OS.Process.getEnv key, fallback);
val _ = holpathdb.extend_db {vname = "CAKEMLDIR",
  path = OS.FileSys.fullPath (valOf (OS.Process.getEnv "CAKEMLDIR"))};
val _ = loadPath := [setting "FUNCTION_TRANSLATION_DIR" "cake", "cake", "hol"] @ !loadPath;
val _ = load "conversionFunctionTranslationTheory";
open HolKernel;

val program = boolSyntax.rhs (concl conversionFunctionTranslationTheory.fct_ast_def);
val serialize = prim_mk_const {Thy = "exportEncoding", Name = "serialize_kernel"};
val result = bossLib.EVAL (mk_comb (serialize, program));
val bytes = stringSyntax.fromHOLstring (boolSyntax.rhs (concl result));
val path = setting "FUNCTION_EXPORT_PATH" "cake/function.sexp";

val () =
  if OS.Process.getEnv "FUNCTION_REGENERATE_KERNEL" = SOME "1" then
    let val output = TextIO.openOut path
    in TextIO.output (output, bytes); TextIO.closeOut output end
  else
    let val input = TextIO.openIn path
        val stored = TextIO.inputAll input before TextIO.closeIn input
    in
      if stored = bytes then
        print ("Verified " ^ Int.toString (size bytes) ^ " function-service parser input bytes.\n")
      else raise Fail (path ^ " differs from the certified function service")
    end;
