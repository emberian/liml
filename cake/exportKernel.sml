(* Run from the repository root. Re-evaluate the serializer on the exact AST
   in the compiled theory. This check also runs on a warm Holmake cache. *)
fun env name = Option.valOf (OS.Process.getEnv name);
val _ = holpathdb.extend_db {vname = "CAKEMLDIR", path = OS.FileSys.fullPath (env "CAKEMLDIR")};
val _ = loadPath := ["cake", "hol"] @ !loadPath;
val _ = load "vatTranslationTheory";
open HolKernel;

val closed_program = boolSyntax.rhs (concl vatTranslationTheory.kernel_ast_def);
val serializer = prim_mk_const {Thy = "exportEncoding", Name = "serialize_kernel"};
val encoding = bossLib.EVAL (mk_comb (serializer, closed_program));
val bytes = stringSyntax.fromHOLstring (boolSyntax.rhs (concl encoding));
val path = "cake/kernel.sexp";

val () =
  if OS.Process.getEnv "VAT_REGENERATE_KERNEL" = SOME "1" then
    let val out = TextIO.openOut path
    in TextIO.output (out, bytes); TextIO.closeOut out end
  else
    let val input = TextIO.openIn path
        val stored = TextIO.inputAll input before TextIO.closeIn input
    in
      if bytes = stored then
        print ("Verified " ^ Int.toString (size bytes) ^ " CakeML parser input bytes.\n")
      else raise Fail "cake/kernel.sexp differs from the kernel-checked export"
    end;
