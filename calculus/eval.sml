(* One encoded judgment per line. The AST decoder and checker reduce in HOL.
   The marker is printed only after EVAL has produced a kernel equality. *)
val _ = Option.app
  (fn path => holpathdb.extend_db {vname="CAKEMLDIR", path=OS.FileSys.fullPath path})
  (OS.Process.getEnv "CAKEMLDIR");
val _ = loadPath := ["hol","cake"] @ !loadPath;
val _ = load "vatWireTheory";
open HolKernel;
val dispatch = prim_mk_const {Thy="vatWire", Name="vat_wire"};
fun evaluate s =
  let
    val tokens = String.tokens Char.isSpace s;
    val words = listSyntax.mk_list (map (numSyntax.mk_numeral o Arbnum.fromString) tokens, numSyntax.num);
    val equation = bossLib.EVAL (mk_comb (dispatch, words));
    val (result,_) = listSyntax.dest_list (boolSyntax.rhs (concl equation));
    val digits = map (Arbnum.toString o numSyntax.dest_numeral) result;
  in print ("CALCULUS_RESULT " ^ String.concatWith " " digits ^ "\n") end;
fun drain () = case TextIO.inputLine TextIO.stdIn of NONE => () | SOME s => (evaluate s; drain ());
val _ = drain ();
