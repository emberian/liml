(* One encoded judgment per line. The AST decoder and checker reduce in HOL.
   The marker is printed only after EVAL has produced a kernel equality. *)
val _ = Option.app
  (fn path => holpathdb.extend_db {vname="CAKEMLDIR", path=OS.FileSys.fullPath path})
  (OS.Process.getEnv "CAKEMLDIR");
val _ = loadPath := ["hol","cake"] @ !loadPath;
val _ = load "calculusWireTheory";
open HolKernel;
fun constant thy name = prim_mk_const {Thy=thy, Name=name};
fun decide 17 = constant "calculusWire" "rc_check_wire"
  | decide 18 = constant "calculusWire" "rc_inst_wire"
  | decide 19 = (load "residentConvertedTypingTheory";
                 mk_comb (constant "calculusWire" "rc_check_wire_with",
                          constant "residentConvertedTyping" "cv_decide"))
  | decide 20 = mk_comb (constant "calculusWire" "rc_inst_wire_with",
                         constant "residentChecker" "rc_run_inst")
  | decide _ = raise Fail "unknown calculus judgment";
fun evaluate s =
  let
    val (opname, args) = case String.tokens Char.isSpace s of
                           x::xs => (valOf (Int.fromString x), xs)
                         | [] => raise Fail "missing calculus judgment";
    val words = listSyntax.mk_list (map (numSyntax.mk_numeral o Arbnum.fromString) args, numSyntax.num);
    val equation = bossLib.EVAL (mk_comb (decide opname, words));
    val (result,_) = listSyntax.dest_list (boolSyntax.rhs (concl equation));
    val digits = map (Arbnum.toString o numSyntax.dest_numeral) result;
  in print ("CALCULUS_RESULT " ^ String.concatWith " " digits ^ "\n") end;
fun drain () = case TextIO.inputLine TextIO.stdIn of NONE => () | SOME s => (evaluate s; drain ());
val _ = drain ();
