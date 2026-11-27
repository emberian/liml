(* Run from the repository root, with one space-delimited list of naturals per
   input line. An empty line denotes the empty list. EVAL returns a theorem
   for each application of the same function translated into the worker. *)
val _ = Option.app
  (fn path => holpathdb.extend_db {vname = "CAKEMLDIR", path = OS.FileSys.fullPath path})
  (OS.Process.getEnv "CAKEMLDIR");
val _ = loadPath := ["hol", "cake"] @ !loadPath;
val _ = load "vatWireTheory";

open HolKernel;
val wire = prim_mk_const {Thy = "vatWire", Name = "vat_wire"};

fun evaluate line =
  let
    val tokens = String.tokens Char.isSpace line
    val numbers = map (numSyntax.mk_numeral o Arbnum.fromString) tokens
    val packet = listSyntax.mk_list (numbers, numSyntax.num)
    val equation = bossLib.EVAL (mk_comb (wire, packet))
    val (answer, _) = listSyntax.dest_list (boolSyntax.rhs (concl equation))
    val digits = map (Arbnum.toString o numSyntax.dest_numeral) answer
  in
    print ("VAT_WIRE " ^ String.concatWith " " digits ^ "\n")
  end;

fun drain () =
  case TextIO.inputLine TextIO.stdIn of
    NONE => ()
  | SOME line => (evaluate line; drain ());

val _ = drain ();
