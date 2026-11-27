(* The frontend supplies names from a fixed vocabulary and a closed dprog literal.
   EVAL decides scope and computes every outcome. Serialisation below only reads
   the data constructors on the right-hand side of the kernel's equalities. *)
val _ = loadPath := "hol" :: !loadPath;
val _ = load "dynamicVatModelTheory";
val _ = load "dynamicHandoffTheory";
open HolKernel residentDynamicsTheory dynamicVatModelTheory;
fun read_line () =
  case TextIO.inputLine TextIO.stdIn of
    NONE => raise Fail "incomplete resident evaluation request"
  | SOME s => String.concatWith " " (String.tokens Char.isSpace s);
fun registry "online" = "online_dock" | registry "offline" = "offline_dock" | registry _ = raise Fail "unknown registry";
val handler = registry (read_line ());
val start = case read_line () of
    "fresh" => "initial_vat"
  | "direct" => "(run_world online_dock home_run)"
  | "visited" => "(run_world online_dock visited_run)"
  | _ => raise Fail "unknown history";
fun parse s = Parse.Term [QUOTE s];
fun eval term = boolSyntax.rhs (concl (bossLib.EVAL term));
fun quoted s = "\"" ^ s ^ "\"";
fun object fs = "{" ^ String.concatWith "," (map (fn (k,v) => quoted k ^ ":" ^ v) fs) ^ "}";
fun array xs = "[" ^ String.concatWith "," xs ^ "]";
fun datum t =
  if numSyntax.is_numeral t then Arbnum.toString (numSyntax.dest_numeral t)
  else if aconv t boolSyntax.T then "true"
  else if aconv t boolSyntax.F then "false"
  else if optionSyntax.is_none t then "null"
  else if optionSyntax.is_some t then datum (optionSyntax.dest_some t)
  else if listSyntax.is_list t then array (map datum (#1 (listSyntax.dest_list t)))
  else if pairSyntax.is_pair t then
    let val (a,b) = pairSyntax.dest_pair t in array [datum a,datum b] end
  else let val (head,args) = strip_comb t;
           val name = #Name (dest_thy_const head)
       in case args of [] => quoted name
                     | [x] => object [(name,datum x)]
                     | _ => object [(name,array (map datum args))] end;
val world_view =
  parse "(\\(s:proof_vat). (s.present_cut,s.grant_epoch,s.grant_enabled,s.object_version,s.written_value,s.current_ref,s.proof_log))";
fun world w =
  let val values = map datum (pairSyntax.strip_pair (eval (mk_comb (world_view,w))))
      val fields = ["cut","grant_epoch","grant_enabled","version","written","current_proof","proof_log"]
  in object (ListPair.zipEq (fields,values)) end;
fun show_run t =
  let val (trace,rest) = pairSyntax.dest_pair t
      val (w,outcome) = pairSyntax.dest_pair rest
  in object [("trace",datum trace),("outcome",datum outcome),("world",world w)] end;
val p = read_line ();
val prefix = case read_line () of
    "none" => NONE | label => SOME (registry label,read_line ());
fun scope n term = aconv (eval (parse ("dscoped " ^ Int.toString n ^ " " ^ term))) boolSyntax.T;
fun execute h term env w =
  let val apply = parse ("dexec " ^ h ^ " " ^ term)
      val call = list_mk_comb (apply,[listSyntax.mk_list (env,numSyntax.num),w])
  in #1 (listSyntax.dest_list (eval call)) end;
(* dhand computes every origin/resumption pair in the kernel. *)
fun show_handoff t =
  let val (origin,runs) = pairSyntax.dest_pair t
  in object [("prefix",show_run origin),("resumptions",array (map show_run (#1 (listSyntax.dest_list runs))))] end;
fun handoffs h q initial =
  let val apply = parse ("dhand " ^ h ^ " " ^ q ^ " " ^ handler ^ " " ^ p ^ " []")
  in #1 (listSyntax.dest_list (eval (mk_comb (apply,initial)))) end;
val result =
  if (case prefix of NONE => scope 0 p | SOME (_,q) => scope 0 q andalso scope 1 p) then
    let val initial = eval (parse start)
        val runs = case prefix of
                     NONE => ("runs",array (map show_run (execute handler p [] initial)))
                   | SOME (h,q) => ("carries",array (map show_handoff (handoffs h q initial)))
    in object [("scoped","true"),("initial",world initial),runs] end
  else object [("scoped","false"),("runs","[]")];
val _ = print ("RESIDENT_RUN " ^ result ^ "\n");
