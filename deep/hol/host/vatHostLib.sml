(*
  Instantiate vatHostTheory.host_prog_host_tree for the program the CakeML
  translator has produced so far.  Every hypothesis of that theorem is
  discharged here: the Decls theorem comes from the translator's program
  state, the rest by evaluation.
*)
structure vatHostLib :> vatHostLib =
struct

open HolKernel boolLib bossLib ml_progLib ml_translatorLib
open ml_progTheory vatHostProgTheory vatHostTreeTheory vatHostTheory

fun the_state () = ml_progLib.remove_snocs (get_ml_prog_state ())

fun current_prog () = ml_progLib.get_prog (the_state ())

fun dest_cert th =
  let val (f, args) = strip_comb (concl th)
  in case args of
       [] => raise mk_HOL_ERR "vatHostLib" "dest_cert" "not a certificate"
     | _ => (list_mk_comb (f, List.take (args, length args - 2)),
             el (length args - 1) args, last args)
  end

fun host_prog_thms {tn, inn, bn, turn_cert, init_cert, boot_cert, prog_def} =
  let
    val st = the_state ()
    val ML_code (ss, _, _, _) = st
    val decls = ml_progLib.get_Decls_thm st
    val (_, args) = strip_comb (concl decls)
    val (ffi_st, P, envP, sP) =
      case args of [_, a, b, c, d] => (a, b, c, d)
                 | _ => raise mk_HOL_ERR "vatHostLib" "host_prog_thms"
                                "unexpected Decls theorem"
    val ffi = rand ffi_st
    val (_, _, turn_v) = dest_cert turn_cert
    val (_, _, init_v) = dest_cert init_cert
    val (_, _, boot_v) = dest_cert boot_cert
    fun ev name conv tm =
      EQT_ELIM (conv tm)
      handle HOL_ERR _ =>
        raise mk_HOL_ERR "vatHostLib" "host_prog_thms"
                ("could not establish: " ^ name ^ "\n" ^ term_to_string
                   (rhs (concl (QCONV conv tm))))
    val syntax_ok =
      ev "prog_syntax_ok"
         (REWRITE_CONV [prog_syntax_ok_def, init_env_def] THENC EVAL)
         “prog_syntax_ok ^P”
    val ffi_same =
      ev "the program leaves the FFI state alone"
         (SIMP_CONV (srw_ss()) ss)
         “(^sP).ffi = ^ffi”
    val env_ok =
      ev "the names are bound to the certified values"
         (REWRITE_CONV [host_env_ok_def, extend_start_env] THENC EVAL)
         “host_env_ok (^envP +++ start_env) ^tn ^inn ^bn ^turn_v ^init_v ^boot_v”
    fun fresh nm =
      ev "a name clashes with host_names" EVAL “¬MEM ^nm host_names”
    val hyps = LIST_CONJ [decls, syntax_ok, ffi_same, env_ok,
                          fresh tn, fresh inn, fresh bn,
                          turn_cert, init_cert, boot_cert]
    val fold = case prog_def of
                 NONE => I
               | SOME d => CONV_RULE (DEPTH_CONV (REWR_CONV (GSYM d)))
    fun inst th = fold (MATCH_MP th hyps)
  in
    { host_tree = inst host_prog_host_tree,
      vat_tree = inst host_prog_vat_tree,
      mrun = inst host_prog_mrun }
  end

end
