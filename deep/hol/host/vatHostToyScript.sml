(*
  A small translated resident, to check that host_prog_host_tree really
  instantiates on a program produced by the CakeML translator, and as the
  recipe for doing so.

  The state is a number.  A turn adds the third byte of the record to it
  and emits two messages: the new total as one byte, and the record.
*)
Theory vatHostToy
Ancestors
  mlstring ml_translator ml_prog std_prelude itree_semantics
  vatNode vatHostProg vatHostTree vatHost
Libs
  preamble ml_translatorLib ml_progLib vatHostLib

val _ = translation_extends "std_prelude";

Definition toy_turn_def:
  toy_turn (n:num) (s:mlstring) =
    let m = n + (if 2 < strlen s then ORD (strsub s 2) else 0) in
      (m, [implode [CHR (m MOD 256)]; s])
End

Definition toy_init_def:
  toy_init = 7:num
End

Definition toy_boot_def:
  toy_boot = [«toy»; «ready»]
End

val toy_turn_cert = translate toy_turn_def;
val toy_init_cert = translate toy_init_def;
val toy_boot_cert = translate toy_boot_def;

(* the program: everything the translator produced, then the shim and the
   event loop *)
Definition toy_decs_def:
  toy_decs = ^(vatHostLib.current_prog ())
End

Definition toy_prog_def:
  toy_prog = host_prog toy_decs «toy_turn» «toy_init» «toy_boot»
End

val toy = vatHostLib.host_prog_thms
  { tn = “«toy_turn»”, inn = “«toy_init»”, bn = “«toy_boot»”,
    turn_cert = toy_turn_cert, init_cert = toy_init_cert,
    boot_cert = toy_boot_cert, prog_def = SOME toy_decs_def };

Theorem toy_prog_host_tree =
  REWRITE_RULE [GSYM toy_prog_def] (#host_tree toy)

Theorem toy_prog_vat_tree =
  REWRITE_RULE [GSYM toy_prog_def] (#vat_tree toy)

Theorem toy_prog_mrun =
  REWRITE_RULE [GSYM toy_prog_def] (#mrun toy)

(* The statement is not empty: on one record whose third byte is 5 the
   machine emits the two boot messages, then the byte 12 = 7 + 5, then the
   record. *)
Theorem toy_prog_one_record:
  LENGTH q = 63 ∧ EL 1 q = 5w ⇒
  ∃t'. mrun (itree_semantics toy_prog) [1w::q]
         [str_bytes «toy»; str_bytes «ready»; [12w]; 1w::q] t'
Proof
  strip_tac >>
  qspec_then `[1w::q]` mp_tac (CONJUNCT2 toy_prog_mrun) >>
  simp[rec_ok_def] >> strip_tac >>
  qexists_tac `t'` >>
  pop_assum kall_tac >> pop_assum mp_tac >>
  `LENGTH (1w::q) = 64 ∧ EL 2 (1w::q) = 5w` by simp[] >>
  qabbrev_tac `r = 1w::q` >>
  simp[run_outs_def, toy_boot_def, toy_init_def, toy_turn_def, rec_str_def,
       str_bytes_def, EL_MAP, ORD_CHR, w2n_lt_256] >>
  simp[MAP_MAP_o, combinTheory.o_DEF, ORD_CHR, w2n_lt_256] >>
  `ORD (CHR ((ORD (CHR 5) + 7) MOD 256)) = 12` by EVAL_TAC >>
  fs[]
QED
