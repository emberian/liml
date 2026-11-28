(*
  The display vat: the translated declarations of the display, then the
  journaling shim, then the host loop (vatHost).

    display_prog = display_decs ++ shim_decs ++ host_decs ...

  This is the program that is compiled in the logic (../displayc) and run.
  vatHost's construction makes it a vat whose resident is the HOL function
  dturn, so the theorems of ../display are about what it does:

    display_prog_vat_tree   it follows the journaling discipline (so
                            vatNode's crash refinement, t1's resume and
                            deep/screenshot's cuts apply to it)
    display_prog_mrun       its output on a journal is dturn folded over it
    display_vat_frame       after any journal, the vat continues as the host
                            of dturn in a state whose frame is the painter's
                            composition of its scene
*)
Theory displayProg
Ancestors
  display displayTrans vatProg vatNode vatHostProg vatHostTree vatHost
Libs
  preamble ml_translatorLib ml_progLib vatHostLib

val _ = translation_extends "displayTrans";

(* everything the translator declared, std_prelude included *)
Definition display_decs_def:
  display_decs = ^(vatHostLib.current_prog ())
End

Definition display_prog_def:
  display_prog = host_prog display_decs «dturn_str» «dinit_st» «dboot_str»
End

val disp = vatHostLib.host_prog_thms
  { tn = “«dturn_str»”, inn = “«dinit_st»”, bn = “«dboot_str»”,
    turn_cert = dturn_str_cert, init_cert = dinit_st_cert,
    boot_cert = dboot_str_cert, prog_def = SOME display_decs_def };

Theorem display_prog_host_tree =
  REWRITE_RULE [GSYM display_prog_def] (#host_tree disp)

Theorem display_prog_vat_tree =
  REWRITE_RULE [GSYM display_prog_def] (#vat_tree disp)

Theorem display_prog_mrun =
  REWRITE_RULE [GSYM display_prog_def] (#mrun disp)

(* ---------- from strings back to the display's own functions ---------- *)

(* a journal record as the numbers dturn reads *)
Definition rec_nums_def:
  rec_nums (r : word8 list) = MAP w2n r
End

Theorem dturn_str_rec:
  dturn_str st (rec_str r) =
    (FST (dturn st (rec_nums r)), MAP bytes_str (SND (dturn st (rec_nums r))))
Proof
  simp[dturn_str_def, rec_str_def, rec_nums_def, MAP_MAP_o,
       combinTheory.o_DEF, ORD_CHR, w2n_lt_256] >>
  pairarg_tac >> gvs[] >>
  gvs[SRULE [combinTheory.o_DEF] (GSYM MAP_MAP_o), ETA_AX]
QED

Theorem run_state_dturns:
  ∀J st. run_state dturn_str st J = dturns st (MAP rec_nums J)
Proof
  Induct >> simp[run_state_def, dturns_def, dturn_str_rec]
QED

(* The running vat and the display theorems meet here.  For any journal J
   of well-formed records: the sequential machine M (which the journaling
   node refines through any crashes) emits the boot messages and then dturn
   folded over J; it continues as the host of dturn in the state S that
   dturn reaches on J; and the frame S holds, which is what the next turn
   patches and hit-tests, is the painter's composition of S's scene. *)
Theorem display_vat_frame:
  EVERY rec_ok J ∧ D = dturns dinit (MAP rec_nums J) ⇒
  ∃t'. mrun (itree_semantics display_prog) J
         (MAP str_bytes dboot_str ++ run_outs dturn_str dinit_st J) t' ∧
       host_tree dturn_str D [] t' ∧
       D.frame = compose D.wd D.ht D.scene
Proof
  strip_tac >>
  drule (CONJUNCT2 display_prog_mrun) >> strip_tac >>
  qexists_tac `t'` >>
  gvs[run_state_dturns, dinit_st_def] >>
  metis_tac[dturns_inv, dinit_inv, inv_def]
QED
