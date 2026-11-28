Theory generativeFrameServiceTranslation
Ancestors generativeFrameTranslation generativeFrameInquiry generativeFrameAdmission
          generativeFrameWire generativeFrame dependentFrameDemand wordWorkerResult exportEncoding ml_translator
Libs preamble ml_translatorLib

val _ = translation_extends "generativeFrameTranslation";
val _ = use_full_type_names := false;
val _ = List.app (ignore o translate o REWRITE_RULE [ml_translatorTheory.MEMBER_INTRO])
  [listTheory.FILTER, listTheory.nub_def, df_missing_def, gf_lexical_debts_def, gf_debts_def, gfa_quote_def];
val _ = next_ml_names := ["gfa_service"];
val service_cert = translate gfa_service_def;
Theorem gfa_returns_exact = MATCH_MP word_worker_exact service_cert

(* A recipient can use the exact envelope and query result from distinct runs
   of the native closure. Growth may add arbitrary new replies; only the
   selected answer determines the required extensions of the receiving cut. *)
Theorem gfa_native_outstanding:
  gf_scope rows [] = SOME env /\ gf_compile env k p d c = SOME (GFPlan key permit dest action) /\
  gf_run NONE issued env home path (GFPlan key permit dest action) = [1] /\
  AppReturns (LIST_TYPE NUM (0::(gfw_put_rows issued ++ gfw_put_image (k,p,d,c,home,path,rows))))
    gfa_service_v (LIST_TYPE NUM offered) ==>
  let missing = df_missing current (gf_debts env home path key permit a) in
    ALL_DISTINCT missing /\
    (AppReturns (LIST_TYPE NUM (2::a::(gfw_put_rows current ++ offered)))
       gfa_service_v (LIST_TYPE NUM quote) <=> quote = 4::gfw_put_rows missing) /\
    (AppReturns (LIST_TYPE NUM (1::a::(gfw_put_rows (current ++ extra) ++ offered)))
       gfa_service_v (LIST_TYPE NUM
         [3;key;dest;a;rq_ticket_move path a;gf_answer action (rq_ticket_move path a);rq_clock_code path])
     <=> EVERY (\f. MEM f extra) missing)
Proof
  PURE_REWRITE_TAC [gfa_returns_exact,LET_THM] >> BETA_TAC >>
  strip_tac >> qpat_x_assum `_ = offered` (SUBST1_TAC o SYM) >>
  conj_tac >- simp[df_missing_distinct] >> conj_tac
  >- (mp_tac (Q.INST [`w` |-> `permit`, `act` |-> `action`] gfa_issued_quote) >> simp[] >> metis_tac[]) >>
  PURE_REWRITE_TAC [gfa_issue_passthrough,gfa_deliver_passthrough] >>
  irule gfw_resume_at_cut >> simp[]
QED

val state = get_ml_prog_state () |> ml_progLib.clean_state |> ml_progLib.remove_snocs;
Definition gfa_ast_def:
  gfa_ast = ^(ml_progLib.get_prog state)
End
Theorem gfa_declarations =
  ml_progLib.get_Decls_thm state |> PURE_REWRITE_RULE [GSYM gfa_ast_def]
Theorem gfa_parse_roundtrip = Q.INST [`ds` |-> `gfa_ast`] serialize_kernel_roundtrip
val env = List.nth (snd (strip_comb (concl gfa_declarations)), 3);
Theorem gfa_lookup = ml_progLib.nsLookup_conv “nsLookup ^env.v (Short «gfa_service»)”
