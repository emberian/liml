Theory generativeCustodyExecution
Ancestors generativeCustody generativeFrameRosterExecution generativeFrameRosterTranslation
          generativeFrameServiceTranslation generativeFrameRosterWire generativeFrameInquiry
          generativeFrameAdmission generativeFrameWire generativeFrame dependentFrameDemand
          ml_translator
Libs preamble

(* The issue table stands on its own. All later questions use the actual
   returned offer, which retains the declaration image and route clock. *)
Definition gcu_issued_def:
  gcu_issued issued (k,p,d,c,h,path,rows) env plan offered <=>
    gf_scope rows [] = SOME env /\ gf_compile env k p d c = SOME plan /\
    gf_run NONE issued env h path plan = [1] /\
    AppReturns (LIST_TYPE NUM
        (0::(gfw_put_rows issued ++ gfw_put_image (k,p,d,c,h,path,rows))))
      gfr_service_v (LIST_TYPE NUM offered)
End

Theorem gcu_native_reissue:
  gcu_issued os (k,p,d,c,h,path,rows) env plan offered ==>
  (gcu_issued ns (k,p,d,c,h,path,rows) env plan offered <=>
   gf_run NONE ns env h path plan = [1]) /\
  (AppReturns (LIST_TYPE NUM
       (0::(gfw_put_rows ns ++ gfw_put_image (k,p,d,c,h,path,rows))))
      gfr_service_v (LIST_TYPE NUM [2]) <=>
   gf_run NONE ns env h path plan <> [1])
Proof
  simp[gcu_issued_def,gfr_returns_exact,gfr_shared_commands,gfw_wire_issue,gfw_issue_def] >>
  strip_tac >> gvs[] >> rw[]
QED

Definition gcu_receives_def:
  gcu_receives command a facts offered out <=>
    AppReturns (LIST_TYPE NUM (command::a::(gfw_put_rows facts ++ offered)))
      gfr_service_v (LIST_TYPE NUM out)
End

Definition gcu_delivered_def:
  gcu_delivered key dest act path a =
    [3;key;dest;a;rq_ticket_move path a;gf_answer act (rq_ticket_move path a);
     rq_clock_code path]
End

(* The same issued envelope supports both questions in a receiving vat.
   Arbitrary extra standing grants are assessed against the ordered quote. *)
Theorem gcu_native_quote_delivery:
  gcu_issued issued (k,p,d,c,h,path,rows) env (GFPlan key w dest act) offered ==>
  let facts = gcu_facts auth scope standing rs;
      missing = gcu_quote auth scope standing rs (gf_debts env h path key w a)
  in
    (gcu_receives 2 a facts offered encoded <=> encoded = 4::gfw_put_rows missing) /\
    (gcu_receives 1 a (facts ++ extra) offered (gcu_delivered key dest act path a) <=>
     EVERY (λf. MEM f extra) missing) /\
    (gcu_receives 1 a (facts ++ extra) offered [2] <=>
     ?f. MEM f missing /\ ~MEM f extra)
Proof
  simp[gcu_issued_def,gcu_receives_def,gcu_delivered_def,LET_THM,gcu_quote_def,
       gfr_preserves_execution] >> strip_tac >>
  mp_tac (Q.INST [`home` |-> `h`,`permit` |-> `w`,`action` |-> `act`,
    `current` |-> `gcu_facts auth scope standing rs`,`quote` |-> `encoded`]
    gfa_native_outstanding) >>
  mp_tac (Q.INST [`current` |-> `gcu_facts auth scope standing rs`] gfr_native_case_refusal) >>
  asm_simp_tac (srw_ss()) [gfr_preserves_execution,df_missing_mem,LET_THM] >>
  metis_tac[]
QED

Theorem gcu_native_explained_quote:
  gcu_issued issued (k,p,d,c,h,path,rows) env (GFPlan key w dest act) offered ==>
  (gcu_receives 2 a (gcu_facts auth scope standing rs) offered encoded <=>
   encoded = 4::gfw_put_rows (MAP FST (FILTER (λentry. SND entry = GCMissing)
     (gcu_explain auth scope standing rs (gf_debts env h path key w a)))))
Proof
  simp[gcu_explain_missing] >>
  metis_tac[SIMP_RULE (srw_ss()) [LET_THM] gcu_native_quote_delivery]
QED

Theorem gcu_native_scope_change:
  gcu_issued issued (k,p,d,c,h,path,rows) env (GFPlan key w dest act) offered ==>
  let facts = gcu_facts auth fresh ns newrs;
      delta = gcu_delta auth old os oldrs fresh ns newrs (gf_debts env h path key w a)
  in
    (gcu_receives 2 a facts offered encoded <=> encoded = 4::gfw_put_rows delta) /\
    (gcu_receives 1 a (facts ++ extra) offered (gcu_delivered key dest act path a) <=>
     EVERY (λf. MEM f extra) delta) /\
    (gcu_receives 1 a (facts ++ extra) offered [2] <=>
     ?f. MEM f delta /\ ~MEM f extra)
Proof
  simp[LET_THM,gcu_delta_exact] >>
  metis_tac[SIMP_RULE (srw_ss()) [LET_THM] gcu_native_quote_delivery]
QED

(* Querying after an incomplete repair shows the unpaid subsequence of the
   previous quote in exactly its former order. A qualifying proof and a
   standing grant remove the same fact from the receiver's outstanding list. *)
Theorem gcu_native_partial_replacement:
  gcu_issued issued (k,p,d,c,h,path,rows) env (GFPlan key w dest act) offered ==>
  let ds = gf_debts env h path key w a;
      facts = gcu_facts auth scope (standing ++ grants) (rs ++ more);
      missing = FILTER (gcu_uncovered grants (gcu_paid auth scope more))
                       (gcu_quote auth scope standing rs ds)
  in
    (gcu_receives 2 a facts offered encoded <=> encoded = 4::gfw_put_rows missing) /\
    (gcu_receives 1 a facts offered (gcu_delivered key dest act path a) <=> missing = []) /\
    (gcu_receives 1 a facts offered [2] <=> missing <> [])
Proof
  strip_tac >>
  mp_tac (Q.INST [`standing` |-> `standing ++ grants`,`rs` |-> `rs ++ more`,
                  `extra` |-> `[]`] gcu_native_quote_delivery) >>
  asm_simp_tac (srw_ss()) [LET_THM,gcu_partial_replacement,EVERY_MEM] >>
  Cases_on `FILTER (gcu_uncovered grants (gcu_paid auth scope more))
            (gcu_quote auth scope standing rs (gf_debts env h path key w a))` >>
  simp[] >> metis_tac[]
QED

(* Old receipts are carried in the candidate custody list. Scope checking
   discards them even when a receiver has no alternative payer. An independent
   qualified replacement or standing grant can still discharge the same debt. *)
Theorem gcu_native_replacement:
  gcu_issued issued (k,p,d,c,h,path,rows) env (GFPlan key w dest act) offered /\
  old <> fresh /\ EVERY (λr. gcu_bound r = old) retired ==>
  let ds = gf_debts env h path key w a;
      facts = gcu_facts auth fresh standing (retired ++ replacements)
  in
    (gcu_receives 1 a facts offered (gcu_delivered key dest act path a) <=>
     EVERY (λf. MEM f standing \/ MEM f (gcu_paid auth fresh replacements)) ds) /\
    (gcu_receives 1 a facts offered [2] <=>
     ?f. MEM f ds /\ ~MEM f standing /\ ~MEM f (gcu_paid auth fresh replacements))
Proof
  simp[LET_THM] >> strip_tac >>
  `gcu_paid auth fresh (retired ++ []) = gcu_paid auth fresh []`
    by metis_tac[gcu_no_migration] >>
  `gcu_paid auth fresh retired = []` by fs[gcu_paid_def] >>
  mp_tac (Q.INST [`scope` |-> `fresh`,`rs` |-> `retired ++ replacements`,
                  `extra` |-> `[]`] gcu_native_quote_delivery) >>
  asm_simp_tac (srw_ss()) [LET_THM,EVERY_MEM,gcu_quote_mem] >>
  metis_tac[]
QED

(* The selection includes the issued envelope and the independent reply. Even
   when a proof for the old selection is carried forward, only a receipt for
   this precise new selection (or a standing grant) can replace its payment. *)
Theorem gcu_native_selected_replacement =
  SIMP_RULE (srw_ss()) [LET_THM,gcu_paid_mem]
    (Q.ISPECL [`offered:num list`, `a:num`, `GCSelection owner offered ticket a`]
      (Q.GENL [`offered`,`a`,`fresh`] gcu_native_replacement));


(* Each recipient supplies its own issued image, reply and authentication
   scope. Both reports are native evaluations; the new one follows its own
   callback's manifest even when no old obligation occurs in that manifest. *)
Theorem gcu_native_reselection:
  gcu_issued issued (k,p,d,c,h,path,rows) env (GFPlan key w dest act) offered /\
  gcu_issued issued' (k',p',d',c',h',path',rows') env' (GFPlan key' w' dest' act') offered' ==>
  let old = GCSelection owner offered ticket a;
      fresh = GCSelection owner' offered' ticket' b;
      oldds = gf_debts env h path key w a;
      newds = gf_debts env' h' path' key' w' b;
      delta = gcu_reselect auth old os ors oldds fresh ns nrs newds
  in
    (gcu_receives 2 a (gcu_facts auth old os ors) offered earlier <=>
     earlier = 4::gfw_put_rows (gcu_quote auth old os ors oldds)) /\
    (gcu_receives 2 b (gcu_facts auth fresh ns nrs) offered' later <=>
     later = 4::gfw_put_rows delta) /\
    (gcu_receives 1 b (gcu_facts auth fresh ns nrs ++ extra) offered'
       (gcu_delivered key' dest' act' path' b) <=> EVERY (λf. MEM f extra) delta)
Proof
  simp[LET_THM,gcu_reselect_exact] >> strip_tac >>
  metis_tac[SIMP_RULE (srw_ss()) [LET_THM] gcu_native_quote_delivery]
QED
