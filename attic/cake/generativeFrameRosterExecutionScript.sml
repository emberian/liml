Theory generativeFrameRosterExecution
Ancestors generativeFrameRosterTranslation generativeFrameServiceTranslation generativeFrameRosterReadback
          generativeFrameRosterWire generativeFrameRoster generativeFrameDenial generativeFrameInquiry
          generativeFrameAdmission generativeFrameWire generativeFrame dependentFrameDemand ml_translator
Libs preamble

Theorem gfr_preserves_execution:
  command <> 3 ==>
  (AppReturns (LIST_TYPE NUM (command::ws)) gfr_service_v (LIST_TYPE NUM out) <=>
   AppReturns (LIST_TYPE NUM (command::ws)) gfa_service_v (LIST_TYPE NUM out))
Proof simp[gfr_returns_exact,gfa_returns_exact,gfr_service_old]
QED

Theorem gfr_shared_commands:
  gfr_service (0::ws) = gfw_wire (0::ws) /\
  gfr_service (1::a::ws) = gfw_wire (1::a::ws) /\
  gfr_service (2::a::ws) = gfa_service (2::a::ws)
Proof simp[gfr_service_old,gfa_issue_passthrough,gfa_deliver_passthrough]
QED

(* Multiple independent applications can originate in distinct vats. They
   require the same stored offer, not any mutable local in a running worker. *)
Theorem gfr_native_all_deliver:
  gf_scope rows [] = SOME env /\ gf_compile env k p d c = SOME (GFPlan key w dest act) /\
  gf_run NONE issued env h path (GFPlan key w dest act) = [1] /\
  AppReturns (LIST_TYPE NUM (0::(gfw_put_rows issued ++ gfw_put_image (k,p,d,c,h,path,rows))))
    gfr_service_v (LIST_TYPE NUM offered) ==>
  (EVERY (λa. AppReturns (LIST_TYPE NUM (1::a::(gfw_put_rows (current ++ extra) ++ offered)))
    gfr_service_v (LIST_TYPE NUM [3;key;dest;a;rq_ticket_move path a;gf_answer act (rq_ticket_move path a);rq_clock_code path])) rs <=>
   EVERY (λf. MEM f extra) (gfr_quote current env h path key w rs))
Proof
  PURE_REWRITE_TAC [gfr_returns_exact,gfr_shared_commands] >> strip_tac >>
  qpat_x_assum `_ = offered` (SUBST1_TAC o SYM) >> irule gfr_all_deliver >> simp[]
QED

Theorem gfr_native_case_refusal:
  gf_scope rows [] = SOME env /\ gf_compile env k p d c = SOME (GFPlan key w dest act) /\
  gf_run NONE issued env h path (GFPlan key w dest act) = [1] /\
  AppReturns (LIST_TYPE NUM (0::(gfw_put_rows issued ++ gfw_put_image (k,p,d,c,h,path,rows))))
    gfr_service_v (LIST_TYPE NUM offered) ==>
  (AppReturns (LIST_TYPE NUM (1::a::(gfw_put_rows (current ++ extra) ++ offered)))
    gfr_service_v (LIST_TYPE NUM [2]) <=>
   ?f. MEM f (gf_debts env h path key w a) /\ ~MEM f current /\ ~MEM f extra)
Proof
  PURE_REWRITE_TAC [gfr_returns_exact,gfr_shared_commands] >> strip_tac >>
  qpat_x_assum `_ = offered` (SUBST1_TAC o SYM) >>
  mp_tac (Q.INST [`permit` |-> `w`, `action` |-> `act`, `home` |-> `h`] gfw_refusal_exact) >>
  simp[df_missing_mem] >> metis_tac[]
QED

Theorem gfr_native_roster_report:
  gf_scope rows [] = SOME env /\ gf_compile env k p d c = SOME (GFPlan key w dest act) /\
  gf_run NONE issued env h path (GFPlan key w dest act) = [1] /\
  AppReturns (LIST_TYPE NUM (0::(gfw_put_rows issued ++ gfw_put_image (k,p,d,c,h,path,rows))))
    gfr_service_v (LIST_TYPE NUM offered) ==>
  (AppReturns (LIST_TYPE NUM (3::(iwr_list iwr_word rs ++ gfw_put_rows current ++ offered)))
    gfr_service_v (LIST_TYPE NUM encoded) <=>
   gfr_read_report encoded = SOME (gfr_report current env h path key w rs))
Proof
  PURE_REWRITE_TAC [gfr_returns_exact,gfr_read_report_exact] >> strip_tac >>
  qpat_x_assum `_ = offered` (SUBST1_TAC o SYM) >>
  mp_tac (Q.INST [`roster` |-> `rs`, `home` |-> `h`] gfr_service_issued) >> simp[] >> metis_tac[]
QED

(* Dropping any displayed fact really makes the displayed case return the
   refusal row from the machine, even when every other fact has been paid. *)
Theorem gfr_native_reported_refusal:
  gf_scope rows [] = SOME env /\ gf_compile env k p d c = SOME (GFPlan key w dest act) /\
  gf_run NONE issued env h path (GFPlan key w dest act) = [1] /\
  AppReturns (LIST_TYPE NUM (0::(gfw_put_rows issued ++ gfw_put_image (k,p,d,c,h,path,rows))))
    gfr_service_v (LIST_TYPE NUM offered) /\
  AppReturns (LIST_TYPE NUM (3::(iwr_list iwr_word rs ++ gfw_put_rows current ++ offered)))
    gfr_service_v (LIST_TYPE NUM encoded) /\
  gfr_read_report encoded = SOME notes /\ MEM (f,a,leg) notes /\ ~MEM f extra ==>
  MEM a rs /\ gfr_pays env h path key w a leg f /\
  AppReturns (LIST_TYPE NUM (1::a::(gfw_put_rows (current ++ extra) ++ offered)))
    gfr_service_v (LIST_TYPE NUM [2])
Proof
  strip_tac >>
  `gfr_read_report encoded = SOME (gfr_report current env h path key w rs)`
    by (mp_tac gfr_native_roster_report >> asm_rewrite_tac[]) >>
  `notes = gfr_report current env h path key w rs` by metis_tac[SOME_11] >>
  `MEM f (gfr_quote current env h path key w rs) /\ gfr_blame env h path key w rs f = SOME (a,leg)`
    by fs[GSYM gfr_report_row] >>
  `~MEM f current` by fs[gfr_quote_member] >>
  drule gfr_blame_sound >> strip_tac >> asm_rewrite_tac[] >>
  `MEM f (gf_debts env h path key w a)` by metis_tac[gfr_pays_demand] >>
  `?z. MEM z (gf_debts env h path key w a) /\ ~MEM z current /\ ~MEM z extra`
    by metis_tac[] >>
  mp_tac gfr_native_case_refusal >> asm_rewrite_tac[] >> metis_tac[]
QED

Definition gfr_observed_def:
  gfr_observed current offered rs notes <=>
    ?raw. AppReturns (LIST_TYPE NUM (3::(iwr_list iwr_word rs ++ gfw_put_rows current ++ offered)))
            gfr_service_v (LIST_TYPE NUM raw) /\ gfr_read_report raw = SOME notes
End

Theorem gfr_observed_exact:
  gf_scope rows [] = SOME env /\ gf_compile env k p d c = SOME (GFPlan key w dest act) /\
  gf_run NONE issued env h path (GFPlan key w dest act) = [1] /\
  AppReturns (LIST_TYPE NUM (0::(gfw_put_rows issued ++ gfw_put_image (k,p,d,c,h,path,rows))))
    gfr_service_v (LIST_TYPE NUM offered) ==>
  !current rs notes. gfr_observed current offered rs notes <=> notes = gfr_report current env h path key w rs
Proof
  strip_tac >> rpt gen_tac >>
  `!encoded. AppReturns (LIST_TYPE NUM (3::(iwr_list iwr_word rs ++ gfw_put_rows current ++ offered)))
       gfr_service_v (LIST_TYPE NUM encoded) <=> gfr_read_report encoded = SOME (gfr_report current env h path key w rs)`
    by (gen_tac >> mp_tac gfr_native_roster_report >> asm_rewrite_tac[]) >>
  `gfr_read_report (5::iwr_list gfr_put_note notes) = SOME notes` by simp[gfr_read_report_exact] >>
  PURE_REWRITE_TAC [gfr_observed_def] >> metis_tac[SOME_11]
QED

(* After paying the previous report, the machine can query just the new
   cases. Its residual is the difference of the two full quoted coordinate
   sets. Representatives and leg labels remain local to the reporting roster. *)
Theorem gfr_native_growth_increment:
  gf_scope rows [] = SOME env /\ gf_compile env k p d c = SOME (GFPlan key w dest act) /\
  gf_run NONE issued env h path (GFPlan key w dest act) = [1] /\
  AppReturns (LIST_TYPE NUM (0::(gfw_put_rows issued ++ gfw_put_image (k,p,d,c,h,path,rows))))
    gfr_service_v (LIST_TYPE NUM offered) /\
  gfr_observed current offered old previous /\
  gfr_observed current offered (old ++ fresh) full /\
  gfr_observed (current ++ MAP FST previous) offered fresh increment ==>
  set (MAP FST increment) = set (MAP FST full) DIFF set (MAP FST previous)
Proof
  strip_tac >>
  `!cs rs ns. gfr_observed cs offered rs ns <=> ns = gfr_report cs env h path key w rs`
    by (mp_tac gfr_observed_exact >> asm_rewrite_tac[]) >>
  gvs[gfr_report_facts,gfr_growth_increment]
QED

Theorem gfr_native_minimum:
  gf_scope rows [] = SOME env /\ gf_compile env k p d c = SOME (GFPlan key w dest act) /\
  gf_run NONE issued env h path (GFPlan key w dest act) = [1] /\
  AppReturns (LIST_TYPE NUM (0::(gfw_put_rows issued ++ gfw_put_image (k,p,d,c,h,path,rows))))
    gfr_service_v (LIST_TYPE NUM offered) /\ gfr_observed current offered rs notes ==>
  ALL_DISTINCT (MAP FST notes) /\
  !extra.
  (EVERY (λa. AppReturns (LIST_TYPE NUM (1::a::(gfw_put_rows (current ++ extra) ++ offered)))
    gfr_service_v (LIST_TYPE NUM [3;key;dest;a;rq_ticket_move path a;gf_answer act (rq_ticket_move path a);rq_clock_code path])) rs <=>
   EVERY (λf. MEM f extra) (MAP FST notes)) /\
  (EVERY (λf. MEM f extra) (MAP FST notes) ==> LENGTH notes <= LENGTH extra)
Proof
  strip_tac >>
  mp_tac gfr_observed_exact >> asm_rewrite_tac[] >>
  disch_then (qspecl_then [`current`,`rs`,`notes`] assume_tac) >>
  `notes = gfr_report current env h path key w rs` by fs[] >>
  asm_simp_tac (srw_ss()) [gfr_report_facts,gfr_quote_distinct] >> gen_tac >>
  conj_tac >- (mp_tac gfr_native_all_deliver >> asm_rewrite_tac[]) >>
  simp[gfr_report_def,gfr_minimum_cardinality]
QED
