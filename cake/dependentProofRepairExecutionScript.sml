Theory dependentProofRepairExecution
Ancestors
  dependentProofRepair dependentFrameAdmission dependentFrameExecution dependentFrameService
  dependentFrame dependentFrameWords dependentFlightWords requestMoveExecution
  vatWire vatTranslation commonWitness list pair

(* Command 14 checks the finite membership judgment. Receipt replay is the
   pinned Candle runner's separate verdict; the receiver also compares its
   stored packet and the current local rule, without trusting the digest
   to identify a packet or allowing the provider to publish a rule. *)
Theorem dpr_translated_admission:
  dpr_guard digest replay here rules missing q p <=>
    q.issued = here /\ MEM q.fact missing /\
    dpr_rule rules here q.fact = SOME q.contracts /\
    replay (dpr_words digest here q.fact) q.contracts (dpr_value q.fact) p /\
    AppReturns
      (LIST_TYPE NUM (common_packet (dpr_value q.fact) (dpr_words digest q.issued q.fact)
                            (dpr_words digest here q.fact) q.contracts))
      vat_wire_v (LIST_TYPE NUM [1;0])
Proof simp[worker_returns_exact,wire_common_witness,dpr_guard_def]
QED

(* The caller phase packages a successful offer into a portable issued
   frame. A missing-facts response survives this packaging in both
   directions, so even a first-ever parked request supplies enough evidence
   to establish the following admission law. *)
Definition dpr_port_def:
  dpr_port send act n wit m i old fresh ds ss vs s pre post l r w a B <=>
    ?wrap. (!raw missing. wrap raw = df_facts_report missing <=> raw = df_facts_report missing) /\
    (!fs. vat_wire (send fs) =
      wrap (df_run act n wit m i old fresh ds ss fs vs s pre post l r w a B))
End

Theorem dpr_receiving_port:
  df_receiving send act n wit m i old fresh ds ss vs s pre post l r w a B ==>
  dpr_port send act n wit m i old fresh ds ss vs s pre post l r w a B
Proof
  strip_tac >> simp[dpr_port_def] >> qexists_tac `I` >> simp[] >>
  drule df_receiving_exact >> simp[worker_returns_exact] >> metis_tac[]
QED

Definition dpr_issue_wrap_def:
  dpr_issue_wrap arch (raw:num list) = case raw of [] => [] | tag::rest =>
    if tag = 7 then 7::arch rest else tag::rest
End

Triviality dpr_issue_report:
  dpr_issue_wrap arch raw = df_facts_report missing <=> raw = df_facts_report missing
Proof Cases_on `raw` >> rw[dpr_issue_wrap_def,df_facts_report_def] >> simp[]
QED

Triviality dpr_serve_wrap:
  df_serve 2 n wit m i old fresh ds ss fs vs s pre post l r w a B =
    dpr_issue_wrap (λtail. df_frame n (wit ++ tail) m i old fresh ds ss vs s pre post l r w 0 B)
                   (df_run 2 n wit m i old fresh ds ss fs vs s pre post l r w a B)
Proof simp[df_serve_def,dpr_issue_wrap_def] >> BasicProvers.every_case_tac >> simp[]
QED

Theorem dpr_issue_port:
  m <= 2 ==>
  dpr_port (λfs. 29::df_issue_packet fs (df_frame n wit m i old fresh ds ss vs s pre post l r w a B))
    2 n wit m i old fresh ds ss vs s pre post l r w a B
Proof
  strip_tac >> simp[dpr_port_def] >>
  qexists_tac `dpr_issue_wrap (λtail. df_frame n (wit ++ tail) m i old fresh ds ss vs s pre post l r w 0 B)` >>
  simp[dpr_issue_report,GSYM dpr_serve_wrap] >>
  metis_tac[translated_df_issue,worker_returns_exact]
QED

Theorem dpr_grow_issue_port:
  q <= 2 /\ m <= 2 ==>
  dpr_port (λfs. 29::df_issue_growth_packet m i more rows rim fs
                        (df_frame n wit q j old fresh ds ss vs s pre post l r w a B))
    2 n wit m i old (fresh ++ more) (ds ++ rows) (ss ++ rim) vs s pre post l r w a B
Proof
  strip_tac >> simp[dpr_port_def] >>
  qexists_tac `dpr_issue_wrap (λtail. df_frame n (wit ++ tail) m i old (fresh ++ more)
                      (ds ++ rows) (ss ++ rim) vs s pre post l r w 0 B)` >>
  simp[dpr_issue_report,GSYM dpr_serve_wrap] >>
  metis_tac[translated_df_grow_issue,worker_returns_exact]
QED

(* The very packet family sent to CakeML determines the scope of each
   queued receipt. Its empty-facts member binds all immutable request
   fields, including the actual incoming reply during phase 3. *)
Theorem dpr_translated_parked_repair:
  dpr_port send act n wit m i old fresh ds ss vs s pre post l r w a B /\
  AppReturns (LIST_TYPE NUM (send fs)) vat_wire_v (LIST_TYPE NUM (df_facts_report missing)) ==>
  let here = (λq. current q with <| phase := act; image := send [] |>);
      checked = dpr_hypotheses digest replay here rules missing replies;
      unpaid = FILTER (λf. ~MEM f checked) missing in
  !out. AppReturns (LIST_TYPE NUM (send (fs ++ checked))) vat_wire_v (LIST_TYPE NUM out) <=>
    if NULL unpaid then AppReturns (LIST_TYPE NUM (send (fs ++ missing))) vat_wire_v (LIST_TYPE NUM out)
    else out = df_facts_report unpaid
Proof
  simp_tac bool_ss [dpr_port_def,worker_returns_exact,LET_THM] >>
  disch_then (CONJUNCTS_THEN2 (qx_choose_then `wrap` strip_assume_tac) assume_tac) >>
  qpat_x_assum `vat_wire _ = df_facts_report _` mp_tac >>
  asm_simp_tac bool_ss [] >> strip_tac >>
  drule (SIMP_RULE bool_ss [LET_THM] dpr_parked_repair) >>
  qabbrev_tac `paid = dpr_hypotheses digest replay
    (λq. current q with <| phase := act; image := send [] |>) rules missing replies` >>
  disch_then (qspec_then `paid` mp_tac) >>
  Cases_on `NULL (FILTER (λf. ~MEM f paid) missing)` >>
  asm_simp_tac bool_ss [] >> disch_then SUBST1_TAC >>
  fs[] >> metis_tac[]
QED
