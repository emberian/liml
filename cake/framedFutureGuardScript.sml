Theory framedFutureGuard
Ancestors
  framedFutureObservation framedFuture fieldRegraftArchive fieldRegraftFlight fieldRegraftService
  holeFutureWire holeFutureWords replyProtocolService replyProtocolObservation replyProtocolCut
  residentCalculus dependentFrameDemand dependentFrame list pair option pred_set

(* Decode the uniform experiment, including its entire subject. Different
   certificates for the same experiment can carry different proof bytes. *)
Definition ffg_experiment_def:
  ffg_experiment archive = case ff_read archive of NONE => NONE |
    SOME (kind,n,slots,proof,a,past,p,flight) =>
      if kind = 1 then SOME (rp_archive a past p flight,n,slots) else NONE
End

Definition ffg_open_def:
  ffg_open [] = F /\ ffg_open (tag::body) = (tag = 8n)
End

(* Both wire calls use the same current fact table. A no-debt descriptor
   predicts an observable typed event immediately, for every filling. *)
Definition ffg_guard_def:
  ffg_guard base pin n slots event archive <=>
    ffg_experiment archive = SOME (pin,n,slots) /\
    ffg_open (rp_wire (rp_packet base [] pin)) /\
    ff_wire (hfw_packet base archive) = 1::hfw_descriptor (SOME (event,[]))
End

Theorem ffg_experiment_exact:
  ffg_experiment archive = SOME (pin,n,slots) <=>
  ?proof a past p flight. frg_issued flight /\ pin = rp_archive a past p flight /\
    archive = ff_archive 1 n slots proof pin
Proof
  simp[ffg_experiment_def,AllCaseEqs(),ff_read_exact,PULL_EXISTS] >> metis_tac[]
QED

Theorem ffg_guard_exact:
  ffg_guard base pin n slots event archive <=>
  ?proof a past p flight G env origin r need support A.
    pin = rp_archive a past p flight /\ frg_issued flight /\ archive = ff_archive 1 n slots proof pin /\
    frg_flight flight a = SOME (G,env,origin,r,need) /\ set need SUBSET set base /\
    frg_path env p past = SOME (T,support) /\ rp_inspect G env p past base = RPWait A /\
    hfw_serve 1 n G env p (MAP RLit past ++ slots) base proof = 1::hfw_descriptor (SOME (event,[]))
Proof
  `!G env a past p flight r. ffg_open (rp_present G env base a past p flight r) <=>
     ?A. rp_inspect G env p past base = RPWait A` by
     (rpt gen_tac >> Cases_on `rp_inspect G env p past base` >> simp[rp_present_def,ffg_open_def,df_facts_report_def]) >>
  simp[ffg_guard_def,ffg_experiment_exact] >> eq_tac >> strip_tac >> gvs[]
  >- (`ff_serve base 1 n slots proof a past p flight = 1::hfw_descriptor (SOME (event,[]))`
        by metis_tac[ff_packet_decodes] >> drule (iffLR ff_acceptance) >> strip_tac >>
      qexistsl_tac [`proof`,`a`,`past`,`p`,`flight`,`G`,`env`,`origin`,`r`,`need`,`support`] >> simp[] >>
      `rp_resume base [] a past p flight = rp_present G env base a past p flight r`
        by metis_tac[frg_resume_funded,APPEND_NIL] >>
      qpat_x_assum `ffg_open _` mp_tac >> simp[rp_packet_decodes]) >>
  `rp_resume base [] a past p flight = rp_present G env base a past p flight r`
    by metis_tac[frg_resume_funded,APPEND_NIL] >>
  simp[ff_packet_decodes,rp_packet_decodes,ff_acceptance] >>
  qexistsl_tac [`proof`,`a`,`past`,`p`,`flight`] >> simp[]
QED

Theorem ffg_subject_unique:
  ffg_guard base pin n slots event archive /\ ffg_guard other pin' m slots' event' archive ==>
  pin = pin' /\ n = m /\ slots = slots'
Proof simp[ffg_guard_def] >> metis_tac[SOME_11,PAIR_EQ]
QED

Theorem ffg_event_unique:
  ffg_guard base pin n slots event archive /\ ffg_guard base pin' m slots' event' archive ==>
  event = event'
Proof simp[ffg_guard_def] >> metis_tac[hfw_descriptor_injective,SOME_11,PAIR_EQ,CONS_11]
QED

Theorem ffg_reject_rebound:
  ffg_guard base pin n slots event archive /\ (pin <> pin' \/ n <> m \/ slots <> slots') ==>
  ~ffg_guard other pin' m slots' event' archive
Proof metis_tac[ffg_subject_unique]
QED

(* The current opcode-32 result contains exactly the pinned field archive.
   A successful future input returns the extended archive and a successful
   future result returns its ground address and actual value at the same receipt. *)
Theorem ffg_predicts:
  ffg_guard base pin n slots event archive ==>
  ?a past p flight G env origin r need address.
    pin = rp_archive a past p flight /\ frg_flight flight a = SOME (G,env,origin,r,need) /\
    set need SUBSET set base /\
    rp_wire (rp_packet base [] pin) = 8::(r ++ hfw_address address ++ pin) /\
    !gift w. let extra = MAP (rc_eval (rq_env w)) slots in
      rp_wire (rp_packet (gift ++ base) extra pin) =
         ff_render a (past ++ extra) p flight r (RPOOpen event) /\
      ff_observe r (rp_wire (rp_packet (gift ++ base) extra pin)) = SOME (RPOOpen event)
Proof
  strip_tac >> drule (iffLR ffg_guard_exact) >> strip_tac >> gvs[] >>
  qexistsl_tac [`a`,`past`,`p`,`flight`,`G`,`env`,`origin`,`r`,`need`,`rpo_address (REVERSE past ++ env) A`] >> simp[] >>
  `rp_resume base [] a past p flight = rp_present G env base a past p flight r`
     by metis_tac[frg_resume_funded,APPEND_NIL] >>
  conj_tac >- (simp[rp_packet_decodes,ff_render_exact,ff_render_def]) >>
  `ff_serve base 1 n slots proof a past p flight = 1::hfw_descriptor (SOME (event,[]))`
    by (simp[ff_acceptance] >> metis_tac[]) >>
  drule_all ff_uniform_reopens >> simp[LET_THM,rpo_at_def] >> metis_tac[ff_observe_render]
QED

Theorem ffg_reject_descriptor:
  ff_wire (hfw_packet base archive) = 1::hfw_descriptor d /\ d <> SOME (event,[]) ==>
  ~ffg_guard base pin n slots event archive
Proof simp[ffg_guard_def] >> metis_tac[hfw_descriptor_injective,CONS_11]
QED

(* Revoking a previously required flight fact produces the same exact
   missing-fact report in both calls. The prior certificate is retained. *)
Theorem ffg_withdrawn:
  ffg_guard base pin n slots event archive ==>
  ?need. set need SUBSET set base /\ !cut. ~(set need SUBSET set cut) ==>
    ~ffg_guard cut pin n slots event archive /\
    rp_wire (rp_packet cut [] pin) = 10::df_facts_report (df_missing cut need) /\
    ff_wire (hfw_packet cut archive) = 10::df_facts_report (df_missing cut need)
Proof
  strip_tac >> drule (iffLR ffg_guard_exact) >> strip_tac >> gvs[] >>
  qexists_tac `need` >> simp[] >> gen_tac >> disch_tac >>
  `ff_serve cut 1 n slots proof a past p flight = 10::df_facts_report (df_missing cut need) /\
   rp_wire (rp_packet cut [] (rp_archive a past p flight)) = 10::df_facts_report (df_missing cut need)`
    by metis_tac[ff_withdrawn_flight] >>
  simp[ffg_guard_def,ff_packet_decodes,ffg_open_def]
QED

Theorem ffg_reject_separator:
  frg_issued flight ==>
  ~ffg_guard base pin n slots event (ff_archive 0 m ts proof (rp_archive a past p flight))
Proof
  strip_tac >> `ff_read (ff_archive 0 m ts proof (rp_archive a past p flight)) = SOME (0,m,ts,proof,a,past,p,flight)`
    by simp[ff_read_exact] >> simp[ffg_guard_def,ffg_experiment_def]
QED

(* Historical protocol fields can lose evidence even when the dispatched
   flight remains funded. Ordinary reopening names those unpaid triples;
   no forecast about a future filling can substitute for the live question. *)
Theorem ffg_prefix_withdrawn:
  ffg_guard base pin n slots event archive ==>
  ?need support. set need SUBSET set base /\ set support SUBSET set base /\
    !cut. set need SUBSET set cut /\ ~(set support SUBSET set cut) ==>
      rp_wire (rp_packet cut [] pin) = df_facts_report (df_missing cut support) /\
      ~ffg_guard cut pin n slots event archive
Proof
  strip_tac >> drule (iffLR ffg_guard_exact) >> strip_tac >> gvs[] >>
  qexistsl_tac [`need`,`support`] >> simp[] >>
  `rp_check_code G p` by metis_tac[rp_wait_exact] >>
  fs[frg_path_open] >> gvs[] >>
  qpat_x_assum `rp_inspect _ _ _ _ _ = RPWait A` mp_tac >>
  simp[rp_view_def,LET_THM,NULL_EQ,df_missing_empty] >>
  IF_CASES_TAC >> simp[] >> rpt strip_tac >>
  `rp_resume cut [] a past p flight = rp_present G env cut a past p flight r`
    by metis_tac[frg_resume_funded,APPEND_NIL] >>
  gvs[rp_packet_decodes,rp_present_def,rp_view_def,LET_THM,NULL_EQ,df_missing_empty,
      ffg_guard_def,ffg_open_def,df_facts_report_def]
QED
