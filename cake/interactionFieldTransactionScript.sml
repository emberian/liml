Theory interactionFieldTransaction
Ancestors interactionFieldDemandExample interactionFieldRun interactionFieldNative interactionFieldDialogue
  replyProtocolExecution framedFuture fieldRegraftFlight dependentFrameDemand dependentFrame
  replyProtocolObservation replyProtocolCut replyProtocol residentCalculus requestTransport
  list option pair pred_set

val _ = Globals.dumpheap_on_failure := false;

(* A successful call is an actual application of the exported closure and
   passes the public poll (tag 8) or send (tag 8 or 9) discriminator. *)
Definition ift_success_def:
  ift_success polling a p flight fs past extra words <=>
    ifw_open polling words /\
    AppReturns (LIST_TYPE NUM (32::rp_packet fs extra (rp_archive a past p flight)))
      vat_wire_v (LIST_TYPE NUM words)
End

Definition ift_step_def:
  ift_step G env p past fs x q ws A restCode nextHead <=>
    rp_check_code G p /\
    rp_receive (rc_admits fs) (p,env) past = SOME (q,ws) /\
    rp_live (rc_admits fs) q ws = SOME (RPField A restCode) /\
    rp_take (rc_admits fs) (q,ws) x = SOME (restCode,x::ws) /\
    rp_live (rc_admits fs) restCode (x::ws) = SOME nextHead
End

Theorem ift_receive_snoc:
  !past source. rp_receive J source (past ++ [x]) =
    OPTION_BIND (rp_receive J source past) (λmid. rp_take J mid x)
Proof
  Induct >- (gen_tac >> simp[rp_receive_def] >> Cases_on `rp_take J source x` >> simp[]) >>
  simp[rp_receive_def] >> rpt gen_tac >>
  Cases_on `rp_take J source h` >> simp[]
QED

Triviality ift_take_shape:
  rp_take J (q,ws) x = SOME (restCode,ys) ==>
  ys = x::ws /\ ?A. rp_live J q ws = SOME (RPField A restCode)
Proof
  Cases_on `rp_live J q ws` >> simp[rp_take_def] >>
  Cases_on `x'` >> simp[] >> rw[] >> gvs[]
QED

Theorem ift_open_source:
  ifd_ask G env p xs fs = RPOOpen ev <=>
  rp_check_code G p /\ ?q ws nextHead.
    rp_receive (rc_admits fs) (p,env) xs = SOME(q,ws) /\
    rp_live (rc_admits fs) q ws = SOME nextHead /\ ev = rpo_event ws nextHead
Proof
  Cases_on `rp_check_code G p` >> simp[ifd_ask_def,rp_view_def,rp_receive_exact] >>
  Cases_on `rp_walk (p,env) xs` >> simp[] >> PairCases_on `x` >> simp[] >>
  `x1 = REVERSE xs ++ env` by metis_tac[rpo_walk_environment] >>
  Cases_on `rp_peek x0 x1` >> Cases_on `q` >>
  Cases_on `set x2 SUBSET set fs` >> Cases_on `set r SUBSET set fs` >>
  gvs[NULL_EQ,df_missing_empty,rp_peek_live] >> metis_tac[]
QED

Theorem ift_after_source:
  ifd_ask G env p (past ++ [x]) fs = RPOOpen ev <=>
  ?q ws A restCode nextHead. ift_step G env p past fs x q ws A restCode nextHead /\
                    ev = rpo_event (x::ws) nextHead
Proof
  simp[ift_open_source,ift_step_def,ift_receive_snoc,OPTION_BIND_EQUALS_OPTION,EXISTS_PROD] >>
  metis_tac[ift_take_shape]
QED

Theorem ift_step_before:
  ift_step G env p past fs x q ws A restCode nextHead ==>
  ifd_ask G env p past fs = RPOOpen (RPOField (rpo_address ws A))
Proof
  simp[ift_open_source,ift_step_def] >> strip_tac >>
  qexistsl_tac [`q`,`ws`,`RPField A restCode`] >> simp[]
QED


Triviality ift_sem_extend:
  rc_sem_env J G (rq_env ws) /\ rc_sem_type J (rq_env ws) A x ==>
  rc_sem_env J (A::G) (rq_env (x::ws))
Proof
  simp[rq_env_def]
QED

Theorem ift_typed_step:
  ift_step G env p past fs x q ws A restCode nextHead /\
  rc_sem_env (rc_admits fs) G (rq_env env) ==>
  ?D. LENGTH D = LENGTH past /\ ws = REVERSE past ++ env /\
    rp_check_code (D ++ G) q /\ rc_sem_env (rc_admits fs) (D ++ G) (rq_env ws) /\
    rc_sem_type (rc_admits fs) (rq_env ws) A x /\
    rp_check_code (A::(D ++ G)) restCode /\
    rc_sem_env (rc_admits fs) (A::(D ++ G)) (rq_env (x::ws)) /\
    (!B v. nextHead = RPValue B v ==>
       rc_sem_type (rc_admits fs) (rq_env (x::ws)) B v) /\
    (!B next. nextHead = RPField B next ==> rp_check_code (B::A::(D ++ G)) next)
Proof
  pure_rewrite_tac[ift_step_def] >> strip_tac >> drule_all rp_cut_receive >> strip_tac >>
  `rc_sem_type (rc_admits fs) (rq_env ws) A x` by
    (qpat_x_assum `rp_take _ _ _ = _` mp_tac >> simp[rp_take_def] >> rw[]) >>
  `rp_check_code (A::(D ++ G)) restCode` by metis_tac[rp_field_shape] >>
  `rc_sem_env (rc_admits fs) (A::(D ++ G)) (rq_env (x::ws))` by
      metis_tac[ift_sem_extend] >>
  qexists_tac `D` >> asm_rewrite_tac[] >> metis_tac[rp_cut_value,rp_field_shape]
QED

Triviality ift_filter:
  (ifw_open polling words /\ words = out) <=> (words = out /\ ifw_open polling out)
Proof
  metis_tac[]
QED

Theorem ift_unique_step:
  ift_step G env p past fs x q ws A u h /\ ift_step G env p past fs x q2 ws2 B u2 h2 ==>
  q = q2 /\ ws = ws2 /\ A = B /\ u = u2 /\ h = h2
Proof
  simp[ift_step_def] >> strip_tac >> gvs[]
QED

Theorem ift_release:
  frg_flight flight a = SOME (G,env,origin,receipt,need) ==>
  (ift_success polling a p flight fs past extra words <=>
   set need SUBSET set fs /\ ?ev. ifd_ask G env p (past ++ extra) fs = RPOOpen ev /\
       ifw_kind polling ev /\ words = ff_render a (past ++ extra) p flight receipt (RPOOpen ev))
Proof
  strip_tac >> drule ifw_native >> disch_then (fn th => rewrite_tac[ift_success_def,th]) >>
  pure_once_rewrite_tac[ift_filter] >> simp[ifw_offer_def,df_missing_empty] >> Cases_on `set need SUBSET set fs` >>
  simp[ifw_render_def,ifw_open_def] >>
  Cases_on `ifd_ask G env p (past ++ extra) fs` >>
  simp[ifw_render_def,ff_render_def,df_facts_report_def,ifw_open_def] >>
  Cases_on `r` >> simp[ff_render_def,ifw_open_def] >> metis_tac[]
QED

(* The residual head can be another dependent question or a typed result.
   ff_render preserves the new prefix in a next-field archive, and the
   original flight receipt in both cases. *)
Theorem ift_native_pair:
  frg_flight flight a = SOME (G,env,origin,receipt,need) ==>
  (ift_success T a p flight fs past [] ticket /\ ift_success F a p flight fs past [x] answer <=>
   set need SUBSET set fs /\ ?q ws A restCode nextHead.
     ift_step G env p past fs x q ws A restCode nextHead /\
     ticket = ff_render a past p flight receipt (RPOOpen (RPOField (rpo_address ws A))) /\
     answer = ff_render a (past ++ [x]) p flight receipt (RPOOpen (rpo_event (x::ws) nextHead)))
Proof
  strip_tac >> drule ift_release >> disch_then (fn th => rewrite_tac[th,APPEND_NIL]) >>
  simp[ift_after_source] >>
  `!ev. ifw_kind F ev` by (Cases >> simp[]) >>
  eq_tac >> strip_tac >> gvs[] >>
  metis_tac[ift_step_before,rpo_screen_11,ifw_kind_def]
QED

Theorem ift_send_entails_poll:
  frg_flight flight a = SOME (G,env,origin,receipt,need) /\
  ift_success F a p flight fs past [x] answer ==>
  ?ticket. ift_success T a p flight fs past [] ticket
Proof
  strip_tac >> drule ift_release >> disch_then (fn th => fs[th,ift_after_source]) >>
  metis_tac[ift_step_before,ifw_kind_def,APPEND_NIL]
QED

Theorem ift_exchange:
  ifw_exchange (fj_machine a p flight) fs past x = SOME (ticket,answer) <=>
  ift_success T a p flight fs past [] ticket /\ ift_success F a p flight fs past [x] answer
Proof
  simp[ifw_exchange_def,ifw_call_def,ift_success_def,translated_reply_words,
       fieldJournalExecutionTheory.fj_machine_def] >>
  rpt IF_CASES_TAC >> gvs[] >> metis_tac[]
QED

Theorem ift_success_typed:
  frg_flight flight a = SOME (G,env,origin,receipt,need) /\
  ift_success F a p flight fs past [x] answer ==>
  ?q ws A restCode nextHead D.
    ift_step G env p past fs x q ws A restCode nextHead /\
    LENGTH D = LENGTH past /\ ws = REVERSE past ++ env /\
    rc_sem_type (rc_admits fs) (rq_env ws) A x /\
    rp_check_code (A::(D ++ G)) restCode /\ rc_sem_env (rc_admits fs) (A::(D ++ G)) (rq_env (x::ws)) /\
    (!B v. nextHead = RPValue B v ==> rc_sem_type (rc_admits fs) (rq_env (x::ws)) B v) /\
    (!B next. nextHead = RPField B next ==> rp_check_code (B::A::(D ++ G)) next)
Proof
  strip_tac >> drule_all ift_send_entails_poll >> strip_tac >>
  drule ift_native_pair >> disch_then (fn th => assume_tac (iffLR th)) >>
  first_x_assum drule_all >> strip_tac >>
  drule_all frg_flight_typed_at_cut >> strip_tac >>
  drule_all ift_typed_step >> metis_tac[]
QED

Theorem ift_acceptance_strict:
  frg_flight flight a = SOME (G,env,origin,receipt,need) /\ set need SUBSET set fs /\
  ~MEM (root,key,value) fs ==>
  let p = ifx_program root key value in
    ifd_send G env p [] fs x = IFDAccepted [x] /\
    (?ticket. ift_success T a p flight fs [] [] ticket) /\
    ~(?answer. ift_success F a p flight fs [] [x] answer)
Proof
  strip_tac >> simp[ifx_source_accepts] >> conj_tac
  >- (drule ift_release >> disch_then (fn th => simp[th,ifd_ask_def,GSYM rpo_adequate,
        ifx_initial,rpo_at_def])) >>
  simp[ift_success_def] >> drule_all ifx_native_exact >>
  disch_then (fn th => simp[th,ifw_open_def])
QED
