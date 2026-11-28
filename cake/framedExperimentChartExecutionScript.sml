Theory framedExperimentChartExecution
Ancestors
  framedExperimentChart replyExperimentChart framedFutureCommit framedFutureGuard
  framedFutureFilling framedFutureExecution replyProtocolExecution requestMoveExecution
  framedFuture framedFutureObservation holeFutureWords replyProtocolService
  dependentFrameDemand holeFuturePositiveTransport holeFutureWire holeDonation replyProtocolCut
  calculusWire residentCalculus requestTransport vatTranslation vatWire rich_list list pred_set

Definition fce_run_def:
  fce_run fs n w t v <=>
    AppReturns (LIST_TYPE NUM (20 :: rc_inst_packet fs [] (REPLICATE n RNat) (MAP RLit w) t RNat RNat))
      vat_wire_v (LIST_TYPE NUM [1;v])
End

Theorem fce_run_exact:
  fce_run fs n w t v <=> fff_slot fs n w t = [1;v]
Proof simp[fce_run_def,fff_slot_def,worker_returns_exact,vat_wire_def]
QED

Theorem fce_tuple_exact:
  !ts vs. LIST_REL (fce_run fs n w) ts vs <=> fff_collect fs n w ts = SOME vs
Proof
  Induct >> Cases_on `vs` >> simp[fff_collect_def,fce_run_exact] >>
  rpt gen_tac >> simp[fff_slot_answer] >> BasicProvers.every_case_tac >> gvs[] >> metis_tac[]
QED

Definition fce_itinerary_def:
  (fce_itinerary fs n w [] trace <=> LENGTH w = n /\ trace = [w]) /\
  (fce_itinerary fs n w ((m,ts)::cs) trace <=>
    LENGTH w = n /\ m = n /\ ?v rest.
      LIST_REL (fce_run fs n w) ts v /\ fce_itinerary fs (LENGTH ts) v cs rest /\ trace = w::rest)
End

Theorem fce_itinerary_exact:
  !cs n w trace. fce_itinerary fs n w cs trace <=> fec_evaluate fs n w cs = SOME trace
Proof
  Induct >> simp[fce_itinerary_def,fec_evaluate_def] >- metis_tac[] >>
  rpt gen_tac >> PairCases_on `h` >>
  simp[fce_itinerary_def,fec_evaluate_def,fce_tuple_exact] >>
  Cases_on `LENGTH w = n` >> Cases_on `h0 = n` >> gvs[] >>
  Cases_on `fff_collect fs (LENGTH w) w h1` >> simp[] >>
  Cases_on `fec_evaluate fs (LENGTH h1) x cs` >> simp[] >> metis_tac[]
QED

Definition fce_guard_def:
  fce_guard fs pin n slots event archive <=>
    ffg_experiment archive = SOME (pin,n,slots) /\
    (?out. AppReturns (LIST_TYPE NUM (32::rp_packet fs [] pin)) vat_wire_v (LIST_TYPE NUM (8::out))) /\
    AppReturns (LIST_TYPE NUM (38::hfw_packet fs archive))
      vat_wire_v (LIST_TYPE NUM (1::hfw_descriptor (SOME (event,[]))))
End

Theorem fce_guard_exact:
  fce_guard fs pin n slots event archive <=> ffg_guard fs pin n slots event archive
Proof
  simp[fce_guard_def,ffg_guard_def,translated_ff_words,translated_reply_words] >>
  Cases_on `rp_wire (rp_packet fs [] pin)` >> simp[ffg_open_def] >> metis_tac[]
QED

Theorem translated_fec_admit:
  fec_admit fs pin n slots event archive k cs w x <=>
    rch_arity k cs = n /\ fce_guard fs pin n slots event archive /\
    ?trace rest. fce_itinerary fs k w cs trace /\
       LIST_REL (fce_run fs n (LAST trace)) slots (x::rest)
Proof
  simp[fec_admit_def,ffx_admit_exact,fce_guard_exact,fce_itinerary_exact,fce_tuple_exact] >>
  simp[fec_evaluate_exact,fff_project_def] >> rw[] >>
  gvs[AllCaseEqs(),fec_history_target,rch_length] >> Cases_on `slots = []` >> gvs[fff_collect_def] >> metis_tac[]
QED

Theorem fce_projection:
  rch_arity k cs = n /\ fce_itinerary fs k w cs trace /\
  LIST_REL (fce_run fs n (LAST trace)) slots (x::rest) ==>
  trace = fec_history cs w /\ fff_project fs n (LAST trace) slots = SOME (x::rest)
Proof
  simp[fce_itinerary_exact,fec_evaluate_exact,fce_tuple_exact] >>
  rpt strip_tac >> gvs[AllCaseEqs(),fec_history_target] >>
  `slots <> []` by (strip_tac >> gvs[fff_collect_def]) >>
  simp[fff_project_def,rch_length]
QED

(* The original forecast bytes are reused verbatim. Replaying each local
   stage with opcode 20 precedes the complete 32 preview and its one-field
   commit. The guard was accepted at fs; all consuming calls use gift ++ fs. *)
Theorem translated_fec_commit:
  fce_guard fs pin n slots event archive /\ rch_arity k cs = n /\
  fce_itinerary (gift ++ fs) k w cs trace /\
  LIST_REL (fce_run (gift ++ fs) n (LAST trace)) slots (x::rest) ==>
  ?a past p flight r.
    pin = rp_archive a past p flight /\
    r = ffx_receipt fs pin /\ trace = fec_history cs w /\
    AppReturns (LIST_TYPE NUM (32::rp_packet (gift ++ fs) (x::rest) pin)) vat_wire_v
               (LIST_TYPE NUM (ff_render a (past ++ x::rest) p flight r (RPOOpen event))) /\
    (~NULL rest ==>
      (?address. AppReturns (LIST_TYPE NUM (32::rp_packet (gift ++ fs) [x] pin))
         vat_wire_v (LIST_TYPE NUM (8::(r ++ hfw_address address ++ rp_archive a (past ++ [x]) p flight)))) /\
      (!out. AppReturns (LIST_TYPE NUM (32::rp_packet (gift ++ fs) rest (rp_archive a (past ++ [x]) p flight)))
         vat_wire_v (LIST_TYPE NUM out) <=>
       AppReturns (LIST_TYPE NUM (32::rp_packet (gift ++ fs) (x::rest) pin))
         vat_wire_v (LIST_TYPE NUM out)))
Proof
  strip_tac >> drule_all fce_projection >> strip_tac >>
  fs[fce_guard_exact] >> drule_all ffx_commit_at_growth >> strip_tac >>
  qexistsl_tac [`a`,`past`,`p`,`flight`] >>
  Cases_on `NULL rest` >> gvs[translated_reply_words] >> metis_tac[]
QED


(* A chart can be authored before any receiver funds it. Repair brings
   the itinerary back exactly when every currently missing component
   fact is donated; even discarded intermediate coordinates execute. *)
Theorem translated_fec_itinerary_repair:
  rch_formed k cs /\ LENGTH w = k ==>
  (fce_itinerary (gift ++ fs) k w cs (fec_history cs w) <=>
   set (df_missing fs (rch_debts cs)) SUBSET set gift)
Proof
  simp[fce_itinerary_exact,fec_evaluate_exact] >> strip_tac >>
  metis_tac[rch_newborn_repair]
QED

(* Once the literal filling has succeeded, a replacement cut can also
   withdraw grants. Recheck the same archived guard at the actual target.
   The missing chart and slot grants then suffice and are necessary. *)
Theorem translated_fec_spend_repair:
  fec_admit old pin n slots event archive k cs w value ==>
  ((rch_arity k cs = n /\ fce_guard (gift ++ fresh) pin n slots event archive /\
    ?trace rest. fce_itinerary (gift ++ fresh) k w cs trace /\
       LIST_REL (fce_run (gift ++ fresh) n (LAST trace)) slots (value::rest)) <=>
   fce_guard (gift ++ fresh) pin n slots event archive /\
   set (df_missing fresh (rch_debts cs ++ FLAT (MAP rc_facts slots))) SUBSET set gift)
Proof
  pure_rewrite_tac[GSYM translated_fec_admit,fce_guard_exact,GSYM df_missing_least,df_missing_empty] >>
  metis_tac[fec_recut]
QED


Triviality fce_open_larger:
  set fs SUBSET set fresh /\ rp_inspect G env p past fs = RPWait A ==>
  rp_inspect G env p past fresh = RPWait A
Proof
  Cases_on `rp_check_code G p` >> simp[rp_view_def] >>
  Cases_on `rp_walk (p,env) past` >> simp[] >> PairCases_on `x` >> simp[] >>
  Cases_on `rp_peek x0 x1` >> Cases_on `q` >>
  simp[LET_THM,NULL_EQ,df_missing_empty] >> rw[] >> fs[] >> metis_tac[SUBSET_TRANS]
QED

Triviality fce_positive_larger:
  set fs SUBSET set fresh /\ hfw_serve 1 n G env p slots fs proof = 1::hfw_descriptor (SOME (event,[])) ==>
  hfw_serve 1 n G env p slots fresh proof = 1::hfw_descriptor (SOME (event,[]))
Proof
  strip_tac >> drule_all hfw_serve_larger >> simp[hd_residue_def]
QED

(* The literal same forecast and field archive can also be checked at
   the consuming cut, even when the fact table was reordered. *)
Theorem fce_guard_larger:
  set fs SUBSET set fresh /\ fce_guard fs pin n slots event archive ==>
  fce_guard fresh pin n slots event archive
Proof
  simp[fce_guard_exact,ffg_guard_exact] >> strip_tac >>
  qexistsl_tac [`proof`,`a`,`past`,`p`,`flight`,`G`,`env`,`origin`,`r`,`need`,`support'`,`A`] >>
  simp[] >> metis_tac[SUBSET_TRANS,fce_open_larger,fce_positive_larger]
QED

Theorem translated_fec_commit_here =
  SIMP_RULE (srw_ss()) [] (Q.INST [`gift` |-> `[]`] translated_fec_commit)
