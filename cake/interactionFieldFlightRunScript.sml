Theory interactionFieldFlightRun
Ancestors interactionFieldRegraft interactionFieldRun interactionFieldController fieldJournalExecution fieldRegraftFlight fieldRegraftWords
          fieldRegraftService fieldRegraftExecution fieldRegraftWalk replyProtocolService
          dependentFrameDemand list option pred_set

(* A channel can compare all receipt bytes, erase a clock, or interpret two
   different reply encodings. The donor mapping is independent of the
   channel. Each named cut still makes its own admission decision. *)
Definition ifw_relates_def:
  ifw_relates donate repairs channel older newer <=>
    !gift before. older gift before ==>
       ?after. newer (MAP donate gift ++ repairs) after /\ channel before after
End

Definition ifw_gaps_def:
  ifw_gaps donate oldDebt newDebt = df_missing (MAP donate oldDebt) newDebt
End

Triviality ifw_gaps_paid:
  set (ifw_gaps donate oldDebt newDebt) SUBSET set repairs <=>
    set newDebt SUBSET set (MAP donate oldDebt ++ repairs)
Proof simp[ifw_gaps_def,SUBSET_DEF,df_missing_mem] >> metis_tac[]
QED

Triviality ifw_map_growth:
  set ds SUBSET set gs /\ set qs SUBSET set (MAP f ds ++ supplement) ==>
    set qs SUBSET set (MAP f gs ++ supplement)
Proof simp[SUBSET_DEF,MEM_MAP] >> metis_tac[]
QED

Triviality ifw_paid_value:
  (ifw_discharge gift (SOME (ds,tr)) = SOME out) <=>
    set ds SUBSET set gift /\ out = tr
Proof simp[ifw_discharge_def] >> rw[] >> metis_tac[]
QED

(* The least old donation is a complete probe. If the new plan is
   structurally impossible, or the two released traces fail the channel
   comparison, granting every outstanding fact cannot restore the law. *)
Theorem ifw_compare_certificates:
  !oldDebt before target.
  (ifw_relates donate repairs channel
       (λgift out. ifw_discharge gift (SOME (oldDebt,before)) = SOME out)
       (λgift out. ifw_discharge gift target = SOME out) <=>
    ?newDebt after. target = SOME (newDebt,after) /\ channel before after /\
      set (ifw_gaps donate oldDebt newDebt) SUBSET set repairs)
Proof
  rpt gen_tac >> Cases_on `target`
  >- (simp[ifw_relates_def,ifw_paid_value,ifw_discharge_def] >>
      qexists_tac `oldDebt` >> simp[]) >>
  PairCases_on `x` >> simp[ifw_relates_def,ifw_paid_value,ifw_gaps_paid] >>
  eq_tac
  >- (disch_then (qspec_then `oldDebt` mp_tac) >> simp[] >> decide_tac) >>
  strip_tac >> rpt gen_tac >> strip_tac >> simp[] >>
  irule (SIMP_RULE (srw_ss()) [] ifw_map_growth) >> qexists_tac `oldDebt` >> simp[]
QED

Definition ifw_session_def:
  ifw_session a p flight past policy budget seen gift trace <=>
     ?routeTape. ifw_control_path policy budget seen routeTape trace /\
       ifw_execution a p flight gift past routeTape trace
End

Theorem ifw_session_denotes:
  frg_flight flight a = SOME(G,env,origin,r,need) ==>
  ifw_session a p flight past policy budget seen =
   (λgift out. ifw_discharge gift (ifw_control_plan G env a p flight r need policy budget seen past) = SOME out)
Proof
  simp[FUN_EQ_THM,ifw_session_def,GSYM ifw_control_worker] >> metis_tac[ifw_control_exact]
QED

(* A live, already executed 36 handoff yields the real old and new pinned
   field sessions. It may rewrite the program, prefix, environment, and
   clock. Compare receipt-sensitive controllers under the user's chosen channel.
   All successful observations are applications of the deployed closure. *)
Theorem ifw_regrafted_sessions:
  frg_issued fa /\ frg_issued fb /\
  AppReturns (LIST_TYPE NUM (36::frg_packet hist fs prog a xs p fa b q fb))
    vat_wire_v (LIST_TYPE NUM (frg_success ys (8::words))) ==>
  ?G env H ws origin r s an bn derived.
    frg_flight fa a = SOME(G,env,origin,r,an) /\
    frg_flight fb b = SOME(H,ws,origin,s,bn) /\
    frw_walk prog 0 r s (p,env) (q,ws) xs = FRWMoved ys derived /\
    !earlier n hs later m ks oldDebt before donate repairs channel.
      ifw_control_plan G env a p fa r an earlier n hs xs = SOME(oldDebt,before) ==>
      (ifw_relates donate repairs channel
         (ifw_session a p fa xs earlier n hs) (ifw_session b q fb ys later m ks) <=>
       ?newDebt after. ifw_control_plan H ws b q fb s bn later m ks ys = SOME(newDebt,after) /\
         channel before after /\ set (ifw_gaps donate oldDebt newDebt) SUBSET set repairs)
Proof
  strip_tac >> drule_all ifr_native_handoff >> strip_tac >>
  qexistsl_tac [`G`,`env`,`H`,`ws`,`origin`,`r`,`s`,`an`,`bn`,`derived`] >>
  simp[] >> rpt strip_tac >>
  imp_res_tac ifw_session_denotes >> asm_rewrite_tac[] >>
  metis_tac[ifw_compare_certificates]
QED

(* A controller can be carried through successive vats. If the middle
   session has a related output, its witness also composes the two
   observation relations. The second vat receives translated supplements. *)
Theorem ifw_relates_compose:
  ifw_relates f u chA old mid /\ ifw_relates g v chB mid fresh ==>
    ifw_relates (g o f) (MAP g u ++ v)
      (λleft right. ?middle. chA left middle /\ chB middle right) old fresh
Proof
  rw[ifw_relates_def] >>
  `?cross. mid (MAP f gift ++ u) cross /\ chA left cross` by metis_tac[] >>
  `?out. fresh (MAP g (MAP f gift ++ u) ++ v) out /\ chB cross out` by metis_tac[] >>
  qexists_tac `out` >> fs[MAP_APPEND,MAP_MAP_o,APPEND_ASSOC] >> metis_tac[]
QED

Theorem ifw_least_probe:
  !oldDebt before target.
  (ifw_relates donate (repairs:(num # num # num) list) channel
     (λgift out. ifw_discharge gift (SOME(oldDebt,before)) = SOME out)
     (λgift out. ifw_discharge gift target = SOME out) <=>
   ?after. ifw_discharge (MAP donate oldDebt ++ repairs) target = SOME after /\
           channel before after)
Proof
  rpt gen_tac >> rewrite_tac[ifw_compare_certificates] >>
  Cases_on `target` >- simp[ifw_discharge_def] >>
  PairCases_on `x` >>
  simp[ifw_paid_value,ifw_gaps_paid] >> metis_tac[]
QED
