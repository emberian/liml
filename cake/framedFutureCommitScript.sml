Theory framedFutureCommit
Ancestors framedFutureGuard framedFuturePrefix framedFutureFilling framedFutureObservation
          framedFuture fieldRegraftFlight holeFutureWire holeFutureWords replyProtocolService
          replyProtocolObservation residentCalculus dependentFrame rich_list list option pred_set

(* Ordinary open responses start with tag 8 and a ten-word flight receipt.
   The guard checks that this response really opens the pinned question. *)
Definition ffx_receipt_def:
  ffx_receipt base pin = TAKE 10 (TL (rp_wire (rp_packet base [] pin)))
End

Definition ffx_admit_def:
  ffx_admit base pin n slots event archive w x <=>
    ffg_guard base pin n slots event archive /\
    ?rest. fff_project base n w slots = SOME (x::rest) /\
      ff_observe (ffx_receipt base pin) (rp_wire (rp_packet base (x::rest) pin)) =
        SOME (RPOOpen event)
End

Triviality ffx_receipt_open:
  frg_flight flight a = SOME (G,env,origin,r,need) /\
  rp_wire (rp_packet base [] pin) = 8::(r ++ hfw_address address ++ pin) ==>
  ffx_receipt base pin = r
Proof
  simp[frg_flight_exact] >> strip_tac >> gvs[ffx_receipt_def]
QED

(* Project the complete telescope at the consuming cut. The forecast
   predicts its full native preflight. Only the submitted head is written;
   replaying the unused suffix from that checkpoint reproduces every
   output word of the original preflight. *)
Theorem ffx_commit_at_growth:
  ffg_guard base pin n slots event archive /\
  fff_project (gift ++ base) n w slots = SOME (x::rest) ==>
  ?a past p flight r.
    pin = rp_archive a past p flight /\ r = ffx_receipt base pin /\
    rp_wire (rp_packet (gift ++ base) (x::rest) pin) =
      ff_render a (past ++ x::rest) p flight r (RPOOpen event) /\
    ff_observe r (rp_wire (rp_packet (gift ++ base) (x::rest) pin)) = SOME (RPOOpen event) /\
    (if NULL rest then
       rp_wire (rp_packet (gift ++ base) [x] pin) = rp_wire (rp_packet (gift ++ base) (x::rest) pin)
     else
       (?address. rp_wire (rp_packet (gift ++ base) [x] pin) =
          8::(r ++ hfw_address address ++ rp_archive a (past ++ [x]) p flight)) /\
       rp_wire (rp_packet (gift ++ base) rest (rp_archive a (past ++ [x]) p flight)) =
         rp_wire (rp_packet (gift ++ base) (x::rest) pin))
Proof
  strip_tac >> drule ffg_predicts >> strip_tac >>
  `r = ffx_receipt base pin` by metis_tac[ffx_receipt_open] >>
  `MAP (rc_eval (rq_env w)) slots = x::rest` by metis_tac[fff_project_exact] >>
  qpat_x_assum `!gift w. _` (qspecl_then [`gift`,`w`] mp_tac) >>
  disch_then (strip_assume_tac o SIMP_RULE bool_ss [LET_THM]) >>
  `set need SUBSET set (gift ++ base)` by (fs[SUBSET_DEF] >> metis_tac[MEM_APPEND]) >>
  qexistsl_tac [`a`,`past`,`p`,`flight`,`r`] >> rpt conj_tac
  >- metis_tac[] >- metis_tac[] >- metis_tac[] >- metis_tac[] >>
  `ff_observe r (rp_wire (rp_packet (gift ++ base) (x::rest) (rp_archive a past p flight))) =
      SOME (RPOOpen event)` by metis_tac[] >>
  qpat_x_assum `pin = _` SUBST1_TAC >>
  match_mp_tac (Q.INST [`e` |-> `event`] (SIMP_RULE bool_ss [LET_THM] ffp_commit_head)) >>
  metis_tac[]
QED

Theorem ffx_admit_exact:
  ffx_admit base pin n slots event archive w x <=>
    ffg_guard base pin n slots event archive /\ ?rest. fff_project base n w slots = SOME (x::rest)
Proof
  simp[ffx_admit_def] >> metis_tac[SIMP_RULE (srw_ss()) []
    (Q.INST [`gift` |-> `[]`] ffx_commit_at_growth)]
QED

Theorem ffx_wrong_head:
  fff_project base n w slots = SOME (y::ys) /\ x <> y ==>
  ~ffx_admit base pin n slots event archive w x
Proof simp[ffx_admit_exact] >> metis_tac[SOME_11,CONS_11]
QED

Theorem ffx_refused_slot:
  fff_project base n w slots = NONE ==> ~ffx_admit base pin n slots event archive w x
Proof simp[ffx_admit_exact]
QED

(* The old certificate and the literal filling are retained. Reopening at an
   arbitrary replacement cut requires the guard there and exactly the slot
   facts the old accepted projection read. *)
Theorem ffx_recut_exact:
  ffx_admit old pin n slots event archive w x ==>
   (ffx_admit fresh pin n slots event archive w x <=>
    ffg_guard fresh pin n slots event archive /\
    !t. MEM t slots ==> set (rc_facts t) SUBSET set fresh)
Proof
  simp[ffx_admit_exact] >> strip_tac >>
  `!cut values. fff_project cut n w slots = SOME values ==> values = x::rest`
    by metis_tac[fff_project_exact] >>
  metis_tac[fff_project_recut]
QED
