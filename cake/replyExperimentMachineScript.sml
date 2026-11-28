Theory replyExperimentMachine
Ancestors framedAdaptive framedFutureObservation fieldRegraftExecution fieldRegraftOrigin
          fieldRegraftArchive dependentFrameDemand requestTransport residentCalculus
          fieldRegraftService fieldRegraftFlight replyProtocolExecution replyProtocolService
          replyAdaptive replyProtocolObservation requestMoveExecution vatTranslation vatWire
          combin list pred_set option

(* Each observation is witnessed by an application of the native receiver.
   In particular a typed send uses the address in the observed words. *)
Definition rem_screen_def:
  rem_screen receipt frame (xs,fs) seen <=>
    ?out. AppReturns (LIST_TYPE NUM (32 :: rp_packet fs xs frame)) vat_wire_v (LIST_TYPE NUM out) /\
          ff_observe receipt out = SOME seen
End

Definition rem_play_def:
  (rem_play receipt frame st hist [] screens <=>
    ?seen. rem_screen receipt frame st seen /\ screens = [seen])
  /\
  (rem_play receipt frame st hist (choose::plan) screens <=>
    ?seen. rem_screen receipt frame st seen /\
      case rpa_next st seen (choose (seen::hist)) of
        NONE => screens = [seen]
      | SOME next => ?rest. screens = seen::rest /\ rem_play receipt frame next (seen::hist) plan rest)
End

Definition rem_tape_def:
  rem_tape receipt frame st ms = rem_play receipt frame st [] (MAP K ms)
End

Theorem rem_screen_exact:
  frg_flight flight a = SOME (G,env,orig,receipt,need) /\ set need SUBSET set fs ==>
  (rem_screen receipt (rp_archive a past p flight) (xs,fs) seen <=>
   seen = rpa_pin G env p past (xs,fs))
Proof
  strip_tac >> simp[rem_screen_def,translated_reply_words] >>
  `rp_wire (rp_packet fs xs (rp_archive a past p flight)) =
      ff_render a (past ++ xs) p flight receipt (rpa_pin G env p past (xs,fs))` by metis_tac[ffa_wire_render] >>
  metis_tac[ff_observe_render,SOME_11]
QED

Triviality rem_next_funded:
  rpa_next (xs,fs) seen m = SOME (ys,gs) /\ set need SUBSET set fs ==>
  set need SUBSET set gs
Proof
  Cases_on `m` >> simp[rpa_next_def,AllCaseEqs()] >> strip_tac >> gvs[] >>
  fs[SUBSET_DEF] >> metis_tac[MEM_APPEND]
QED

Theorem rem_play_exact:
  !plan xs fs hist screens.
    frg_flight flight a = SOME (G,env,orig,receipt,need) /\ set need SUBSET set fs ==>
    (rem_play receipt (rp_archive a past p flight) (xs,fs) hist plan screens <=>
     screens = rpa_play (rpa_pin G env p past) (xs,fs) hist plan)
Proof
  Induct >> rpt gen_tac >> strip_tac >>
  `!seen. rem_screen receipt (rp_archive a past p flight) (xs,fs) seen <=>
          seen = rpa_pin G env p past (xs,fs)` by metis_tac[rem_screen_exact] >>
  simp[rem_play_def,rpa_play_def,LET_THM] >>
  BasicProvers.TOP_CASE_TAC >> simp[] >> PairCases_on `x` >>
  `set need SUBSET set x1` by metis_tac[rem_next_funded] >> metis_tac[]
QED

Triviality rem_constant:
  !ms st hist. rpa_play v st hist (MAP K ms) = rpa_trace v st ms
Proof
  Induct >> simp[rpa_play_def,rpa_trace_def,LET_THM] >> rpt gen_tac >>
  BasicProvers.TOP_CASE_TAC >> simp[]
QED

Theorem rem_tape_exact:
  frg_flight flight a = SOME (G,env,orig,receipt,need) /\ set need SUBSET set fs ==>
  (rem_tape receipt (rp_archive a past p flight) (xs,fs) ms screens <=>
   screens = rpa_trace (rpa_pin G env p past) (xs,fs) ms)
Proof simp[rem_tape_def] >> metis_tac[rem_play_exact,rem_constant]
QED

(* Opcode 36 yields the destination receiver, its funded cut, and the exact
   prefix from which any subsequent adaptive interrogation can start. *)
Theorem translated_rem_regraft:
  frg_issued flight /\ frg_issued target /\
  AppReturns (LIST_TYPE NUM (36 :: frg_packet hist fs prog a past p flight b q target))
    vat_wire_v (LIST_TYPE NUM (40 :: payload)) ==>
  ?ys G env orig receipt need out.
    frg_flight target b = SOME (G,env,orig,receipt,need) /\ set need SUBSET set fs /\
    payload = LENGTH ys :: (ys ++ out) /\
    AppReturns (LIST_TYPE NUM (32 :: rp_packet fs [] (rp_archive b ys q target)))
      vat_wire_v (LIST_TYPE NUM out) /\
    !plan screens. rem_play receipt (rp_archive b ys q target) ([],fs) [] plan screens <=>
                   screens = rpa_play (rpa_pin G env q ys) ([],fs) [] plan
Proof
  strip_tac >>
  `frg_serve hist fs prog a past p flight b q target = 40 :: payload`
       by metis_tac[translated_frg_packet] >>
  drule frg_native_origin >> strip_tac >>
  qexistsl_tac [`ys`,`H`,`ws`,`orig`,`s`,`more`,`rp_wire (rp_packet fs [] (rp_archive b ys q target))`] >>
  simp[translated_reply_words] >> metis_tac[rem_play_exact]
QED

(* The searcher's lexical environment and expected receipt come from the
   archived flight. A current receiver that cannot fund the flight supplies
   no comparable subject. *)
Definition rem_read_def:
  rem_read frame fs =
    case frg_read_archive frame of NONE => NONE | SOME(a,past,p,flight) =>
      case frg_flight flight a of NONE => NONE | SOME(G,env,orig,r,need) =>
        if df_missing fs need = [] then SOME(G,env,p,past,r) else NONE
End

Theorem rem_read_exact:
  rem_read frame fs = SOME(G,env,p,past,r) <=>
  ?a flight orig need. frame = rp_archive a past p flight /\ frg_issued flight /\
    frg_flight flight a = SOME(G,env,orig,r,need) /\ set need SUBSET set fs
Proof
  reverse eq_tac >- (strip_tac >> gvs[rem_read_def,df_missing_empty]) >>
  simp[rem_read_def,AllCaseEqs(),df_missing_empty] >> strip_tac >> gvs[] >>
  metis_tac[frg_read_archive_exact]
QED

Theorem rem_read_typed:
  rem_read frame fs = SOME(G,env,p,past,r) ==> rc_sem_env (rc_admits fs) G (rq_env env)
Proof simp[rem_read_exact] >> metis_tac[frg_flight_typed_at_cut]
QED

Theorem rem_read_play:
  rem_read frame fs = SOME(G,env,p,past,r) ==>
  (rem_play r frame (xs,fs) hist plan screens <=> screens = rpa_play (rpa_pin G env p past) (xs,fs) hist plan)
Proof simp[rem_read_exact] >> metis_tac[rem_play_exact]
QED

Theorem rem_read_tape:
  rem_read frame fs = SOME(G,env,p,past,r) ==>
  (rem_tape r frame (xs,fs) ms screens <=> screens = rpa_trace (rpa_pin G env p past) (xs,fs) ms)
Proof simp[rem_read_exact] >> metis_tac[rem_tape_exact]
QED
