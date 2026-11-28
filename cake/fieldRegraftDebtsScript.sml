Theory fieldRegraftDebts
Ancestors
  fieldRegraftService fieldRegraftFlight fieldRegraftWalk fieldRegraftWords
  replyProtocolService replyProtocolCut dependentFrameDemand list pair pred_set

(* Freeze the interpreted field program and its two actual flight shapes;
   vary both fact tables freely. A cut can lose evidence on either shore.
   Only the destination's ordinary protocol is returned on success. *)
Theorem frg_two_cuts:
  frg_flight flight a = SOME (G,env,origin,r,need) /\ rp_check_code G p /\
  frg_path env p past = SOME (T,oldSupport) /\
  frg_flight target b = SOME (H,ws,origin,s,more) /\ rp_check_code H q /\
  frw_walk program 0 r s (p,env) (q,ws) past = FRWMoved ys derived /\
  frg_path ws q ys = SOME (flag,support) ==>
  let historicalGap = df_missing historical (need ++ oldSupport) ;
      receivingGap = df_missing live (more ++ support)
  in frg_serve historical live program a past p flight b q target =
     if ~NULL historicalGap then frg_debt 0 historicalGap
     else if ~NULL receivingGap then frg_debt 1 receivingGap
     else frg_success ys (rp_resume live [] b ys q target)
Proof
  simp_tac bool_ss [LET_THM] >> strip_tac >>
  simp[frg_serve_def,frg_target_def,LET_THM] >>
  Cases_on `NULL (df_missing historical (need ++ oldSupport))` >> simp[] >>
  Cases_on `NULL (df_missing live (more ++ support))` >> simp[] >>
  `set more SUBSET set live` by fs[NULL_EQ,df_missing_empty] >>
  metis_tac[frg_resume_funded,APPEND_NIL]
QED

(* Two cuts do not pool authority. Each batch must cover its own least
   deficit, whether or not the same numbered fact occurs on both shores. *)
Theorem frg_two_least_repairs:
  frg_flight flight a = SOME (G,env,origin,r,need) /\ rp_check_code G p /\
  frg_path env p past = SOME (T,oldSupport) /\
  frg_flight target b = SOME (H,ws,origin,s,more) /\ rp_check_code H q /\
  frw_walk program 0 r s (p,env) (q,ws) past = FRWMoved ys derived /\
  frg_path ws q ys = SOME (flag,support) ==>
  (frg_serve (retro ++ historical) (now ++ live) program a past p flight b q target =
     frg_success ys (rp_resume (now ++ live) [] b ys q target) <=>
   set (df_missing historical (need ++ oldSupport)) SUBSET set retro /\
   set (df_missing live (more ++ support)) SUBSET set now)
Proof
  strip_tac >>
  mp_tac (Q.INST [`historical` |-> `retro ++ historical`, `live` |-> `now ++ live`]
    (SIMP_RULE (srw_ss()) [LET_THM] frg_two_cuts)) >>
  impl_tac >- simp[] >> disch_then SUBST1_TAC >>
  simp[NULL_EQ,df_missing_least] >> rw[] >> simp[frg_debt_def,frg_success_def]
QED
