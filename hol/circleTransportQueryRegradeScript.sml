Theory circleTransportQueryRegrade
Ancestors circleTransportOpenQuery circleTransportWarrant circleTransportClaimDescent
          circleTransportObservation circleTransportPeriods circleTransportClaim circleTransport
          observationJointDialogue gcd list integer arithmetic
Libs Cooper

(* A menu and its open continuation retain their public history. The clock
   adapter itself needs only one signed difference, updated for each new
   path. The callback chosen at the next stop may be fresh code. *)
Definition ctg_delta_def:
  ctg_delta old fresh p = cto_delta old p - cto_delta fresh p
End

Definition ctg_gap_def:
  ctg_gap old fresh [] = 0:int /\
  ctg_gap old fresh ((p,r)::past) =
    ctg_delta old fresh p + ctg_gap old fresh past
End

Theorem ctg_gap_snoc:
  !past. ctg_gap old fresh (past ++ [(p,r)]) =
    ctg_gap old fresh past + ctg_delta old fresh p
Proof Induct >> simp[ctg_gap_def] >> Cases >> simp[ctg_gap_def,INT_ADD_ASSOC]
QED

Theorem ctg_displacement:
  !past. ctg_gap old fresh past =
    ctg_delta old fresh (FLAT (MAP FST past))
Proof
  Induct >- simp[ctg_gap_def,ctg_delta_def,cto_delta_def,ct_degree_def,ct_value_def] >>
  Cases >> simp[ctg_gap_def,ctg_delta_def,cto_delta_append] >> Cooper.COOPER_TAC
QED

Definition ctg_shift_def:
  ctg_shift old fresh gap path read x =
    read (x + gap + ctg_delta old fresh path)
End

Definition ctg_answer_def:
  ctg_answer law start methods past p =
    ctq_live law start (methods past p) past p
End

Definition ctg_carried_def:
  ctg_carried old fresh start methods past p =
    ctq_live fresh start (ctg_shift old fresh (ctg_gap old fresh past) p (methods past p)) past p
End

Theorem ctg_unique_reader:
  (!start. ctq_live fresh start read past p =
           ctg_answer old start methods past p) <=>
    read = ctg_shift old fresh (ctg_gap old fresh past) p (methods past p)
Proof
  simp[ctg_answer_def,ctq_live_def,ctq_cut_def,GSYM ct_act_append,cto_reindex_unique] >>
  `!x a b c d:int. x + (a + b) - (c + d) = x + (a-c) + (b-d)` by
    (rpt gen_tac >> Cooper.COOPER_TAC) >>
  simp[ctg_shift_def,ctg_displacement,ctg_delta_def,cto_reindex_def,cto_delta_append,FUN_EQ_THM]
QED

Theorem ctg_open_regrade:
  ojd_play asks menu (ctg_carried old fresh start methods) finish past =
  ojd_play asks menu (ctg_answer old start methods) finish past
Proof
  `ctg_carried old fresh start methods = ctg_answer old start methods`
    by (rw[FUN_EQ_THM,ctg_carried_def] >> metis_tac[ctg_unique_reader]) >> simp[]
QED

Theorem ctg_change_compose:
  !past. ctg_gap a b past + ctg_gap b c past = ctg_gap a c past
Proof gen_tac >> simp[ctg_displacement,ctg_delta_def] >> Cooper.COOPER_TAC
QED

Theorem ctg_shift_compose:
  ctg_shift b c (ctg_gap b c past) p
    (ctg_shift a b (ctg_gap a b past) p read) =
  ctg_shift a c (ctg_gap a c past) p read
Proof
  rw[FUN_EQ_THM,ctg_shift_def,ctg_displacement,ctg_delta_def] >>
  AP_TERM_TAC >> Cooper.COOPER_TAC
QED

Theorem ctg_source_value:
  ct_value (ct_act old path (ctq_cut old start past)) =
    ct_value (ct_act fresh path (ctq_cut fresh start past)) +
      (ctg_gap old fresh past + ctg_delta old fresh path)
Proof
  simp[ctq_cut_def,cto_action_offset,ctg_displacement,ctg_delta_def] >> Cooper.COOPER_TAC
QED

Triviality ctg_observed:
  cto_period read (ctg_gap old fresh past + ctg_delta old fresh path) ==>
  ctq_live old start read past path = ctq_live fresh start read past path
Proof
  simp[cto_period_def,ctq_live_def] >> strip_tac >>
  first_x_assum (qspec_then `ct_value (ct_act fresh path (ctq_cut fresh start past))` mp_tac) >>
  rewrite_tac[GSYM ctg_source_value]
QED

Triviality ctg_one:
  (!t. read (ct_value (ct_act a p t)) = read (ct_value (ct_act b p t))) <=>
  cto_period read (ctg_delta a b p)
Proof
  simp[cto_action_offset,cto_period_def,ctg_delta_def] >> eq_tac >> strip_tac
  >- (qx_gen_tac `z` >>
      qspec_then `z - cto_delta b p` strip_assume_tac ct_value_onto >>
      first_x_assum (qspec_then `a'` mp_tac) >>
      `z - cto_delta b p + cto_delta a p = z + (cto_delta a p - cto_delta b p)`
         by Cooper.COOPER_TAC >> simp[]) >>
  qx_gen_tac `t` >> first_x_assum (qspec_then `ct_value t + cto_delta b p` mp_tac) >>
  `ct_value t + cto_delta b p + (cto_delta a p - cto_delta b p) =
   ct_value t + cto_delta a p` by Cooper.COOPER_TAC >> simp[]
QED

Theorem ctg_fixed_same:
  !n past. EVERY (λp. cto_period read (ctg_delta old fresh p)) palette /\
    (!log q. MEM q (menu log) ==> MEM q palette) /\
    cto_period read (ctg_gap old fresh past) ==>
    ojd_same n menu (ctq_live old start read) finish (ctq_live fresh start read) finish past
Proof
  Induct >> simp[ojd_same_def,EVERY_MEM] >> rpt strip_tac
  >- (irule ctg_observed >> metis_tac[cto_period_translate]) >>
  qpat_x_assum `!past. _` irule >> simp[ctg_gap_snoc,EVERY_MEM] >> metis_tac[cto_period_translate]
QED

Theorem ctg_fixed_plays:
  (!start menu asks. (!log q. MEM q (menu log) ==> MEM q palette) ==>
    ojd_play asks menu (ctq_live old start read) finish [] =
    ojd_play asks menu (ctq_live fresh start read) finish []) <=>
  EVERY (λp. cto_period read (ctg_delta old fresh p)) palette
Proof
  eq_tac >- (
    simp[EVERY_MEM] >> rpt strip_tac >> pure_rewrite_tac[GSYM ctg_one] >> gen_tac >>
    qpat_x_assum `!start menu asks. _`
      (qspecl_then [`t`,`K palette`,`[K (SOME p)]`] mp_tac) >>
    simp[ojd_play_def,ojd_cons_def,ctq_live_def,ctq_cut_def,ct_act_identity]) >>
  rpt strip_tac >> irule (iffLR ojd_all_continuations) >>
  qexists_tac `LENGTH asks` >> simp[] >> irule ctg_fixed_same >>
  simp[ctg_gap_def] >> metis_tac[]
QED

Theorem ctg_fixed_decoder:
  (!start menu asks. (!log q. MEM q (menu log) ==> MEM q palette) ==>
    ojd_play asks menu (ctq_live old start read) finish [] =
    ojd_play asks menu (ctq_live fresh start read) finish []) <=>
  let m = FOLDR gcd 0 (MAP Num (MAP (ctg_delta old fresh) palette)) in
    !t. read (ct_value t) = ctq_decode m read (ctw_observation_key m t)
Proof
  simp[ctg_fixed_plays,GSYM ctq_concrete_decoder,GSYM cto_period_finite_gcd,EVERY_MAP]
QED
