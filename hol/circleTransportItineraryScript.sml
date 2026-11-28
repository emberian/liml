Theory circleTransportItinerary
Ancestors
  circleTransportCut circleTransport circleTransportObservation list integer arithmetic
Libs Cooper

(* These observations inspect the tickets in the captured audit at every
   segment boundary. An authored segment may itself wind more than once. *)
Definition cti_observe_def:
  cti_observe P law x path = MAP (P o ct_value) (ct_trace law x path)
End

Definition cti_survives_def:
  cti_survives P path <=> !x. cti_observe P F x path = cti_observe P T x path
End

Theorem cti_prefix_observation:
  k < LENGTH path ==>
  EL k (cti_observe P law x path) = P (ct_value (ct_act law (TAKE (SUC k) path) x))
Proof simp[cti_observe_def,EL_MAP,ct_trace_at]
QED

Theorem cti_observe_append:
  cti_observe P law x (p ++ q) =
    cti_observe P law x p ++ cti_observe P law (ct_act law p x) q
Proof simp[cti_observe_def,ct_trace_append]
QED

Theorem cti_observe_snoc:
  cti_observe P law x (SNOC turn p) =
    SNOC (P (ct_value (ct_act law (SNOC turn p) x))) (cti_observe P law x p)
Proof
  simp[SNOC_APPEND,cti_observe_append] >>
  simp[cti_observe_def,ct_trace_def,ct_act_append]
QED

Theorem cti_take:
  !n x p. TAKE n (cti_observe P law x p) = cti_observe P law x (TAKE n p)
Proof
  Induct >> Cases_on `p` >> simp[cti_observe_def,ct_trace_def] >>
  gvs[cti_observe_def]
QED

Theorem cti_trace_periods:
  cti_survives P p <=>
    !k. k < LENGTH p ==> cto_period P (-(2 * ct_value (ct_degree (TAKE (SUC k) p))))
Proof
  simp_tac bool_ss [cti_survives_def,Once LIST_EQ_REWRITE] >>
  simp[cti_observe_def,EL_MAP,ct_trace_at] >>
  metis_tac[cto_agree_period]
QED

Theorem cti_survives_snoc:
  cti_survives P (SNOC turn p) <=>
    cti_survives P p /\ cto_period P (-(2 * ct_value (ct_degree (SNOC turn p))))
Proof
  simp[cti_survives_def,cti_observe_snoc] >> metis_tac[cto_agree_period]
QED

Theorem cti_endpoint_period:
  !p. cti_survives P p ==> cto_period P (-(2 * ct_value (ct_degree p)))
Proof
  ho_match_mp_tac SNOC_INDUCT >>
  simp[cti_survives_snoc,ct_degree_def,ct_value_def,cto_period_zero]
QED

Triviality cti_shift_extend:
  cto_period P d ==> (cto_period P (d+e) <=> cto_period P e)
Proof
  strip_tac >> eq_tac >> strip_tac
  >- (`(d+e)-d = e` by Cooper.COOPER_TAC >> metis_tac[cto_period_sub]) >>
  metis_tac[cto_period_add]
QED

(* At an already audited endpoint, the new obligation reduces to the
   increment itself. Iterating this law eliminates accumulated degrees. *)
Theorem cti_increment_obligation:
  cti_survives P (SNOC turn p) <=>
    cti_survives P p /\ cto_period P (-(2 * ct_value turn))
Proof
  rw[cti_survives_snoc] >>
  `-(2 * ct_value (ct_degree (SNOC turn p))) =
      -(2 * ct_value (ct_degree p)) + -(2 * ct_value turn)`
    by (simp[SNOC_APPEND,ct_degree_append,ct_degree_def,ct_add_value,ct_value_def] >>
        Cooper.COOPER_TAC) >>
  metis_tac[cti_endpoint_period,cti_shift_extend]
QED

Theorem cti_all_turns:
  !p. cti_survives P p <=> EVERY (\turn. cto_period P (-(2 * ct_value turn))) p
Proof
  ho_match_mp_tac SNOC_INDUCT >> conj_tac
  >- simp[cti_survives_def,cti_observe_def,ct_trace_def] >>
  simp[cti_increment_obligation,EVERY_SNOC] >> metis_tac[]
QED

Theorem cti_append_obligations:
  cti_survives P (p ++ q) <=> cti_survives P p /\ cti_survives P q
Proof simp[cti_all_turns]
QED

(* A closed trip can return every ticket under either law while producing
   distinguishable waypoint observations from the very same initial ticket. *)
Theorem cti_closed_distinction:
  let p = [CPos 1; CNeg 0]; P = (\n:int. n = 1) in
    (!x. ct_act F p x = x /\ ct_act T p x = x) /\
    cti_observe P F (CPos 0) p = [T;F] /\ cti_observe P T (CPos 0) p = [F;F]
Proof
  simp_tac bool_ss [LET_THM] >>
  conj_tac >- (gen_tac >> PURE_ONCE_REWRITE_TAC[GSYM ct_value_injective] >>
                simp[ct_act_value,ct_degree_def,ct_add_value,ct_value_def]) >>
  simp[cti_observe_def,ct_trace_def,ct_act_value,ct_degree_def,ct_add_value,ct_value_def]
QED

(* Move verifies the incoming audit, replays its prefix at the receiving
   law, and may advance beyond the cut. These are precisely the predicates
   that preserve every saved waypoint for all starting tickets. *)
Theorem cti_move_audit_iff:
  k <= LENGTH p /\ k <= j /\ j <= LENGTH (p ++ extra) ==>
  ((!x beforeAudit afterAudit.
      ct_frame F x p k = SOME (F,x,p,k,beforeAudit) /\
      ct_move (F,x,p,k,beforeAudit) T extra j = SOME (T,x,p ++ extra,j,afterAudit) ==>
      MAP (P o ct_value) beforeAudit = TAKE k (MAP (P o ct_value) afterAudit)) <=>
   cti_survives P (TAKE k p))
Proof
  strip_tac >>
  `TAKE k (TAKE j (p ++ extra)) = TAKE k p`
    by (`MIN k j = k` by simp[MIN_DEF] >>
        asm_simp_tac bool_ss [TAKE_TAKE_MIN,TAKE_APPEND1]) >>
  asm_simp_tac bool_ss [ct_frame_exact,ct_move_exact,ct_verify_def,
                         pairTheory.PAIR_EQ,cti_survives_def] >>
  pure_rewrite_tac [GSYM cti_observe_def,cti_take] >>
  asm_simp_tac bool_ss []
QED
