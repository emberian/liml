Theory holeFrameCallback
Ancestors
  holeAffine requestTicketAction requestTransport residentCalculus
  residentConvertedReduction frontierNative list pair option

Definition hc_slot_def:
  hc_slot i NONE = RVar i /\ hc_slot i (SOME v) = RLit v
End
Definition hc_fill_def:
  hc_fill fallback NONE = fallback /\ hc_fill fallback (SOME v) = v
End

(* Coordinates 0 and 1 independently range over the missing pulled reply
   and warrant. All lexical variables outside these slots remain captured. *)
Definition hc_sub_def:
  hc_sub path env w a = rc_cons (hc_slot 0 (OPTION_MAP (rq_ticket_move path) a))
                         (rc_cons (hc_slot 1 w) (RLit o env))
End

Definition hc_result_def:
  hc_result path env w a body =
    let sub = hc_sub path env w a in
    if ha_support sub body = [] then SOME (rc_eval cv_zero (rc_sub sub body))
    else NONE
End

Definition hc_compatible_def:
  hc_compatible slot v <=> slot = NONE \/ slot = SOME v
End

Theorem hc_denote:
  rc_eval e o hc_sub path env w a =
  rc_cons (hc_fill (e 0) (OPTION_MAP (rq_ticket_move path) a))
          (rc_cons (hc_fill (e 1) w) env)
Proof
  Cases_on `a` >> Cases_on `w` >> simp[FUN_EQ_THM,hc_sub_def,hc_slot_def,hc_fill_def] >>
  Cases >> simp[] >> Cases_on `n` >> simp[]
QED

(* An unknown incoming ticket ranges over every possible pulled value,
   because ticket transport is an involution. Thus the affine support
   checker is complete even for paths that change the origin chart. *)
Theorem hc_affine_exact:
  (hc_result path env w a body = SOME v) <=>
  !t b. hc_compatible w t /\ hc_compatible a b ==>
    rc_eval (rc_cons (rq_ticket_move path b) (rc_cons t env)) body = v
Proof
  simp[hc_result_def,LET_THM] >> once_rewrite_tac[GSYM ha_constant] >> simp[rc_eval_sub,hc_denote] >>
  eq_tac >> rpt strip_tac
  >- (qpat_x_assum `!e. _` (qspec_then `λi. if i = 0 then rq_ticket_move path b else t` mp_tac) >>
      Cases_on `a` >> Cases_on `w` >> gvs[hc_compatible_def,hc_fill_def]) >>
  first_x_assum (qspecl_then [`hc_fill (e 1) w`,`hc_fill (rq_ticket_move path (e 0)) a`] mp_tac) >>
  Cases_on `a` >> Cases_on `w` >> simp[hc_compatible_def,hc_fill_def]
QED

Theorem hc_closed[simp]:
  hc_result path env (SOME w) (SOME a) body =
    SOME (rc_eval (rc_cons (rq_ticket_move path a) (rc_cons w env)) body)
Proof simp[hc_affine_exact,hc_compatible_def]
QED
