Theory endpointForkExample
Ancestors
  endpointForkScheduler endpointObservation endpointCustody replyProtocol
  residentCalculus residentChecker residentReduction residentConvertedReduction
  requestTransport arithmetic list option pair pred_set

(* Each vat accepts a grounded reply addressed to its own endpoint. Its
   continuation computes with the accepted field and returns a natural. *)
Definition efx_protocol_def:
  efx_protocol k bonus =
    RPRead (RGround (RLit 77) (RLit k)) (RPReturn RNat (RAdd (RVar 0) (RLit bonus)))
End

Definition efx_live_def:
  efx_live (p,vs) = case FST (rp_peek p vs) of RPField A q => T | RPValue A v => F
End

Definition efx_delta_def:
  efx_delta = rp_take (rc_admits [(77,10,31);(77,20,41)])
End

Definition efx_board_def:
  efx_board k =
    if k = 10n then SOME <| ec_owner := 3; ec_epoch := 2; ec_session := (efx_protocol 10 1,[]) |> else
    if k = 20n then SOME <| ec_owner := 5; ec_epoch := 4; ec_session := (efx_protocol 20 2,[]) |>
    else NONE
End

Definition efx_advance_def:
  efx_advance k owner epoch reply =
    EOConsume <| ec_endpoint := k; ec_actor := owner; ec_expect := epoch; ec_action := ECAdvance reply |>
End

Definition efx_logs_def:
  efx_logs = ([EOPeek 20 4; efx_advance 10 3 2 31],
              [EOPeek 10 2; efx_advance 20 5 4 41])
End

Definition efx_run_def:
  efx_run turns = eo_run efx_live efx_delta turns efx_board
End

Definition efx_receipt_def:
  efx_receipt board k =
    case board k of NONE => NONE | SOME h =>
    case rp_peek (FST h.ec_session) (SND h.ec_session) of
      (RPValue RNat v,_) => SOME (h.ec_owner,h.ec_epoch,v) | _ => NONE
End

Theorem efx_logs_run_alone:
  let (xs,ys) = efx_logs in
    IS_SOME (efx_run xs) /\ IS_SOME (efx_run ys) /\
    IS_SOME (efx_run (REVERSE xs)) /\ IS_SOME (efx_run (REVERSE ys))
Proof rpt (CHANGED_TAC (EVAL_TAC >> simp[]))
QED

Theorem efx_disjoint_writers:
  let (xs,ys) = efx_logs in
    eo_writes xs = {10} /\ eo_writes ys = {20} /\
    eo_writes (REVERSE xs) = {10} /\ eo_writes (REVERSE ys) = {20}
Proof simp[efx_logs_def,efx_advance_def]
QED

(* No whole-branch commit order preserves both old inspections. *)
Theorem efx_serials_fail:
  let (xs,ys) = efx_logs in efx_run (xs ++ ys) = NONE /\ efx_run (ys ++ xs) = NONE
Proof rpt (CHANGED_TAC (EVAL_TAC >> simp[]))
QED

Theorem efx_alternating_receipts:
  let (xs,ys) = efx_logs in
    OPTION_BIND (ef_weave [T;F;T;F] xs ys) (λzs.
      OPTION_MAP (λboard. (efx_receipt board 10,efx_receipt board 20)) (efx_run zs)) =
    SOME (SOME (3,3,32),SOME (5,5,43))
Proof rpt (CHANGED_TAC (EVAL_TAC >> simp[]))
QED

(* Either vat may make the first read and either may make the first spend. *)
Theorem efx_safe_orders:
  ef_safe ss (FST efx_logs) (SND efx_logs) <=>
  MEM ss [[T;F;T;F]; [T;F;F;T]; [F;T;T;F]; [F;T;F;T]]
Proof
  simp[efx_logs_def] >>
  rpt (rename1 `ef_safe schedule _ _` >> Cases_on `schedule` >- simp[ef_safe_def] >>
       rename1 `ef_safe (dir::rest) _ _` >> Cases_on `dir` >>
       simp[ef_safe_def,efx_advance_def,IN_DISJOINT])
QED

(* The dual order (spend before inspection) puts a directed cycle through
   the two slots. Each first spend would stale the other vat's later peek. *)
Theorem efx_cycle_no_schedule:
  !ss. ~ef_safe ss (REVERSE (FST efx_logs)) (REVERSE (SND efx_logs))
Proof
  Cases >> simp[ef_safe_def,efx_logs_def] >> Cases_on `h` >>
  simp[ef_safe_def,ef_room_def,efx_advance_def,IN_DISJOINT]
QED

Theorem efx_cycle_no_run:
  !ss zs. ef_weave ss (REVERSE (FST efx_logs)) (REVERSE (SND efx_logs)) = SOME zs ==>
          efx_run zs = NONE
Proof
  rpt strip_tac >> Cases_on `efx_run zs` >> simp[] >>
  mp_tac efx_logs_run_alone >>
  fs[efx_run_def,efx_logs_def,optionTheory.IS_SOME_EXISTS] >>
  metis_tac[ef_safe_operational,SIMP_RULE (srw_ss()) [efx_logs_def] efx_cycle_no_schedule]
QED
