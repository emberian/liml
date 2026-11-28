Theory framedFutureFilling
Ancestors calculusWire residentCalculus residentChecker requestTransport
          presentationAdmission framedFutureObservation framedFuture holeFutureWire
          fieldRegraftFlight replyProtocolService rich_list list option pred_set

(* The host submits each slot as a closed opcode-20 run. The quoted term
   sees exactly n natural holes and the arguments supply their values in
   telescope order. Keep the wire call visible so refusal is observable. *)
Definition fff_slot_def:
  fff_slot fs n w t =
    rc_inst_wire_with rc_run_inst
      (rc_inst_packet fs [] (REPLICATE n RNat) (MAP RLit w) t RNat RNat)
End

Theorem fff_literal_env:
  !w. rc_eval (K 0) o rc_list_sub (MAP RLit w) = rq_env w
Proof
  `!w i. rc_eval (K 0) (rc_list_sub (MAP RLit w) i) = rq_env w i`
    suffices_by simp[FUN_EQ_THM] >>
  Induct >> simp[rc_list_sub_def,rq_env_def] >>
  rpt gen_tac >> Cases_on `i` >> simp[rc_list_sub_def]
QED

Theorem fff_literal_args:
  !n w. rc_check_args J D (REPLICATE n RNat) (MAP RLit w) <=> LENGTH w = n
Proof
  Induct >> Cases_on `w` >> simp[rc_check_args_def,rc_infer_def]
QED

Theorem fff_slot_answer:
  fff_slot fs n w t =
    if LENGTH w = n /\ rc_decide fs (REPLICATE n RNat) t RNat
    then [1;rc_eval (rq_env w) t] else [0]
Proof
  simp[fff_slot_def,rc_inst_packet_with,rc_run_inst_def,rc_inst_check_def,
       rc_context_check_def,fff_literal_args,fff_literal_env,CONJ_COMM]
QED

(* Inspection stops at the first answer other than a successful one-word
   result. The iteration and its returned order mirror field_forecast.realize. *)
Definition fff_collect_def:
  fff_collect fs n w [] = SOME [] /\
  fff_collect fs n w (t::ts) =
    (case fff_slot fs n w t of
       [1;v] => OPTION_MAP (CONS v) (fff_collect fs n w ts)
     | _ => NONE)
End

Definition fff_project_def:
  fff_project fs n w slots =
    if LENGTH w = n /\ slots <> [] then fff_collect fs n w slots else NONE
End

Theorem fff_collect_answer:
  !slots. LENGTH w = n ==>
    fff_collect fs n w slots =
      if EVERY (\t. rc_decide fs (REPLICATE n RNat) t RNat) slots
      then SOME (MAP (rc_eval (rq_env w)) slots) else NONE
Proof
  Induct >- simp[fff_collect_def] >> rpt strip_tac >>
  Cases_on `rc_decide fs (REPLICATE n RNat) h RNat` >>
  fs[fff_collect_def,fff_slot_answer] >> IF_CASES_TAC >> simp[]
QED

Theorem fff_project_exact:
  fff_project fs n w slots = SOME values <=>
    LENGTH w = n /\ slots <> [] /\
    EVERY (\t. rc_decide fs (REPLICATE n RNat) t RNat) slots /\
    values = MAP (rc_eval (rq_env w)) slots
Proof
  Cases_on `LENGTH w = n` >> Cases_on `slots = []` >>
  simp[fff_project_def,fff_collect_answer] >> metis_tac[]
QED

Theorem fff_first_refusal:
  LENGTH w = n /\
  EVERY (\t. rc_decide fs (REPLICATE n RNat) t RNat) beforeSlots /\
  ~rc_decide fs (REPLICATE n RNat) refused RNat ==>
    fff_collect fs n w beforeSlots = SOME (MAP (rc_eval (rq_env w)) beforeSlots) /\
    fff_slot fs n w refused = [0] /\
    fff_project fs n w (beforeSlots ++ refused::afterSlots) = NONE
Proof
  simp[fff_slot_answer,fff_project_def,fff_collect_answer]
QED

Theorem fff_natural_context:
  !n. pa_ctxfacts (REPLICATE n RNat) = []
Proof
  Induct >> simp[]
QED

Theorem fff_project_recut:
  fff_project old n w slots = SOME values ==>
    (fff_project fresh n w slots = SOME values <=>
      !t. MEM t slots ==> set (rc_facts t) SUBSET set fresh)
Proof
  simp[fff_project_exact,EVERY_MEM] >> strip_tac >>
  simp[] >> metis_tac[pa_decide_transfer,
    SIMP_RULE (srw_ss()) [pa_manifest_def,fff_natural_context]
      (Q.INST [`G` |-> `REPLICATE n RNat`, `A` |-> `RNat`] pa_decide_transfer)]
QED

(* A passing 38 and actual slot projections determine the result of the
   full 32 preview at the strengthened cut. Arity and the source grants
   for each projection are checked independently by the calls above. *)
Theorem fff_projected_prediction:
  frg_issued flight /\
  ff_wire (hfw_packet base (ff_archive 1 n slots proof (rp_archive a past p flight))) =
    1::hfw_descriptor desc ==>
   ?r. !gift w values.
      fff_project (gift ++ base) n w slots = SOME values ==>
      rp_wire (rp_packet (gift ++ base) values (rp_archive a past p flight)) =
        ff_render a (past ++ values) p flight r (rpo_at gift desc)
Proof
  strip_tac >> drule_all ff_prediction_at_pin >> simp[LET_THM] >>
  metis_tac[fff_project_exact]
QED

val _ = List.app (fn (name,th) => if null (hyp th) then () else raise Fail name)
  (DB.thms "framedFutureFilling");
