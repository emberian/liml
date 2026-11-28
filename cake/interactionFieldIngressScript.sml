Theory interactionFieldIngress
Ancestors interactionResidentContinuation interactionResidentAdequacy interactionResidentReplayWire
          interactionResidentWords interactionResidentStack interactionResidentMount interactionResident
          fieldJournalExecution fieldJournal replyProtocolExecution replyProtocolService
          vatTranslation list pair option

(* The graph grants the route and validates its outer capability before this
   protocol. Inside it, the request quotes the full waiting field packet and
   full mounted port. The sole payload is submitted unchanged to both. *)
Datatype:
  ifg_input = IFGInput ((num # num # num) list) (num list) rr_port num num
End
Datatype:
  ifg_receipt = IFGPoll (num list) | IFGSide (num list) (num list)
              | IFGField (num list) (num list) (num list)
End

Definition ifg_value_def[simp]:
  ifg_value (IFGInput fs ticket port tag x) = x
End
Definition ifg_message_def[simp]:
  ifg_message (IFGInput fs ticket port tag x) = RRMsg port tag [x]
End
Definition ifg_waits_def:
  ifg_waits (poll:num list) ticket <=> poll = ticket /\ ?rest. poll = 8::rest
End
Definition ifg_ready_def:
  ifg_ready (side:num list) <=> ?q rest. side = 1::q::rest
End

(* A proposed resident successor is held locally until the field worker
   confirms the same value. Every result contains exactly the calls made;
   a receipt of a refused final call retains the prepared sidecar output. *)
Definition ifg_turn_def:
  ifg_turn judge step (s,past,tape) (IFGInput fs ticket port tag x) =
    let poll = judge fs past [] in
    if ~ifg_waits poll ticket then (IFGPoll poll,NONE) else
    let msg = RRMsg port tag [x]; (side,t) = step s msg in
    if ~ifg_ready side then (IFGSide poll side,NONE) else
    let post = judge fs past [x] in
      (IFGField poll side post,
       if fj_success post then SOME (t,past ++ [x],tape ++ [msg]) else NONE)
End

Definition ifg_machine_def:
  ifg_machine flat pc msg =
    let out = rrx_wire (3::pc::(iwr_code flat ++ iwr_msg msg)) in
      (out,irac_resume_pc pc out)
End
Definition ifg_32_def:
  ifg_32 a p flight fs past extra out <=>
    AppReturns (LIST_TYPE NUM (32::rp_packet fs extra (rp_archive a past p flight)))
               vat_wire_v (LIST_TYPE NUM out)
End

Triviality ifg_32_exact:
  ifg_32 a p flight fs past extra out <=> fj_machine a p flight fs past extra = out
Proof simp[ifg_32_def,fj_machine_def,translated_reply_words]
QED

Definition ifg_calls_def:
  (ifg_calls field side ticket x (IFGPoll poll) <=>
     field [] poll /\ ~ifg_waits poll ticket) /\
  (ifg_calls field side ticket x (IFGSide poll prepared) <=>
     field [] poll /\ ifg_waits poll ticket /\ side prepared /\ ~ifg_ready prepared) /\
  (ifg_calls field side ticket x (IFGField poll prepared post) <=>
     field [] poll /\ ifg_waits poll ticket /\ side prepared /\ ifg_ready prepared /\ field [x] post)
End

Theorem ifg_calls_exact:
  ifg_calls (ifg_32 a p flight fs past)
    (ira_call (3::pc::(iwr_code flat ++ iwr_msg (RRMsg port tag [x]))))
    ticket x receipt <=>
  FST (ifg_turn (fj_machine a p flight) (ifg_machine flat) (pc,past,tape)
       (IFGInput fs ticket port tag x)) = receipt
Proof
  Cases_on `receipt` >> simp[ifg_calls_def,ifg_32_exact,ira_call_exact,
      ifg_turn_def,ifg_machine_def,LET_THM] >>
  BasicProvers.every_case_tac >> gvs[] >> metis_tac[]
QED

(* Exactly the two accepted histories grow; a prepared sidecar success
   cannot advance either one in the presence of a debt or refusal. *)
Theorem ifg_commit_exact:
  ifg_turn judge step (s,past,tape) (IFGInput fs ticket port tag x) =
      (IFGField poll side post,SOME (t,ys,ms)) <=>
    judge fs past [] = poll /\ ifg_waits poll ticket /\
    step s (RRMsg port tag [x]) = (side,t) /\ ifg_ready side /\
    judge fs past [x] = post /\ fj_success post /\
    ys = past ++ [x] /\ ms = tape ++ [RRMsg port tag [x]]
Proof
  Cases_on `step s (RRMsg port tag [x])` >>
  simp[ifg_turn_def,LET_THM] >> BasicProvers.every_case_tac >> gvs[] >> metis_tac[]
QED

Theorem ifg_commits_at:
  IS_SOME(SND(ifg_turn judge step (s,past,tape) (IFGInput fs ticket port tag x))) <=>
  ifg_waits (judge fs past []) ticket /\
  ifg_ready (FST(step s (RRMsg port tag [x]))) /\ fj_success (judge fs past [x])
Proof
  Cases_on `step s (RRMsg port tag [x])` >>
  simp[ifg_turn_def,LET_THM] >> BasicProvers.every_case_tac >> gvs[]
QED

Theorem ifg_atomic_update:
  ifg_turn judge step (s,past,tape) input = (receipt,SOME (t,ys,ms)) ==>
    ys = past ++ [ifg_value input] /\ ms = tape ++ [ifg_message input] /\
    ?poll side post. receipt = IFGField poll side post /\ fj_success post
Proof
  Cases_on `input` >> Cases_on `step s (RRMsg r n [n0])` >> simp[ifg_turn_def,LET_THM] >>
  BasicProvers.every_case_tac >> gvs[] >> rw[] >> gvs[]
QED

Theorem ifg_blocked_commit:
  ifg_turn judge step st input = (IFGField poll side post,next) /\ ~fj_success post ==>
  next = NONE
Proof
  PairCases_on `st` >> Cases_on `input` >> Cases_on `step st0 (RRMsg r n [n0])` >> simp[ifg_turn_def,LET_THM] >>
  BasicProvers.every_case_tac >> gvs[] >> rw[] >> gvs[]
QED

Theorem ifg_journal_accepts:
  ifg_turn (fj_machine a p flight) step (s,past,tape) (IFGInput fs ticket port tag x) =
    (IFGField poll side post,SOME (t,ys,ms)) /\ resolve (FJLiteral x) = SOME x ==>
  fj_supply (fj_machine a p flight) resolve stamp fs (LENGTH past) (FJLiteral x)
    (FJState past NONE entries) =
    (FJState ys (if HD post = 9 then SOME(stamp,post) else NONE)
        ((LENGTH past,FJLiteral x,stamp,post)::entries), FJAccepted stamp post)
Proof simp[ifg_commit_exact,fj_commit_iff] >> metis_tac[]
QED

Definition ifg_pack_def:
  ifg_pack pack (s,past,tape) = (pack s,past:num list,tape:rr_msg list)
End

Triviality ifg_action_relation:
  rr_valid flat /\ irm_implements get send good pack flat /\ good s /\
  irac_action get send pack s m = (out,t) ==>
  ifg_machine flat (pack s) m = (out,pack t) /\ good t
Proof
  strip_tac >> mp_tac irac_experiment >> asm_rewrite_tac[] >>
  disch_then (qspecl_then [`[K m]`,`s`,`[]`] mp_tac) >>
  simp[irac_native_future_def,irac_source_future_def,ifg_machine_def,LET_THM] >>
  strip_tac >> fs[irac_action_def] >> BasicProvers.every_case_tac >> gvs[] >>
  metis_tac[irm_implements_def]
QED

Theorem ifg_turn_source:
  rr_valid flat /\ irm_implements get send good pack flat /\ good s /\
  ifg_turn judge (irac_action get send pack) (s,past,tape) input = (receipt,next) ==>
  ifg_turn judge (ifg_machine flat) (pack s,past,tape) input =
    (receipt,OPTION_MAP (ifg_pack pack) next) /\
  !t ys ms. next = SOME(t,ys,ms) ==> good t
Proof
  Cases_on `input` >> Cases_on `irac_action get send pack s (RRMsg r n [n0])` >>
  rename1 `irac_action get send pack s (RRMsg r n [n0]) = (side,u)` >>
  strip_tac >>
  `ifg_machine flat (pack s) (RRMsg r n [n0]) = (side,pack u) /\ good u`
    by metis_tac[ifg_action_relation] >>
  Cases_on `ifg_waits (judge l past []) l0` >> Cases_on `ifg_ready side` >>
  Cases_on `fj_success (judge l past [n0])` >> gvs[ifg_turn_def,LET_THM,ifg_pack_def]
QED
