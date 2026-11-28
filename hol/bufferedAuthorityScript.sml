Theory bufferedAuthority
Ancestors interactionNet receiptExchange regraftGuard arithmetic list option pair

(* A ready write and a pending policy input can be scheduled in either order.
   The FIFO holds the actual job, its checked epoch and a receipt only when
   the existing exchange gate admitted the write. *)
Datatype:
  ba_event = BAPoll num bool | BATry bx_job |
             BAResult bx_job (num # bool)
               (((num # num) # (num # num # num) list) option)
End

Definition ba_edit_def:
  ba_edit k enabled law x =
    if x = k then set_policy enabled (law x) else law x
End

Definition ba_grants_def:
  ba_grants owner law k =
    ([FST (owner k); SND (owner k); k; FST (law k)], SND (law k))
End

Definition ba_paid_def:
  ba_paid replay scopes owner law store j =
    bx_enabled replay scopes (ba_grants owner law) store j
End

Definition ba_ack_def:
  ba_ack j atcut store paid =
    BAResult j atcut (if paid then SOME (SND (bx_receipt store j)) else NONE)
End

Definition ba_write_def:
  ba_write j store paid = if paid then bx_store j store else store
End

Definition ba_step_def:
  ba_step replay scopes owner receive (law,store) (BAPoll k enabled) =
    ((ba_edit k enabled law,store),[]) /\
  ba_step replay scopes owner receive (law,store) (BATry j) =
    (let paid = ba_paid replay scopes owner law store j in
       ((law,ba_write j store paid),[ba_ack j (law j.object_key) store paid])) /\
  ba_step replay scopes owner receive machine (BAResult j cut result) =
    receive machine j cut result
End

(* The resident may keep running and the deferred queue may contain earlier
   callbacks. Both are preserved across this two-message window. *)
Definition ba_schedule_def:
  ba_schedule eager replay scopes owner receive law store j k enabled tail deferred =
    iwindow_run 2 (ba_step replay scopes owner receive)
      (IWindow (law,store)
         (if eager then BAPoll k enabled :: BATry j :: tail
                   else BATry j :: BAPoll k enabled :: tail) deferred)
End

Theorem ba_two_arrivals:
  ba_schedule eager replay scopes owner receive law store j k enabled tail deferred =
    let fresh = ba_edit k enabled law;
        at = if eager then fresh else law;
        paid = ba_paid replay scopes owner at store j
    in IWindow (fresh,ba_write j store paid) tail
         (deferred ++ [ba_ack j (at j.object_key) store paid])
Proof
  Cases_on `eager` >>
  pure_rewrite_tac[ba_schedule_def,DECIDE “2 = SUC (SUC 0)”,iwindow_run_def] >>
  simp[iwindow_step_def,ba_step_def]
QED

(* Only the original gate reads the grant for the addressed object. *)
Theorem ba_other_gate:
  k <> j.object_key ==>
  ba_paid r c owr (ba_edit k en law) st j = ba_paid r c owr law st j
Proof
  simp[ba_paid_def,bx_enabled_def,ba_grants_def,ba_edit_def]
QED

Theorem ba_both_epochs_impossible:
  ~(ba_paid r c owr law st j /\
    ba_paid r c owr (ba_edit j.object_key en law) st j)
Proof
  simp[ba_paid_def,bx_enabled_def,ba_grants_def,ba_edit_def,set_policy_def,
       admit_regraft_iff] >>
  Cases_on `law j.object_key` >> simp[set_policy_def] >> decide_tac
QED

Triviality ba_store_advances:
  bx_store j st <> st
Proof
  strip_tac >>
  `FST (bx_store j st j.object_key) = FST (st j.object_key)` by metis_tac[] >>
  fs[bx_store_def]
QED

Theorem ba_object_change:
  (ba_write j st before = ba_write j st after) <=> (before = after)
Proof
  Cases_on `before` >> Cases_on `after` >>
  simp[ba_write_def] >> metis_tac[ba_store_advances]
QED

Datatype:
  ba_grade = BACommand | BAPayment | BACurrentCut
End

(* The payment observer keeps the original evidence and read-set. The cut
   observer can additionally expose the instant at which a denial occurred. *)
Definition ba_observe_def:
  ba_observe grade (BAResult j cut proof) =
    (case grade of
        BACommand => SOME (j,NONE,NONE)
      | BAPayment => SOME (j,NONE,SOME proof)
      | BACurrentCut => SOME (j,SOME cut,SOME proof)) /\
  ba_observe grade (BAPoll k en) = NONE /\
  ba_observe grade (BATry j) = NONE
End

Definition ba_log_def:
  ba_log grade (IWindow machine tail deferred) = MAP (ba_observe grade) deferred
End

Theorem ba_observer_exact:
  let lazy = ba_schedule F r c owr recv law st j k en tail pre;
      eager = ba_schedule T r c owr recv law st j k en tail pre;
      old = ba_paid r c owr law st j;
      fresh = ba_paid r c owr (ba_edit k en law) st j
  in (ba_log grade lazy = ba_log grade eager <=>
      case grade of BACommand => T | BAPayment => (old = fresh)
                  | BACurrentCut => k <> j.object_key)
Proof
  Cases_on `grade` >> Cases_on `k = j.object_key` >>
  simp[ba_two_arrivals,ba_log_def,ba_observe_def,ba_ack_def,ba_other_gate,ba_edit_def,MAP_APPEND] >>
  Cases_on `law (j.object_key)` >>
  simp[set_policy_def] >>
  BasicProvers.every_case_tac >> gvs[ba_edit_def,set_policy_def]
QED

Theorem ba_continuation_exact:
  (ba_schedule F r c owr recv law st j k en tail pre =
   ba_schedule T r c owr recv law st j k en tail pre) <=> k <> j.object_key
Proof
  eq_tac
  >- (strip_tac >>
      mp_tac (Q.INST [`grade` |-> `BACurrentCut`] ba_observer_exact) >> simp[]) >>
  strip_tac >>
  simp[ba_two_arrivals,ba_other_gate,ba_edit_def]
QED

(* A poll can move across an entire ready FIFO. Jobs may read each other's
   writes, use the same object or fail their evidence checks. Only the poll
   moves. The transaction evidence is still checked at every reached store. *)
Definition ba_batch_def:
  ba_batch r c owr law st [] = (st,[]) /\
  ba_batch r c owr law st (j::js) =
    let paid = ba_paid r c owr law st j;
        rest = ba_batch r c owr law (ba_write j st paid) js
    in (FST rest,ba_ack j (law j.object_key) st paid :: SND rest)
End

Theorem ba_batch_window:
  !js st pre. iwindow_run (LENGTH js) (ba_step r c owr recv)
      (IWindow (law,st) (MAP BATry js ++ tail) pre) =
    let result = ba_batch r c owr law st js in
      IWindow (law,FST result) tail (pre ++ SND result)
Proof
  Induct >> simp[ba_batch_def,iwindow_run_def,iwindow_step_def,ba_step_def,APPEND_ASSOC]
QED

Definition ba_stamp_def:
  ba_stamp (BAResult j cut r) = SOME (j,cut) /\
  ba_stamp (BAPoll k en) = NONE /\
  ba_stamp (BATry j) = NONE
End

Theorem ba_batch_stamps:
  !js st. MAP ba_stamp (SND (ba_batch r c owr law st js)) =
    MAP (λj. SOME (j,law j.object_key)) js
Proof
  Induct >> simp[ba_batch_def,ba_ack_def,ba_stamp_def]
QED

Theorem ba_batch_commands:
  !js st. MAP (ba_observe BACommand) (SND (ba_batch r c owr law st js)) =
    MAP (λj. SOME (j,NONE,NONE)) js
Proof Induct >> simp[ba_batch_def,ba_ack_def,ba_observe_def]
QED

Triviality ba_paid_typed:
  ba_paid r c owr law st j ==>
  bx_typed_receipt r c j (j,SND (bx_receipt st j))
Proof
  simp[ba_paid_def] >> strip_tac >> drule bx_emission_typed >> simp[bx_receipt_def]
QED

Theorem ba_batch_receipts_checked:
  !js st j cut proof.
    MEM (BAResult j cut (SOME proof)) (SND (ba_batch r c owr law st js)) ==>
    cut = law j.object_key /\ bx_typed_receipt r c j (j,proof)
Proof
  Induct >> simp[ba_batch_def,ba_ack_def] >> metis_tac[ba_paid_typed]
QED

Triviality ba_stamp_changes:
  (law x = ba_edit k en law x) <=> x <> k
Proof
  Cases_on `x = k` >> gvs[ba_edit_def] >>
  Cases_on `law k` >> simp[set_policy_def]
QED

Triviality ba_stamps_edited:
  !js. (MAP (λj. SOME (j,law j.object_key)) js =
        MAP (λj. SOME (j,(ba_edit k en law) j.object_key)) js) <=>
       EVERY (λj. j.object_key <> k) js
Proof
  Induct >> simp[ba_stamp_changes]
QED

Triviality ba_batch_frame:
  !js st. EVERY (λj. j.object_key <> k) js ==>
    ba_batch r c owr law st js = ba_batch r c owr (ba_edit k en law) st js
Proof
  Induct >> simp[ba_batch_def] >> rpt strip_tac >>
  `k <> h.object_key` by metis_tac[] >>
  simp[ba_other_gate,ba_edit_def]
QED

Theorem ba_batch_exact:
  (ba_batch r c owr law st js = ba_batch r c owr (ba_edit k en law) st js) <=>
  EVERY (λj. j.object_key <> k) js
Proof
  eq_tac >- (strip_tac >>
    `MAP ba_stamp (SND (ba_batch r c owr law st js)) =
     MAP ba_stamp (SND (ba_batch r c owr (ba_edit k en law) st js))` by metis_tac[] >>
    fs[ba_batch_stamps,ba_stamps_edited]) >>
  metis_tac[ba_batch_frame]
QED

Definition ba_batch_schedule_def:
  ba_batch_schedule eager r c owr recv law st js k en tail pre =
    if eager then
      iwindow_run (SUC (LENGTH js)) (ba_step r c owr recv)
        (IWindow (law,st) (BAPoll k en::(MAP BATry js ++ tail)) pre)
    else
      iwindow_run (LENGTH js + 1) (ba_step r c owr recv)
        (IWindow (law,st) (MAP BATry js ++ BAPoll k en::tail) pre)
End

Theorem ba_batch_arrivals:
  ba_batch_schedule eager r c owr recv law st js k en tail pre =
    let fresh = ba_edit k en law;
        result = ba_batch r c owr (if eager then fresh else law) st js
    in IWindow (fresh,FST result) tail (pre ++ SND result)
Proof
  Cases_on `eager`
  >- simp[ba_batch_schedule_def,iwindow_run_def,iwindow_step_def,ba_step_def,ba_batch_window] >>
  pure_rewrite_tac[ba_batch_schedule_def,COND_CLAUSES,irun_suspend_resume,ba_batch_window,
                   DECIDE “1 = SUC 0”,iwindow_run_def] >>
  simp[iwindow_step_def,ba_step_def]
QED

Theorem ba_poll_through_ready_fifo:
  (ba_batch_schedule F r c owr recv law st js k en tail pre =
   ba_batch_schedule T r c owr recv law st js k en tail pre) <=>
  EVERY (λj. j.object_key <> k) js
Proof
  simp[ba_batch_arrivals] >> metis_tac[PAIR,ba_batch_exact]
QED

Theorem ba_batch_command_survives:
  ba_log BACommand (ba_batch_schedule F r c owr recv law st js k en tail pre) =
  ba_log BACommand (ba_batch_schedule T r c owr recv law st js k en tail pre)
Proof simp[ba_batch_arrivals,ba_log_def,ba_batch_commands,MAP_APPEND]
QED

(* A concrete published job uses its checked picks and replay hook. The
   revocation commits only when the upstream input is consumed. *)
Theorem ba_buffered_write_revoked:
  let j = bx_sample 11 23 []; owner = K (1n,2n); law = K (6n,T);
      scopes = (λq:bx_job. (q.scope,q.cases));
      atcut = ba_edit 11 F law;
      before = ba_schedule F (K T) scopes owner recv law bx_empty j 11 F tail pre;
      after = ba_schedule T (K T) scopes owner recv law bx_empty j 11 F tail pre
  in before = IWindow (atcut,bx_store j bx_empty) tail
                 (pre ++ [BAResult j (6,T) (SOME ((0,0),[]))]) /\
     after = IWindow (atcut,bx_empty) tail (pre ++ [BAResult j (7,F) NONE]) /\
     bx_store j bx_empty 11 = (1,23) /\ bx_empty 11 = (0,0)
Proof
  simp[ba_two_arrivals,ba_write_def,ba_ack_def] >> EVAL_TAC
QED

val _ = List.app (fn (name,th) => if null (hyp th) then () else raise Fail name)
  (DB.thms "bufferedAuthority");
