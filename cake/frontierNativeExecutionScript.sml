Theory frontierNativeExecution
Ancestors
  frontierNative frontierReplay frontierCheckpoint requestGrowthExecution requestMoveExecution
  requestGrowthWire vatWire vatTranslation ml_translator list pair pred_set option

(* These are the encoded inputs of the shipped worker. A complete-family
   promise makes a planner call before the selected call. An isolated
   branch has no planner prerequisite. *)
Definition afw_packet_def:
  afw_packet fs q m =
    23 :: rg_packet m q.case_number q.family.old_rows q.family.new_cases
      q.family.donor_rows q.family.overlaps fs q.locals q.start_port
      q.prefix_word q.suffix_word q.source_key q.target_key
      q.warrant_number q.reply_number q.result_type
End

Definition afw_calls_def:
  afw_calls fs (AFNWhole q) r =
    [(afw_packet fs q 0,[1n]); (afw_packet fs q (afn_mode q),r)] /\
  afw_calls fs (AFNSelected q) r = [(afw_packet fs q (afn_mode q),r)]
End

Definition afw_returns_def:
  afw_returns (ws,out) <=> AppReturns (LIST_TYPE NUM ws) vat_wire_v (LIST_TYPE NUM out)
End

Theorem afw_packet_exact:
  m <= 2 ==> (afw_returns (afw_packet fs q m,r) <=> afn_execute fs q m = r)
Proof simp[afw_returns_def,afw_packet_def,afn_execute_def,worker_returns_exact,wire_request_growth]
QED

Theorem afw_calls_exact:
  EVERY afw_returns (afw_calls fs ob r) <=> afn_observe fs ob = SOME r
Proof
  Cases_on `ob` >> rw[afw_calls_def,afn_observe_def,afn_read_def,afn_mode_def,afw_packet_exact] >>
  simp[afw_packet_exact]
QED

(* A tape orders the observations the resident makes. Unfolding each
   observation produces a sequence of actual packet/answer pairs. *)
Definition afw_transcript_def:
  afw_transcript fs [] = [] /\
  afw_transcript fs ((ob,r)::events) = afw_calls fs ob r ++ afw_transcript fs events
End

Theorem afw_transcript_exact:
  !events. EVERY afw_returns (afw_transcript fs events) <=> af_valid (afn_observe fs) events
Proof
  Induct >> simp[afw_transcript_def,af_valid_def] >>
  Cases_on `h` >> simp[afw_transcript_def,af_valid_def,afw_calls_exact]
QED

(* Control consumes the observed reply before selecting the next operation.
   Merely listing a series of individually successful calls cannot witness
   a run from a state whose next observation is different. *)
Definition afw_run_def:
  afw_run step fs s tape u <=>
    af_control step s tape = SOME u /\ EVERY afw_returns (afw_transcript fs tape)
End

Theorem afw_run_exact:
  afw_run step fs s tape u <=> af_run step (afn_observe fs) s tape u
Proof simp[afw_run_def,afw_transcript_exact,af_run_def]
QED

Theorem afw_run_step:
  afw_run step fs s ((ob,r)::rest) u <=>
    ?v. af_next step s ob r = SOME v /\ EVERY afw_returns (afw_calls fs ob r) /\
        afw_run step fs v rest u
Proof simp[afw_run_exact,af_run_cons,afw_calls_exact]
QED

(* The oracle can also drive the adaptive control forwards, without knowing
   any of its future packets. The answer contains the complete worker word. *)
Definition afw_answer_def:
  afw_answer fs (AFNWhole q) =
    (if vat_wire (afw_packet fs q 0) = [1] then
       SOME (vat_wire (afw_packet fs q (afn_mode q))) else NONE) /\
  afw_answer fs (AFNSelected q) = SOME (vat_wire (afw_packet fs q (afn_mode q)))
End

Theorem afw_answer_exact:
  afw_answer fs = afn_observe fs
Proof
  simp[FUN_EQ_THM] >> gen_tac >> Cases_on `x` >>
  rw[afw_answer_def,afw_packet_def,afn_mode_def,afn_observe_def,
     afn_read_def,afn_execute_def,wire_request_growth]
QED

Definition afw_drive_def:
  afw_drive step fs budget s = af_walk step (afw_answer fs) budget s
End

Theorem translated_frontier_drive:
  afw_run step fs s tape u <=> afw_drive step fs (LENGTH tape) s = (tape,u)
Proof simp[afw_drive_def,afw_answer_exact,afw_run_exact,af_walk_exact]
QED

(* Each archived observation may have used its own fact database. Concrete
   historical success is the only provenance assumed of this packet log. *)
Definition afw_attested_def:
  afw_attested tape <=>
    !ob r. MEM (ob,r) tape ==> afn_success r /\ ?past. EVERY afw_returns (afw_calls past ob r)
End

Theorem afw_attested_exact:
  afw_attested tape <=> afn_attested afn_observe tape
Proof simp[afw_attested_def,afn_attested_def,afw_calls_exact]
QED

Theorem translated_frontier_recheck:
  afw_attested tape /\ af_control step s tape = SOME u ==>
  (afw_run step gs s tape u <=> set (afn_profile afn_require tape) SUBSET set gs)
Proof simp[afw_run_exact,afw_attested_exact] >> metis_tac[afn_adaptive_recheck]
QED

Theorem translated_frontier_minimal:
  afw_attested tape /\ af_control step s tape = SOME u ==>
  ((!gs. set donor SUBSET set gs ==> afw_run step gs s tape u) <=>
    set (afn_profile afn_require tape) SUBSET set donor)
Proof simp[afw_run_exact,afw_attested_exact] >> metis_tac[afn_smallest_profile]
QED

(* A suspended prefix can be checked by its exact support, then execution
   continues in its saved control state. The suffix can be freshly chosen
   and need not have any prior witness. *)
Theorem translated_frontier_resume:
  afw_attested prefix /\ af_control step s prefix = SOME mid ==>
  (afw_run step gs s (prefix ++ suffix) u <=>
    set (afn_profile afn_require prefix) SUBSET set gs /\ afw_run step gs mid suffix u)
Proof
  strip_tac >>
  `!m. afw_run step gs s prefix m ==> m = mid`
    by (simp[afw_run_def] >> metis_tac[SOME_11]) >>
  `afw_run step gs s prefix mid <=> set (afn_profile afn_require prefix) SUBSET set gs`
    by metis_tac[translated_frontier_recheck] >>
  metis_tac[afw_run_exact,af_run_append]
QED

(* At a split cut, even a byte-identical fact on a different custodian
   cannot satisfy the admission rule for the designated shard. *)
Theorem translated_frontier_vat_cover:
  afw_attested tape /\ af_control step s tape = SOME u ==>
  (afw_run step (afn_shards owns shards) s tape u <=>
    !f. MEM f (afn_profile afn_require tape) ==>
        ?fs. MEM (owns f,fs) shards /\ MEM f fs)
Proof simp[afw_run_exact,afw_attested_exact] >> metis_tac[afn_vat_cover]
QED

Theorem translated_frontier_donation:
  afw_attested tape /\ af_control step s tape = SOME u ==>
  (afw_run step (here ++ offer) s tape u <=>
    set (afn_missing here tape) SUBSET set offer)
Proof simp[afw_run_exact,afw_attested_exact] >> metis_tac[afn_exact_donation]
QED

(* An arbitrary fresh budget advances from the restored control. Even if
   the new continuation parks early, its actual trace and last control are
   exactly those obtained by driving the combined budget from the start. *)
Theorem translated_frontier_drive_resume:
  afw_attested prefix /\ af_control step s prefix = SOME mid /\
  set (afn_profile afn_require prefix) SUBSET set gs /\
  afw_drive step gs budget mid = (future,u) ==>
  afw_drive step gs (LENGTH prefix + budget) s = (prefix ++ future,u)
Proof
  strip_tac >>
  `afw_drive step gs (LENGTH prefix) s = (prefix,mid)`
    by metis_tac[translated_frontier_recheck,translated_frontier_drive] >>
  pure_rewrite_tac[afw_drive_def] >> once_rewrite_tac[af_walk_add] >> fs[afw_drive_def]
QED
