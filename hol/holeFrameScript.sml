Theory holeFrame
Ancestors
  holeFrameCallback dependentFrameHandoff dependentFrameStatus dependentFrameDemand dependentFrameBranch
  dependentFrameWarrant dependentFrame dependentRepairWorker frontierNative
  requestTicketAction requestTransport residentCalculus rich_list list option pair pred_set

Datatype:
  hf_view = HFRoute | HFDispatch | HFIncoming | HFFinish
End
Datatype:
  hf_gap = HFNeedWarrant | HFNeedReply | HFProve (num # num # num)
End

(* Re-enter the saved key cut. The archival slots in q are placeholders:
   the holder may know either ticket first. Shape, seams and the partial
   key certificate must pass before exposing the selected resident. *)
Definition hf_open_def:
  hf_open n tape q =
    let f = q.family; m = afn_mode q in
    if df_prepare 1 n tape m q.case_number f.old_rows f.new_cases f.donor_rows
         f.overlaps q.locals q.start_port q.prefix_word q.suffix_word
         q.source_key q.target_key 0 q.result_type = [1] then
       df_lookup m q.case_number f.old_rows f.donor_rows
    else NONE
End

Definition hf_run_def:
  hf_run ph n tape fs q w a =
    let f = q.family in
    df_run ph n tape (afn_mode q) q.case_number f.old_rows f.new_cases f.donor_rows
      f.overlaps fs q.locals q.start_port q.prefix_word q.suffix_word q.source_key
      q.target_key w a q.result_type
End

Definition hf_dispatches_def:
  hf_dispatches v <=> v = HFDispatch \/ v = HFFinish
End
Definition hf_receives_def:
  hf_receives v <=> v = HFIncoming \/ v = HFFinish
End

Definition hf_static_def:
  hf_static q v =
    if v = HFFinish then
      df_request_facts q.source_key q.target_key q.result_type
        (df_rows (afn_mode q) q.case_number q.family.old_rows q.family.new_cases
                 q.family.donor_rows q.family.overlaps)
    else df_term_facts q.source_key ++ df_term_facts q.target_key
End

(* Known ticket numbers can still lack attestations at this cut. For an
   unfilled ticket, the associated ground triples become addressable once
   it arrives. The two endpoint requirements may then coincide. *)
Definition hf_known_facts_def:
  hf_known_facts q row view w a =
    hf_static q view ++
    (if hf_dispatches view then
       case w of NONE => [] | SOME t => df_warrant_facts q.locals q.start_port
         q.prefix_word q.suffix_word q.source_key t row else []) ++
    (if hf_receives view then
       case a of NONE => [] | SOME t => df_reply_facts q.locals q.start_port
         q.prefix_word q.suffix_word q.source_key t row else [])
End

Definition hf_gaps_def:
  hf_gaps fs q row view w a =
    (if hf_dispatches view /\ w = NONE then [HFNeedWarrant] else []) ++
    (if hf_receives view /\ a = NONE then [HFNeedReply] else []) ++
    MAP HFProve (df_missing fs (hf_known_facts q row view w a))
End

Definition hf_words_def:
  hf_words q row view w a =
    let path = q.suffix_word ++ FST row;
        dispatch = df_offer q.locals q.start_port q.prefix_word q.suffix_word
                            q.source_key 0 row;
        route = MAP SOME (TAKE 4 dispatch);
        outbound = route ++ [w;OPTION_MAP (rq_ticket_move path) w];
        incoming = [OPTION_MAP (rq_ticket_move path) a;a]
    in case view of HFRoute => route | HFDispatch => outbound | HFIncoming => incoming
       | HFFinish =>
         SOME 1 :: (outbound ++ incoming ++
         [hc_result path (rq_env (rq_clock_code (q.prefix_word ++ path) ::
            rq_port q.start_port q.prefix_word :: q.locals)) w a (SND row)])
End

(* This entry point retains every computed coordinate even when gaps remain.
   Releasing the requested projection additionally requires all its own gaps
   to have been discharged in the receiving vat. *)
Definition hf_snapshot_def:
  hf_snapshot n tape fs q view w a =
    OPTION_MAP (λrow. (hf_words q row view w a, hf_gaps fs q row view w a))
               (hf_open n tape q)
End
Definition hf_collect_def:
  hf_collect [] = SOME [] /\
  hf_collect (NONE::t) = NONE /\
  hf_collect (SOME x::t) = OPTION_MAP (CONS x) (hf_collect t)
End

Theorem hf_collect_some[simp]:
  !xs. hf_collect (MAP SOME xs) = SOME xs
Proof Induct >> simp[hf_collect_def]
QED

Definition hf_release_def:
  hf_release image = case image of
    SOME (fields,[]) => hf_collect fields | _ => NONE
End

Theorem hf_gaps_exact:
  hf_gaps fs q row v w a = [] <=>
    (hf_dispatches v ==> IS_SOME w) /\ (hf_receives v ==> IS_SOME a) /\
    set (hf_known_facts q row v w a) SUBSET set fs
Proof Cases_on `v` >> Cases_on `w` >> Cases_on `a` >> simp[hf_gaps_def,hf_dispatches_def,hf_receives_def,df_missing_empty]
QED

Theorem hf_missing_exact:
  MEM (HFProve f) (hf_gaps fs q row v w a) <=>
  MEM f (hf_known_facts q row v w a) /\ ~MEM f fs
Proof
  simp[hf_gaps_def,MEM_MAP,df_missing_mem] >> rw[] >> simp[]
QED

Triviality hf_mode:
  afn_mode q <> 0
Proof simp[afn_mode_def] >> rw[]
QED

(* Both the saved conversion evidence and the selected shape are independent
   of ticket values. A dispatch and its full callback share this guard. *)
Triviality hf_prepare_same:
  ph = 1 \/ ph = 2 ==>
  df_prepare ph n tape (afn_mode q) i old fresh ds ss vs s pre post l r w B =
  df_prepare 1 n tape (afn_mode q) i old fresh ds ss vs s pre post l r 0 B
Proof rw[df_prepare_def,df_tape_ok_def,hf_mode]
QED

Theorem hf_full_words:
  hf_words q row HFFinish (SOME w) (SOME a) =
    MAP SOME (df_value q.locals q.start_port q.prefix_word q.suffix_word q.source_key w a row)
Proof simp[hf_words_def,df_offer_def,df_value_def,LET_THM,rq_env_def,hc_closed]
QED

Theorem hf_partial_consistent:
  (ow = NONE \/ ow = SOME w) /\ (oa = NONE \/ oa = SOME a) ==>
  LIST_REL (λheld value. held = NONE \/ held = SOME value)
    (hf_words q row HFFinish ow oa)
    (df_value q.locals q.start_port q.prefix_word q.suffix_word q.source_key w a row)
Proof
  Cases_on `ow` >> Cases_on `oa` >>
  simp[hf_words_def,df_value_def,df_offer_def,LET_THM,rq_env_def,hc_closed] >>
  rw[] >> metis_tac[hc_compatible_def,hc_affine_exact,option_CASES]
QED

Theorem hf_dispatch_words:
  hf_words q row HFDispatch (SOME w) a =
    MAP SOME (df_offer q.locals q.start_port q.prefix_word q.suffix_word q.source_key w row)
Proof simp[hf_words_def,df_offer_def,LET_THM]
QED

Triviality hf_unpack:
  hf_release (SOME (fields,gaps)) =
    if gaps = [] then hf_collect fields else NONE
Proof Cases_on `gaps` >> simp[hf_release_def]
QED

Theorem hf_release_sound:
  hf_open n tape q = SOME row ==>
  ((hf_release (hf_snapshot n tape fs q HFDispatch (SOME w) ow) = SOME offer <=>
      hf_run 2 n tape fs q w a = 7::offer) /\
   (hf_release (hf_snapshot n tape fs q HFFinish (SOME w) (SOME a)) = SOME value <=>
      value = df_value q.locals q.start_port q.prefix_word q.suffix_word q.source_key w a row /\
      hf_run 1 n tape fs q w a = value))
Proof
  simp[hf_open_def,LET_THM] >> strip_tac >>
  simp[hf_run_def,df_run_def,hf_prepare_same,df_pending_def,df_emit_def,hf_mode,
       hf_collect_def,hf_unpack,hf_snapshot_def,hf_open_def,LET_THM,hf_dispatch_words,hf_full_words,
       hf_gaps_def,hf_dispatches_def,hf_receives_def,hf_known_facts_def,hf_static_def,
       df_required_def,df_facts_report_def,df_value_def,df_offer_def,NULL_EQ,MAP_MAP_o,
       combinTheory.o_DEF] >>
  rpt IF_CASES_TAC >> gvs[] >> metis_tac[]
QED

(* Incoming proof-bearing data may be consumed at this boundary without a
   warrant. Even a consumer that sees only the incoming view must ground its
   value at both endpoints. The callback and outbound write retain their
   respective obligations. *)
Theorem hf_incoming_exact:
  hf_open n tape q = SOME row ==>
  (hf_release (hf_snapshot n tape fs q HFIncoming w (SOME a)) = SOME pair <=>
   pair = [rq_ticket_move (q.suffix_word ++ FST row) a; a] /\
   df_missing fs (df_term_facts q.source_key ++ df_term_facts q.target_key) = [] /\
   df_replies fs q.locals q.start_port q.prefix_word q.suffix_word q.source_key a row)
Proof
  strip_tac >>
  simp[hf_snapshot_def,hf_unpack,hf_words_def,hf_gaps_exact,hf_dispatches_def,
       hf_receives_def,hf_known_facts_def,hf_static_def,LET_THM,hf_collect_def,
       df_replies_def,df_missing_empty,SUBSET_DEF,EVERY_MEM] >> metis_tac[]
QED

(* A donation may discharge an outstanding proof in place. It cannot fill
   an unknown field by guessing which of the supplied triples to select. *)
Definition hf_unpaid_def:
  hf_unpaid add HFNeedWarrant = T /\ hf_unpaid add HFNeedReply = T /\
  hf_unpaid add (HFProve f) = ~MEM f add
End

Theorem hf_gaps_after_donation:
  hf_gaps (add ++ fs) q row v w a = FILTER (hf_unpaid add) (hf_gaps fs q row v w a)
Proof
  simp[hf_gaps_def,df_missing_at_repair,FILTER_APPEND_DISTRIB,rich_listTheory.FILTER_MAP,combinTheory.o_DEF] >>
  rw[] >> simp[hf_unpaid_def]
QED

Theorem hf_snapshot_after_donation:
  hf_snapshot n tape (add ++ fs) q v w a =
    OPTION_MAP (λ(fields,gaps). (fields,FILTER (hf_unpaid add) gaps))
               (hf_snapshot n tape fs q v w a)
Proof Cases_on `hf_open n tape q` >> simp[hf_snapshot_def,hf_gaps_after_donation]
QED
