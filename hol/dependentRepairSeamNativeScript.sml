Theory dependentRepairSeamNative
Ancestors
  dependentRepairAtlasWitness dependentRepairSeam dependentRepairWorker dependentFrameRunLaws
  dependentFrameWarrant dependentFrameBranch dependentFrameDemand dependentFrameStatus
  dependentFrame dependentFrameRepair dependentFrameHandoff requestTicketAction frontierNative requestTransport requestTransportLaws
  residentCalculus residentChecker list rich_list option pair alist pred_set

(* Only selected, concrete offers and completed receipts can cross these
   seams. Their machine words remain paired with the issuing call. *)
Definition dsn_admits_def:
  dsn_admits (DRWCall ph k tape whole q) out <=>
    ~whole /\ case out of
      [7;key;src;dst;c;w0;w1] => ph = 2
    | [1;key;src;dst;c;w0;w1;a0;a1;v] => ph = 1 \/ ph = 3
    | _ => F
End

Definition dsn_lift_def:
  dsn_lift cuts i (old,call,out) =
    if dsn_admits call out /\ drw_native old call = out /\ drw_native (cuts i) call = out
    then SOME (call,out) else NONE
End

Datatype:
  dsn_edge = DSNReceive num | DSNForward num (num list) afn_question
End

(* Arrival reuses the actual issued envelope. Forwarding enters another
   resident call whose prefix denotes the whole clock just observed. Its
   next input warrant is the moved ticket; its proposed reply is the
   previous callback's result. Each is checked at the destination cut. *)
Definition dsn_next_def:
  dsn_next (DSNReceive a) (DRWCall ph k tape whole q,out) =
    (if ph = 2 /\ dsn_admits (DRWCall ph k tape whole q) out then
       SOME (DRWCall 3 k (TAKE k tape ++ TL out) F (q with reply_number := a))
     else NONE) /\
  dsn_next (DSNForward n prefix target) (call,out) =
    (case out of [1;key;src;dst;c;w0;w1;a0;a1;v] =>
       if dsn_admits call out /\ rc_eval (rq_env target.locals) target.source_key = key /\
          rq_port target.start_port target.prefix_word = dst /\
          rq_clock_code target.prefix_word = c
       then SOME (DRWCall 1 n prefix F (target with <| warrant_number := w1; reply_number := v |>))
       else NONE
     | _ => NONE)
End

Definition dsn_turn_def:
  dsn_turn cuts s e t state = case dsn_next e state of NONE => NONE | SOME call =>
    let out = drw_native (cuts t) call in
      if dsn_admits call out then SOME (call,out) else NONE
End

Definition dsn_chart_def:
  dsn_chart nodes edges cuts donors pin f <=>
    (!v. MEM v nodes ==>
       (pin v = NONE \/ pin v = SOME (f v)) /\
       ?old call out. f v = (call,out) /\ MEM (old,call,out) (donors v) /\
          dsn_admits call out /\ drw_native old call = out /\
          drw_native (cuts v) call = out) /\
    (!s e t. MEM (s,e,t) edges ==>
       ?call out. dsn_next e (f s) = SOME call /\ f t = (call,out) /\
                  drw_native (cuts t) call = out /\ dsn_admits call out)
End

Theorem dsn_turn_exact:
  dsn_turn cuts s e t state = SOME (call,out) <=>
  dsn_next e state = SOME call /\ drw_native (cuts t) call = out /\ dsn_admits call out
Proof
  Cases_on `dsn_next e state` >> simp[dsn_turn_def,LET_THM] >> rw[] >> metis_tac[]
QED

Theorem dsn_origin:
  MEM state (ds_pool (dsn_lift cuts) donors v) <=>
  ?old call out. state = (call,out) /\ MEM (old,call,out) (donors v) /\
        dsn_admits call out /\ drw_native old call = out /\ drw_native (cuts v) call = out
Proof
  simp[ds_pool_mem,EXISTS_PROD,dsn_lift_def] >>
  Cases_on `state` >> simp[] >> metis_tac[NOT_SOME_NONE,SOME_11,PAIR_EQ]
QED

Theorem dsn_turn_record:
  dsn_turn cuts s e t state = SOME result <=>
    ?call out. dsn_next e state = SOME call /\ result = (call,out) /\
               drw_native (cuts t) call = out /\ dsn_admits call out
Proof Cases_on `result` >> simp[dsn_turn_exact] >> metis_tac[PAIR_EQ]
QED

Theorem dsn_chart_exact:
  ds_ok nodes edges (dsn_lift cuts) donors pin (dsn_turn cuts) f <=>
  dsn_chart nodes edges cuts donors pin f
Proof
  simp[ds_ok_def,ds_local_def,dsn_chart_def,EVERY_MEM,FORALL_PROD,dsn_origin,dsn_turn_record] >>
  metis_tac[]

QED

(* This executes the native worker in both the offering and receiving
   scopes and checks every intermediate re-entry, including on cycles. *)
Theorem dsn_backtrack_exact:
  ds_internal nodes edges ==>
  (MEM rows (ds_backtrack nodes edges (dsn_lift cuts) donors pin (dsn_turn cuts)) <=>
   ?f. dsn_chart nodes edges cuts donors pin f /\ rows = ds_table f nodes)
Proof simp[ds_backtrack_exact,dsn_chart_exact]
QED

Theorem dsn_plan_exists:
  ds_spans nodes edges root paths ==>
  (IS_SOME (ds_plan nodes edges (dsn_lift cuts) donors pin (dsn_turn cuts) root paths) <=>
   ?f. dsn_chart nodes edges cuts donors pin f)
Proof simp[ds_plan_exists,dsn_chart_exact]
QED

Theorem dsn_receive_splice:
  dsn_next (DSNReceive a)
    (DRWCall 2 k tape F q,[7;key;src;dst;c;w0;w1]) =
  SOME (DRWCall 3 k (TAKE k tape ++ [key;src;dst;c;w0;w1]) F
                    (q with reply_number := a))
Proof simp[dsn_next_def,dsn_admits_def]
QED

Theorem dsn_forward_splice:
  ph = 1 \/ ph = 3 ==>
  (dsn_next (DSNForward n prefix target)
     (DRWCall ph k tape F q,[1;key;src;dst;rq_clock_code path;w0;w1;a0;a1;v]) =
   SOME call <=>
    rc_eval (rq_env target.locals) target.source_key = key /\
    rq_port target.start_port target.prefix_word = dst /\
    target.prefix_word = path /\
    call = DRWCall 1 n prefix F (target with <| warrant_number := w1; reply_number := v |>))
Proof
  simp[dsn_next_def,dsn_admits_def,rq_clock_faithful] >> rw[] >> metis_tac[]
QED

(* The issuer commits to a complete directed clock, endpoint warrants and
   selected closure before a receiving vat offers any reply. *)
Theorem dsn_offer_native:
  drw_native fs (DRWCall 2 k tape F q) = 7::offer ==>
  ?row. df_lookup (afn_mode q) q.case_number q.family.old_rows q.family.donor_rows = SOME row /\
    let path = q.suffix_word ++ FST row ;
        word = q.prefix_word ++ path ;
        key = rc_eval (rq_env q.locals) q.source_key ;
        src = rq_port q.start_port q.prefix_word ; dst = rq_port q.start_port word ;
        w0 = q.warrant_number ; w1 = rq_ticket_move path w0 in
    offer = [key;src;dst;rq_clock_code word;w0;w1] /\
    MEM (src,key,w0) fs /\ MEM (dst,key,w1) fs
Proof
  simp[drw_native_def,df_issue_iff,LET_THM] >> strip_tac >>
  qexists_tac `row` >>
  gvs[df_offer_def,df_issue_requirements,df_missing_empty,SUBSET_DEF,
      df_warrant_facts_def,LET_THM] >> metis_tac[]
QED

(* A returning worker restores the proof-relevant source environment and
   interprets the very callback in the admitted row, at the transported
   clock and reply. The receiver's environment is independently typed. *)
Theorem dsn_return_native:
  (ph = 1 \/ ph = 3) /\
  drw_native fs (DRWCall ph k tape F q) = [1;key;src;dst;c;w0;w1;a0;a1;v] ==>
  ?row. df_lookup (afn_mode q) q.case_number q.family.old_rows q.family.donor_rows = SOME row /\
    (let path = q.suffix_word ++ FST row ;
         word = q.prefix_word ++ path in
       key = rc_eval (rq_env q.locals) q.source_key /\
       src = rq_port q.start_port q.prefix_word /\ dst = rq_port q.start_port word /\
       c = rq_clock_code word /\ w0 = q.warrant_number /\ w1 = rq_ticket_move path w0 /\
       a1 = q.reply_number /\ a0 = rq_ticket_move path a1) /\
    v = rc_eval (rq_env (a0::w0::c::src::q.locals)) (SND row) /\
    rc_sem_env (rc_admits fs) (rq_context q.source_key q.locals) (rq_env (a0::w0::c::src::q.locals)) /\
    rc_sem_type (rc_admits fs) (rq_env (a0::w0::c::src::q.locals)) q.result_type v /\
    rc_sem_env (rc_admits fs) (rq_context q.target_key q.locals) (rq_env (a1::w1::c::dst::q.locals)) /\
    MEM (src,key,w0) fs /\ MEM (2+src,key,a0) fs /\ MEM (dst,key,w1) fs /\ MEM (2+dst,key,a1) fs
Proof
  pure_rewrite_tac[drw_native_def,COND_CLAUSES,GSYM AND_IMP_INTRO] >>
  disch_tac >> disch_tac >>
  assume_tac (Q.prove(`afn_mode q = 1 \/ afn_mode q = 2`,
                      simp[afn_mode_def] >> rw[])) >>
  drule_all df_run_selected_typed >> strip_tac >>
  gvs[df_run_receipt_iff,df_value_def,df_offer_def,LET_THM]
QED

Theorem dsn_table_node:
  ds_internal nodes edges /\
  MEM rows (ds_backtrack nodes edges (dsn_lift cuts) donors pin (dsn_turn cuts)) /\
  MEM i nodes /\ ds_read rows i = (call,out) ==>
  dsn_admits call out /\ drw_native (cuts i) call = out /\
  ?old. MEM (old,call,out) (donors i) /\ drw_native old call = out
Proof
  strip_tac >>
  `?f. dsn_chart nodes edges cuts donors pin f /\ rows = ds_table f nodes`
     by metis_tac[dsn_backtrack_exact] >>
  `f i = (call,out)` by metis_tac[ds_table_reads] >>
  fs[dsn_chart_def] >> first_x_assum (qspec_then `i` mp_tac) >>
  simp[] >> metis_tac[PAIR_EQ]
QED

Theorem dsn_table_edge:
  ds_internal nodes edges /\
  MEM rows (ds_backtrack nodes edges (dsn_lift cuts) donors pin (dsn_turn cuts)) /\
  MEM (s,e,t) edges ==>
  dsn_turn cuts s e t (ds_read rows s) = SOME (ds_read rows t)
Proof
  strip_tac >> `MEM s nodes /\ MEM t nodes`
    by (fs[ds_internal_def,EVERY_MEM,FORALL_PROD] >> metis_tac[]) >>
  `?f. ds_ok nodes edges (dsn_lift cuts) donors pin (dsn_turn cuts) f /\ rows = ds_table f nodes`
    by metis_tac[ds_backtrack_exact] >>
  gvs[ds_ok_def,EVERY_MEM,FORALL_PROD,ds_table_reads] >> metis_tac[]
QED

(* The same receiver chart can contain native returns selected by different
   callbacks. Each one has a result at its own dependent type, determined
   by the source environment carried in that row of the checked table. *)
Theorem dsn_table_typed:
  ds_internal nodes edges /\
  MEM rows (ds_backtrack nodes edges (dsn_lift cuts) donors pin (dsn_turn cuts)) /\
  MEM i nodes /\
  ds_read rows i = (DRWCall ph n tape F q,[1;key;src;dst;c;w0;w1;a0;a1;v]) ==>
  rc_sem_type (rc_admits (cuts i)) (rq_env (a0::w0::c::src::q.locals)) q.result_type v /\
  rc_sem_env (rc_admits (cuts i)) (rq_context q.target_key q.locals)
             (rq_env (a1::w1::c::dst::q.locals)) /\
  MEM (src,key,w0) (cuts i) /\ MEM (2+src,key,a0) (cuts i) /\
  MEM (dst,key,w1) (cuts i) /\ MEM (2+dst,key,a1) (cuts i)
Proof
  strip_tac >> drule_all dsn_table_node >> simp[dsn_admits_def] >>
  disch_then (CONJUNCTS_THEN2 assume_tac (CONJUNCTS_THEN2 assume_tac kall_tac)) >>
  drule_all dsn_return_native >> simp[LET_THM] >> metis_tac[]
QED

(* Passing an output to another resident preserves the recorded path as a
   literal prefix and extends it by that resident's selected branch. The
   new closure sees the previous moved warrant and the previous result
   becomes the incoming reply, transported through the new branch. *)
Theorem dsn_forward_return:
  (ph = 1 \/ ph = 3) /\
  dsn_turn cuts s (DSNForward n prefix target) t
      (DRWCall ph k tape F q,[1;key;src;dst;rq_clock_code path;w0;w1;a0;a1;v]) =
     SOME (call,[1;next_key;u;z;c';h0;h1;b0;b1;value]) ==>
  ?row. df_lookup (afn_mode target) target.case_number target.family.old_rows target.family.donor_rows =
         SOME row /\
    let leg = target.suffix_word ++ FST row in
      target.prefix_word = path /\ next_key = key /\ u = dst /\
      c' = rq_clock_code (path ++ leg) /\
      h0 = w1 /\ h1 = rq_ticket_move leg w1 /\ b1 = v /\ b0 = rq_ticket_move leg v /\
      value = rc_eval (rq_env (b0::h0::c'::u::target.locals)) (SND row) /\
      rc_sem_type (rc_admits (cuts t)) (rq_env (b0::h0::c'::u::target.locals)) target.result_type value
Proof
  disch_then (CONJUNCTS_THEN2 assume_tac mp_tac) >> pure_rewrite_tac[dsn_turn_exact] >>
  asm_simp_tac (srw_ss()) [dsn_next_def,dsn_admits_def,rq_clock_faithful] >> rw[] >> gvs[] >>
  drule (SIMP_RULE (srw_ss()) [] (Q.INST [`ph` |-> `1n`] dsn_return_native)) >>
  simp[LET_THM,afn_mode_def] >> disch_then (qx_choose_then `row` strip_assume_tac) >>
  qexists_tac `row` >> gvs[]
QED

Triviality dsn_live_admitted:
  dsn_admits call out ==> df_live_result out
Proof
  Cases_on `call` >> Cases_on `out` >> simp[dsn_admits_def,df_live_result_def] >>
  BasicProvers.every_case_tac >> fs[]
QED

(* Separate the structural source, pin and transport data from the receiving
   replay. Archive and receiver may be unrelated cuts. *)
Triviality dsn_saved_source:
  (?old call out. x = (call,out) /\ MEM (old,call,out) ds /\
       dsn_admits call out /\ drw_native old call = out /\ drw_native here call = out) <=>
  (?old. MEM (old,FST x,SND x) ds /\ drw_native old (FST x) = SND x) /\
  dsn_admits (FST x) (SND x) /\ drw_native here (FST x) = SND x
Proof Cases_on `x` >> simp[] >> metis_tac[]
QED

Triviality dsn_saved_edge:
  (?call out. dsn_next e x = SOME call /\ y = (call,out) /\
       drw_native here call = out /\ dsn_admits call out) <=>
  dsn_next e x = SOME (FST y) /\ drw_native here (FST y) = SND y /\
  dsn_admits (FST y) (SND y)
Proof Cases_on `y` >> simp[] >> metis_tac[]
QED

Triviality dsn_here:
  dsn_chart nodes edges cuts donors pin f /\ MEM v nodes ==>
  drw_native (cuts v) (FST (f v)) = SND (f v) /\ dsn_admits (FST (f v)) (SND (f v))
Proof
  simp[dsn_chart_def,dsn_saved_source,dsn_saved_edge] >> metis_tac[]
QED

Triviality dsn_recheck_here:
  dsn_chart nodes edges cuts donors pin f /\ MEM v nodes ==>
  (drw_native here (FST (f v)) = SND (f v) <=>
   set (drw_need (FST (f v))) SUBSET set here)
Proof
  strip_tac >> irule drw_native_recheck >>
  simp[drw_attested_def] >> metis_tac[dsn_here,dsn_live_admitted]
QED

(* Check the existing assignment, including its exact raw words and
   originating calls. Edge receipts require no additional facts because an
   internal edge's target is itself already among the revalidated slots. *)
Theorem dsn_chart_regraft:
  ds_internal nodes edges /\ dsn_chart nodes edges before donors pin f ==>
  (dsn_chart nodes edges after donors pin f <=>
   !v. MEM v nodes ==> set (drw_need (FST (f v))) SUBSET set (after v))
Proof
  strip_tac >>
  `!v. MEM v nodes ==> (drw_native (after v) (FST (f v)) = SND (f v) <=>
                        set (drw_need (FST (f v))) SUBSET set (after v))`
     by metis_tac[dsn_recheck_here] >>
  eq_tac >- metis_tac[dsn_here] >>
  fs[dsn_chart_def,dsn_saved_source,dsn_saved_edge,ds_internal_def,EVERY_MEM,FORALL_PROD] >>
  metis_tac[]
QED

Triviality dsn_source_word:
  (dsn_lift cuts v d = SOME x) <=>
  SND d = x /\ dsn_admits (FST x) (SND x) /\ drw_native (FST d) (FST x) = SND x /\
  drw_native (cuts v) (FST x) = SND x
Proof
  PairCases_on `d` >> Cases_on `x` >> simp[dsn_lift_def] >> rw[] >> metis_tac[]
QED

Theorem dsn_origins_stable:
  dsn_chart nodes edges before donors pin f /\
  dsn_chart nodes edges after donors pin f /\ MEM v nodes ==>
  ds_sources (dsn_lift before) donors v (f v) =
  ds_sources (dsn_lift after) donors v (f v)
Proof
  strip_tac >>
  `(\d. dsn_lift before v d = SOME (f v)) = (\d. dsn_lift after v d = SOME (f v))`
    by (simp[FUN_EQ_THM,dsn_source_word] >> metis_tac[dsn_here]) >>
  asm_rewrite_tac[ds_sources_def]
QED

Triviality dsn_sources_on:
  !xs. (!v. MEM v xs ==> ds_sources l offers v (f v) = ds_sources r offers v (f v)) ==>
    ds_donations l offers (ds_table f xs) = ds_donations r offers (ds_table f xs)
Proof
  Induct >> simp[ds_table_def,ds_donations_def] >> rpt strip_tac >>
  `ds_sources l offers h (f h) = ds_sources r offers h (f h)` by metis_tac[] >>
  fs[ds_table_def]
QED

(* A recut preserving one solved chart preserves the entire ordered fiber
   of donor itineraries over it. Distinct originating cuts stay distinct,
   even for two archived donors supplying identical target code/words. *)
Theorem dsn_chart_provenance_regraft:
  ds_internal nodes edges /\ dsn_chart nodes edges before donors pin f ==>
  ((dsn_chart nodes edges after donors pin f /\
    ds_donations (dsn_lift before) donors (ds_table f nodes) =
    ds_donations (dsn_lift after) donors (ds_table f nodes)) <=>
   !v. MEM v nodes ==> set (drw_need (FST (f v))) SUBSET set (after v))
Proof
  strip_tac >> drule_all dsn_chart_regraft >> strip_tac >> eq_tac >- metis_tac[] >>
  strip_tac >> conj_tac >- metis_tac[] >> irule dsn_sources_on >>
  metis_tac[dsn_origins_stable]
QED

Theorem dsn_chart_topup:
  ds_internal nodes edges /\ dsn_chart nodes edges before donors pin f ==>
  (dsn_chart nodes edges (\v. grants v ++ after v) donors pin f <=>
   !v. MEM v nodes ==> set (df_missing (after v) (drw_need (FST (f v)))) SUBSET set (grants v))
Proof
  strip_tac >> drule_all dsn_chart_regraft >>
  disch_then (qspec_then `\v. grants v ++ after v` mp_tac) >>
  simp[SUBSET_DEF,df_missing_mem] >> metis_tac[]
QED

(* One swap separates the source and destination warrant facts.  The
   archived callback returns the pulled reply as proof of its ground type. *)
Definition nx_question_def:
  nx_question = case daw_frame [T] 3 0 of DRWCall ph k saved all q => q
End
Definition nx_issue_def:
  nx_issue = DRWCall 2 1 [1] F nx_question
End
Definition nx_offer_def:
  nx_offer = [7n;7;0;1;3;20;21]
End
Definition nx_arrival_def:
  nx_arrival = DRWCall 3 1 ([1] ++ TL nx_offer) F (nx_question with reply_number := 31)
End
Definition nx_receipt_def:
  nx_receipt = [1n;7;0;1;3;20;21;30;31;30]
End
Definition nx_warrants_def:
  nx_warrants = [(0n,7n,20n);(1,7,21)]
End
Definition nx_replies_def:
  nx_replies = [(2n,7n,30n);(3,7,31)]
End

Theorem nx_packets:
  drw_native nx_warrants nx_issue = nx_offer /\
  drw_native (nx_replies ++ nx_warrants) nx_arrival = nx_receipt /\
  drw_need nx_arrival = nx_warrants ++ nx_replies /\
  drw_need nx_issue = nx_warrants
Proof EVAL_TAC
QED

Triviality nx_recheck:
  df_live_result out /\ drw_native old call = out ==>
  drw_native fs call =
    if NULL (df_missing fs (drw_need call)) then out
    else df_facts_report (df_missing fs (drw_need call))
Proof Cases_on `call` >> simp[drw_native_def,drw_need_def] >> metis_tac[df_run_recheck,LET_THM]
QED

Theorem nx_arrival_at_cut:
  drw_native fs nx_arrival =
    if NULL (df_missing fs (nx_warrants ++ nx_replies)) then nx_receipt
    else df_facts_report (df_missing fs (nx_warrants ++ nx_replies))
Proof
  mp_tac (Q.INST [`out` |-> `nx_receipt`, `old` |-> `nx_replies ++ nx_warrants`,
                    `call` |-> `nx_arrival`] nx_recheck) >>
  simp[nx_packets,nx_receipt_def,df_live_result_def]
QED

Theorem nx_reports:
  drw_native (nx_replies ++ [(1,7,21)]) nx_arrival = [6;1;0;7;20] /\
  drw_native (nx_replies ++ [(0,7,20)]) nx_arrival = [6;1;1;7;21]
Proof EVAL_TAC
QED

(* Each statement quantifies over the whole destination database.  It may
   carry arbitrary unrelated witnesses, duplicate facts and delayed replies. *)
Theorem nx_revoke_one_endpoint:
  set nx_replies SUBSET set fs ==>
  ((MEM (1,7,21) fs /\ ~MEM (0,7,20) fs ==>
       drw_native fs nx_arrival = [6;1;0;7;20]) /\
   (MEM (0,7,20) fs /\ ~MEM (1,7,21) fs ==>
       drw_native fs nx_arrival = [6;1;1;7;21]))
Proof
  simp_tac bool_ss [nx_arrival_at_cut,df_missing_def] >>
  `nub (nx_warrants ++ nx_replies) = [(0n,7n,20n);(1,7,21);(2,7,30);(3,7,31)]`
    by EVAL_TAC >>
  simp[nx_replies_def] >> rw[] >> simp[df_facts_report_def]
QED

Definition nx_cuts_def:
  nx_cuts fs (i:num) = if i = 0 then nx_warrants else fs
End

Definition nx_donors_def:
  nx_donors (i:num) = if i = 0 then [(nx_warrants,nx_issue,nx_offer)]
                        else [(nx_replies ++ nx_warrants,nx_arrival,nx_receipt)]
End

Definition nx_solve_def:
  nx_solve fs = ds_backtrack [0;1] [(0,DSNReceive 31,1)]
    (dsn_lift (nx_cuts fs)) nx_donors (λi. NONE) (dsn_turn (nx_cuts fs))
End

Theorem nx_receive:
  dsn_next (DSNReceive 31) (nx_issue,nx_offer) = SOME nx_arrival /\
  dsn_admits nx_issue nx_offer /\ dsn_admits nx_arrival nx_receipt
Proof EVAL_TAC
QED

Theorem nx_solutions:
  nx_solve fs =
  if drw_native fs nx_arrival = nx_receipt
  then [[(0,nx_issue,nx_offer);(1,nx_arrival,nx_receipt)]] else []
Proof
  Cases_on `drw_native fs nx_arrival = nx_receipt` >>
  simp[nx_solve_def,ds_backtrack_def,ds_tables_def,ds_local_def,ds_ok_def,ds_pool_def,ds_decode_def,
       ds_table_def,ds_read_def,dsn_lift_def,dsn_turn_def,nx_cuts_def,nx_donors_def,nx_packets,
       nx_receive,nub_def,ALOOKUP_def,LET_THM]
QED

Theorem nx_chart_admitted:
  nx_solve fs <> [] <=> set (nx_warrants ++ nx_replies) SUBSET set fs
Proof
  Cases_on `df_missing fs (nx_warrants ++ nx_replies) = []` >>
  fs[nx_solutions,nx_arrival_at_cut,NULL_EQ,df_missing_empty,df_facts_report_def,nx_receipt_def]
QED

Theorem nx_chart_receives_or_blocks:
  nx_solve (nx_replies ++ nx_warrants) =
        [[(0,nx_issue,nx_offer);(1,nx_arrival,nx_receipt)]] /\
  nx_solve (nx_replies ++ [(1,7,21)]) = [] /\
  nx_solve (nx_replies ++ [(0,7,20)]) = []
Proof simp[nx_solutions,nx_packets,nx_reports,nx_receipt_def]
QED

(* The destination of the first call issues a new callback on the same key.
   Its code reads the newly extended clock from its environment. *)
Definition nx_forward_target_def:
  nx_forward_target = nx_question with
     <| prefix_word := [T];
        family := <| old_rows := [(3,[T],RVar 2)]; new_cases := [2n];
                     donor_rows := [(2,[T],RVar 2)]; overlaps := [(3,2)] |>;
        result_type := RNat |>
End

Definition nx_forward_call_def:
  nx_forward_call = DRWCall 1 1 [1] F
     (nx_forward_target with <| warrant_number := 21; reply_number := 30 |>)
End

Definition nx_forwarded_def:
  nx_forwarded = [1n;7;1;0;7;21;20;31;30;7]
End

Theorem nx_forward_roundtrip:
  dsn_next (DSNForward 1 [1] nx_forward_target) (nx_arrival,nx_receipt) =
    SOME nx_forward_call /\
  dsn_turn (nx_cuts (nx_replies ++ nx_warrants)) 1
    (DSNForward 1 [1] nx_forward_target) 2 (nx_arrival,nx_receipt) =
    SOME (nx_forward_call,nx_forwarded) /\
  rq_clock_code [T;T] = 7
Proof EVAL_TAC
QED

(* The shorter clock names the same port and the same key. *)
Theorem nx_same_endpoint_wrong_clock:
  let short = nx_forward_target with <| start_port := T; prefix_word := [] |> in
    rc_eval (rq_env short.locals) short.source_key = 7 /\
    rq_port short.start_port short.prefix_word = 1 /\
    rq_clock_code short.prefix_word = 1 /\
    dsn_next (DSNForward 1 [1] short) (nx_arrival,nx_receipt) = NONE
Proof EVAL_TAC
QED
