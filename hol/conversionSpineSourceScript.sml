Theory conversionSpineSource
Ancestors
  conversionSpine conversionSource conversionSourceFrame conversionSourceCode conversionSourceScope
  conversionScriptMachine conversionSourceReplay dependentFrameWarrant dependentFrameRunLaws requestTransport residentCalculus
  list arithmetic option pair sum

(* Frame views supplied to the existing single-request interpreter and the
   linked conversion interpreter describe the same dependent worker action. *)
Definition dss_request_def:
  dss_request vs start p e =
    <| sdf_mode := e.ds_mode; sdf_selected := e.ds_case; sdf_old := e.ds_old;
       sdf_fresh := e.ds_fresh; sdf_donors := e.ds_donors; sdf_seams := e.ds_seams;
       sdf_env := vs; sdf_start := start; sdf_pre := p.ds_clock; sdf_post := e.ds_post;
       sdf_lhs := p.ds_key; sdf_rhs := e.ds_target; sdf_warrant := p.ds_warrant;
       sdf_reply := 0; sdf_type := e.ds_type |>
End

Theorem dss_call_frame:
  dsp_call df_run vs start fs ph k tape p e a =
  sdf_raw ph k tape fs (dss_request vs start p e) a
Proof simp[dsp_call_def,sdf_raw_def,dss_request_def]
QED

(* The stamp identifies an issue attempt in the actual source world's local timeline.
   A blocked native call also produces an observable cut. Its clock can advance
   while an earlier offer continues to bear the same dispatch stamp. *)
Datatype:
  dss_frame = <| dss_cursor : dsp_cursor; dss_epoch : num;
                 dss_stamp : num option; dss_last : dsp_obs option |>
End

Datatype:
  dss_error = DSSUnanchored | DSSProtocol dsp_obs
End

Definition dss_permit_def:
  dss_permit live chosen (DSPIssue e) =
    ((?p q. live.dss_cursor = DSPAt p /\ chosen.dss_cursor = DSPAt q) /\
     live.dss_stamp = NONE /\ chosen.dss_stamp = NONE) /\
  dss_permit live chosen (DSPReturn e a) =
    (live.dss_cursor = chosen.dss_cursor /\ live.dss_stamp = chosen.dss_stamp /\
     IS_SOME live.dss_stamp /\ ?p old offer. live.dss_cursor = DSPSent p old offer)
End

Definition dss_read_def:
  dss_read f i =
    case f.dss_last of SOME (DSPWire name mode sel words) => oi_fetch words i | _ => NONE
End

Definition dss_next_def:
  dss_next live chosen obs z =
    let changed = (z <> chosen.dss_cursor) in
    live with <| dss_cursor := if changed then z else live.dss_cursor;
       dss_epoch := SUC live.dss_epoch;
       dss_stamp := if changed then
                      (case z of DSPAt _ => NONE | DSPSent _ _ _ => SOME live.dss_epoch)
                    else live.dss_stamp;
       dss_last := SOME obs |>
End

Definition dss_act_def:
  dss_act vs start cuts live chosen op =
    if dss_permit live chosen op then
      let (obs,z) = dsp_step df_run vs start (cuts live.dss_epoch) chosen.dss_cursor op in
      case obs of DSPWire n m i ws => INR (dss_next live chosen obs z)
                | _ => INL (DSSProtocol obs)
    else INL DSSUnanchored
End

Definition dss_admits_def:
  dss_admits vs start cuts live chosen op made <=>
    dss_permit live chosen op /\
    ?id mode sel words z.
      dsp_step df_run vs start (cuts live.dss_epoch) chosen.dss_cursor op =
        (DSPWire id mode sel words,z) /\
      made = dss_next live chosen (DSPWire id mode sel words) z
End

Theorem dss_admits_exact:
  dss_act vs start cuts live chosen op = INR made <=>
  dss_admits vs start cuts live chosen op made
Proof
  simp[dss_act_def,dss_admits_def,LET_THM] >> Cases_on `dss_permit live chosen op` >>
  simp[] >> Cases_on `dsp_step df_run vs start (cuts live.dss_epoch) chosen.dss_cursor op` >>
  Cases_on `q` >> simp[EQ_SYM_EQ]
QED

(* It is safe to select a previous issue site, even after changing the cut.
   If the new cut reports a missing fact, the running origin stays in place.
   The source may branch on the actual worker report and try another origin. *)
Theorem dss_pending_historical:
  dss_permit live chosen op /\
  dsp_step df_run vs start (cuts live.dss_epoch) chosen.dss_cursor op =
     (DSPWire id m i words,chosen.dss_cursor) ==>
  dss_act vs start cuts live chosen op =
    INR (live with <| dss_epoch := SUC live.dss_epoch;
                      dss_last := SOME (DSPWire id m i words) |>)
Proof simp[dss_act_def,dss_next_def,LET_THM] >> rw[] >> simp[theorem "dss_frame_component_equality"]
QED

Theorem dss_reissued_refuses:
  live.dss_stamp <> chosen.dss_stamp ==>
  dss_act vs start cuts live chosen (DSPReturn e a) = INL DSSUnanchored
Proof simp[dss_act_def,dss_permit_def]
QED

Theorem dss_issued_exact:
  live.dss_cursor = DSPAt current /\ chosen.dss_cursor = DSPAt p /\
  live.dss_stamp = NONE /\ chosen.dss_stamp = NONE ==>
  ((?f. dss_act vs start cuts live chosen (DSPIssue e) = INR f /\
         f.dss_cursor = DSPSent p e offer /\ f.dss_stamp = SOME live.dss_epoch /\
         f.dss_last = SOME (dsp_wire e (7::offer))) <=>
   ?row. dsp_row e = SOME row /\
     offer = df_offer vs start p.ds_clock e.ds_post p.ds_key p.ds_warrant row /\
     sdf_raw 2 e.ds_count e.ds_witness (cuts live.dss_epoch) (dss_request vs start p e) 0 =
       7::offer)
Proof
  strip_tac >>
  Cases_on `dsp_step df_run vs start (cuts live.dss_epoch) (DSPAt p) (DSPIssue e)` >>
  Cases_on `q` >> Cases_on `r` >>
  gvs[dss_act_def,dss_permit_def,dss_next_def,dsp_wire_def,LET_THM,
      GSYM dss_call_frame,dsp_issued] >>
  first_x_assum (mp_tac o GSYM) >> simp[dsp_step_def,dsp_wire_def,LET_THM] >>
  BasicProvers.every_case_tac >> gvs[] >> metis_tac[]
QED

Theorem dss_release:
  chosen.dss_cursor = DSPSent p saved offer /\
  dss_act vs start cuts live chosen (DSPReturn e a) = INR made /\
  made.dss_cursor = DSPAt t ==>
  live.dss_cursor = DSPSent p saved offer /\
  live.dss_stamp = chosen.dss_stamp /\ IS_SOME live.dss_stamp /\
  made.dss_stamp = NONE /\ made.dss_epoch = SUC live.dss_epoch /\
  ?row. dsp_row e = SOME row /\ dsp_envelope saved = dsp_envelope e /\
    dsp_link p (dsp_marks e row) a /\ t = dsp_arrive p e row a /\
    sdf_raw 3 saved.ds_count (saved.ds_witness ++ offer) (cuts live.dss_epoch)
      (dss_request vs start p e) a =
        df_value vs start p.ds_clock e.ds_post p.ds_key p.ds_warrant a row /\
    made.dss_last =
      SOME (dsp_wire e (df_value vs start p.ds_clock e.ds_post p.ds_key p.ds_warrant a row))
Proof
  simp[dss_admits_exact,dss_admits_def,dss_permit_def] >> strip_tac >>
  Cases_on `z = DSPSent p saved offer` >> gvs[dss_next_def,LET_THM] >>
  gvs[dsp_returned,GSYM dss_call_frame] >> metis_tac[]
QED

(* The type of the old continuation uses the pulled reply. Destination
   admission uses the arriving reply and the pushed warrant. Both judgments
   use the receiving cut even when CSDo selected a historical frame. *)
Theorem dss_release_typed:
  chosen.dss_cursor = DSPSent p saved offer /\
  dss_act vs start cuts live chosen (DSPReturn e a) = INR made /\
  made.dss_cursor = DSPAt t /\ (e.ds_mode = 1 \/ e.ds_mode = 2) /\
  made.dss_last = SOME (dsp_wire e [1;key;src;dst;clock;w0;w1;a0;a1;v]) ==>
  let fs = cuts live.dss_epoch in
    rc_sem_env (rc_admits fs) (rq_context p.ds_key vs) (rq_env (a0::w0::clock::src::vs)) /\
    rc_sem_type (rc_admits fs) (rq_env (a0::w0::clock::src::vs)) e.ds_type v /\
    rc_sem_env (rc_admits fs) (rq_context e.ds_target vs) (rq_env (a1::w1::clock::dst::vs)) /\
    MEM (src,key,w0) fs /\ MEM (2+src,key,a0) fs /\
    MEM (dst,key,w1) fs /\ MEM (2+dst,key,a1) fs
Proof
  strip_tac >> drule_all dss_release >> strip_tac >>
  gvs[dsp_wire_def,sdf_raw_def,dss_request_def] >> simp[LET_THM] >>
  FIRST (map (fn mode => drule_at Any (SIMP_RULE (srw_ss()) []
    (Q.INST [`ph` |-> `3`,`mode` |-> mode] df_run_selected_typed))) [`1`,`2`]) >>
  simp[]
QED

(* A stale flight stops at the return instruction before either any later
   conversion or a successful source event can enter the journal. *)
Theorem dss_stale_source:
  cs_at ph st.cs_history = SOME chosen /\ 0 < st.cs_fuel /\
  (HD st.cs_history).dss_stamp <> chosen.dss_stamp ==>
  csc_run dss_read (dss_act vs start cuts)
    (csc_compile (CSSeq (CSDo ph (DSPReturn e a)) later)) st =
  (CSRefused ph (DSPReturn e a) DSSUnanchored, st with cs_fuel := PRE st.cs_fuel)
Proof
  strip_tac >>
  simp[csc_compile_exact,cs_eval_def,cs_step_def,cs_bind_def,dss_reissued_refuses]
QED

(* Reusing a shorter dispatch label is sound for a particular pending
   operation precisely when no archived copy of that same cursor can alias
   its live stamp. Other operations in the history impose no constraint. *)
Definition dss_relabel_def:
  dss_relabel f x = x with dss_stamp := OPTION_MAP f x.dss_stamp
End

Theorem dss_label_exact:
  live.dss_cursor = DSPSent p saved offer /\ live.dss_stamp = SOME current ==>
  ((!old. MEM old hs ==>
       (dss_permit (dss_relabel f live) (dss_relabel f old) (DSPReturn e a) <=>
        dss_permit live old (DSPReturn e a))) <=>
   !old spent. MEM old hs /\ old.dss_cursor = live.dss_cursor /\
               old.dss_stamp = SOME spent /\ f spent = f current ==> spent = current)
Proof
  strip_tac >> simp[dss_permit_def,dss_relabel_def,IS_SOME_EXISTS] >>
  eq_tac >> rpt strip_tac
  >- (first_x_assum drule >> simp[]) >>
  Cases_on `old.dss_stamp` >> simp[] >> metis_tac[]
QED

Triviality dss_clock_field:
  oi_fetch (a::b::c::d::clock::rest) 4 = SOME clock
Proof EVAL_TAC
QED

(* A branch after a historical issue sees the precise path through the
   selected row. Its two continuations may themselves use any historical
   cuts. Only the reached arm is installed, with the actual offer saved. *)
Theorem dss_compiled_clock_cut:
  let live = HD st.cs_history;
      offer = df_offer vs start p.ds_clock e.ds_post p.ds_key p.ds_warrant row in
  cs_at ph st.cs_history = SOME chosen /\ 0 < st.cs_fuel /\
  live.dss_cursor = DSPAt current /\ chosen.dss_cursor = DSPAt p /\
  live.dss_stamp = NONE /\ chosen.dss_stamp = NONE /\
  dsp_row e = SOME row /\
  sdf_raw 2 e.ds_count e.ds_witness (cuts live.dss_epoch) (dss_request vs start p e) 0 =
     7::offer ==>
  ?made after.
    made.dss_cursor = DSPSent p e offer /\ made.dss_stamp = SOME live.dss_epoch /\
    made.dss_last = SOME (dsp_wire e (7::offer)) /\
    after = st with <| cs_fuel := PRE st.cs_fuel; cs_history := made::st.cs_history;
                cs_path := (ph,DSPIssue e,chosen,made)::st.cs_path |> /\
    csc_run dss_read (dss_act vs start cuts)
      (csc_compile (CSSeq (CSDo ph (DSPIssue e)) (CSIf CSNow 4 clock yes no))) st =
    cs_eval dss_read (dss_act vs start cuts)
      (if rq_clock_code (p.ds_clock ++ (e.ds_post ++ FST row)) = clock
       then yes else no) after
Proof
  simp_tac (srw_ss()) [LET_THM] >> strip_tac >>
  qabbrev_tac `offer = df_offer vs start p.ds_clock e.ds_post p.ds_key p.ds_warrant row` >>
  `?made. dss_act vs start cuts (HD st.cs_history) chosen (DSPIssue e) = INR made /\
      made.dss_cursor = DSPSent p e offer /\ made.dss_stamp = SOME (HD st.cs_history).dss_epoch /\
      made.dss_last = SOME (dsp_wire e (7::offer))` by
    (qspecl_then [`HD st.cs_history`,`chosen`,`current`,`p`,`vs`,`start`,`cuts`,`offer`,`e`]
       mp_tac (Q.GENL [`live`,`chosen`,`current`,`p`,`vs`,`start`,`cuts`,`offer`,`e`]
         dss_issued_exact) >> simp[]) >>
  qexists_tac `made` >> simp[] >>
  simp[csc_compile_exact,cs_eval_def,cs_step_def,cs_branch_def,cs_condition_def,
       cs_at_def,dss_read_def,dsp_wire_def,Abbr`offer`,df_offer_def,LET_THM,
       openImageTheory.oi_fetch_def,dss_clock_field] >> rw[]
QED

(* The remaining rows point to the next physical attempt, including an
   unanchored reply. Replay each committed source operation using its
   chosen origin, the then-current dispatch stamp, and that cut's facts. *)
Theorem dss_compiled_checkpoint:
  csw_drive dss_read (dss_act vs start cuts) (csc_compile p) st =
      (status,finish,left) ==>
  cs_eval dss_read (dss_act vs start cuts) p st = (status,finish) /\
  cs_exec dss_read (dss_act vs start cuts) (cs_compile p) st = (status,finish) /\
  (?tape. finish.cs_path = REVERSE tape ++ st.cs_path /\
    csa_validate dss_read (dss_admits vs start cuts) (csc_compile p) st.cs_history tape =
      SOME (left,finish.cs_history))
Proof
  strip_tac >>
  qspecl_then [`dss_read`,`dss_act vs start cuts`,`p`,`st`] mp_tac
    (Q.GENL [`rd`,`act`,`p`,`st`] csw_compile_exact) >>
  simp[csw_view_def] >> strip_tac >>
  qspecl_then [`dss_read`,`dss_act vs start cuts`,`LENGTH (csc_compile p)`,
    `csc_compile p`,`st`,`status`,`finish`,`left`] mp_tac
    (Q.GENL [`rd`,`act`] csa_authentic_checkpoint) >>
  simp[dss_admits_exact] >> CONV_TAC (DEPTH_CONV ETA_CONV) >> metis_tac[]
QED
