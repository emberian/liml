Theory interactionResidentDelivery
Ancestors interactionResidentReplay interactionResident interactionNet list pred_set pair option

(* This callback emits a journal row precisely when a routed payload
   advances the resident. Route denial leaves the whole board untouched.
   Acknowledgement alone updates the watermark and leaves the resident
   and its transcript untouched. *)
Definition rrt_callback_def:
  rrt_callback code (board,pc) (IResponse route cursor payload) =
    case payload of NONE => ((board,pc),[]) | SOME msg =>
    case rr_advance code pc msg of NONE => ((board,pc),[]) | SOME u => ((board,u),[msg])
End

Theorem rrt_routed_result:
  let route = IRoute p s k epoch birth; envelope = IResponse route cursor (SOME msg);
      nextboard = ideliver grant board envelope;
      choice = iplan (ibound (s,k) (board (s,k))) route (grant route) (board (s,k)).icursor cursor
                (event route \/ (board (s,k)).ivalue <> SOME msg) in
  iroute_one event grant (rrt_callback code) (board,pc) envelope =
    if choice = 0 then ((board,pc),[]) else
    if choice = 1 then ((nextboard,pc),[]) else
    case rr_advance code pc msg of NONE => ((nextboard,pc),[]) | SOME u => ((nextboard,u),[msg])
Proof
  simp[LET_THM,SIMP_RULE (srw_ss()) [LET_THM,iorigin_def] iroute_one_by_plan,rrt_callback_def]
QED

Theorem rrt_receive_journal:
  let r = IRoute provider sink slot epoch origin; cell = board (sink,slot);
      packet = IResponse r cursor (SOME msg) in
    (SND (iroute_one event grant (rrt_callback code) (board,pc) packet) = [msg] <=>
     ibound (sink,slot) cell = SOME r /\ grant r /\
     (case cell.icursor of NONE => T | SOME prior => prior < cursor) /\
     (event r \/ cell.ivalue <> SOME msg) /\ IS_SOME (rr_advance code pc msg))
Proof
  simp[LET_THM,SIMP_RULE (srw_ss()) [LET_THM] rrt_routed_result,iplan_def] >>
  BasicProvers.every_case_tac >> gvs[] >> metis_tac[]
QED

Theorem rrt_done_chunks:
  rrt_scan code allow off entry (pre ++ rest) = RRTDone dest <=>
  ?mid. rrt_scan code allow off entry pre = RRTDone mid /\
        rrt_scan code allow (off + LENGTH pre) mid rest = RRTDone dest
Proof simp[rrt_scan_def,rrt_chunks] >> BasicProvers.TOP_CASE_TAC >> simp[]
QED

(* On a re-audit, every old message and its origin control survive exactly
   when the new recipient approves the realized path. After that test only
   the future touches the residual control. *)
Theorem rrt_audit_then:
  rrt_audit code entry old pre = RRTDone mid /\
  rrt_path (rrt_fits code) (rr_advance code) entry pre = SOME(mid,used) ==>
  (rrt_audit code entry fresh (pre ++ rest) = RRTDone dest <=>
   set used SUBSET set fresh /\
   rrt_scan code (λpc msg. MEM (pc,msg) fresh) (LENGTH pre) mid rest = RRTDone dest)
Proof
  strip_tac >>
  `rr_valid code /\ entry < LENGTH code` by metis_tac[rrt_audit_exact] >>
  `!u. (rrt_scan code (λpc msg. MEM (pc,msg) fresh) 0 entry pre = RRTDone u <=>
        u = mid /\ set used SUBSET set fresh)` by
    (simp[rrt_scan_def,rrt_accept,EVERY_MEM,SUBSET_DEF,FORALL_PROD] >> metis_tac[]) >>
  simp[rrt_audit_def,rrt_start_def,rrt_done_chunks] >> metis_tac[]
QED

Triviality rrt_advance_fits:
  rr_advance code pc m = SOME q ==> rrt_fits code pc m
Proof
  Cases_on `m` >> simp[rr_advance_def,rr_offer_def,rrt_fits_def] >>
  Cases_on `oEL pc code` >> simp[] >> Cases_on `x` >> simp[rr_reply_def] >>
  rw[] >> gvs[]
QED

Triviality rrt_route_segment:
  iroute_one event grant (rrt_callback code) (board,pc) envelope = ((other,q),out) ==>
  rrt_scan code (λpc m. T) offset pc out = RRTDone q
Proof
  Cases_on `envelope` >> Cases_on `i` >>
  simp[SIMP_RULE (srw_ss()) [LET_THM,iorigin_def] iroute_one_by_plan,rrt_callback_def] >>
  BasicProvers.every_case_tac >> gvs[rrt_scan_def,rrt_drive_def,rrt_check_def] >>
  rpt strip_tac >> gvs[rrt_drive_def,rrt_check_def] >>
  imp_res_tac rrt_advance_fits >> simp[]
QED

(* Accepted resident messages form an append-only transcript. The board
   may be rebound or disconnected between deliveries and each envelope
   uses its own current grant. No stale, denied or redundant signal is
   inserted into the resident's accepted history. *)
Definition rrt_record_def:
  rrt_record code event (board,pc,tape) (grant,IBind k at peer) =
    (irewire k at peer board,pc,tape) /\
  rrt_record code event (board,pc,tape) (grant,IMail envelope) =
    let ((other,next),logged) = iroute_one event grant (rrt_callback code) (board,pc) envelope
    in (other,next,tape ++ logged)
End

Theorem rrt_record_preserves:
  rrt_replay code entry tape = RRTDone pc /\
  rrt_record code event (board,pc,tape) opn = (other,q,t) ==>
  rrt_replay code entry t = RRTDone q
Proof
  Cases_on `opn` >> Cases_on `r` >> simp[rrt_record_def] >> strip_tac >> gvs[] >>
  Cases_on `iroute_one event q' (rrt_callback code) (board,pc) i` >> fs[] >>
  PairCases_on `q''` >> gvs[rrt_replay_def] >>
  metis_tac[rrt_route_segment,rrt_prefix_then_future]
QED

Theorem rrt_network_audit:
  !ops board pc tape other q t.
    rrt_replay code entry tape = RRTDone pc /\
    FOLDL (rrt_record code event) (board,pc,tape) ops = (other,q,t) ==>
    rrt_replay code entry t = RRTDone q
Proof
  Induct >> simp[] >> rpt strip_tac >> gvs[] >>
  Cases_on `rrt_record code event (board,pc,tape) h` >> PairCases_on `r` >>
  metis_tac[rrt_record_preserves]
QED

(* Both forks subsequently display the same complete signal port, including
   ordered tags and arities. The issuing control and the actual payload are
   independently significant to a custodian reopening that branch. *)
Theorem rrt_forked_signal:
  let fork = RRPort 10 T [(0,0);(1,0)];
      signal = RRPort 12 F [(5,1)];
      enter = λx. RRMsg fork x [];
      body = λx. RRMsg signal 5 [x];
      code = [RRNode 10 T [(0,0,1);(1,0,2)]; RRNode 12 F [(5,1,3)];
              RRNode 12 F [(5,1,4)]; RRNode 30 T []; RRNode 40 F []];
      allow = [(0,enter 0);(0,enter 1);(1,body w)] in
    rr_offer code 1 = SOME signal /\ rr_offer code 2 = SOME signal /\
    rrt_replay code 0 [enter 0;body u] = RRTDone 3 /\
    rrt_replay code 0 [enter 1;body u] = RRTDone 4 /\
    rrt_audit code 0 allow [enter 0;body u] =
      (if u = w then RRTDone 3 else RRTStop 1 1 RRTPermission) /\
    rrt_audit code 0 allow [enter 1;body w] = RRTStop 1 2 RRTPermission /\
    rrt_audit code 0 ((2,body w)::allow) [enter 1;body w] = RRTDone 4
Proof Cases_on `u = w` >> EVAL_TAC >> gvs[]
QED
