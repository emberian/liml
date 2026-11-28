Theory interactionResidentInstall
Ancestors interactionResidentCodec interactionResidentReplay interactionResidentSourceJournal
          interactionResidentStack interactionResidentMount interactionResidentLaws
          interactionResident endpointCustody list option pair arithmetic pred_set

(* A route/cursor is the specific delivery. The active ticket and generation
   name the exact target that may be replaced, even on forks of the same slot. *)
Datatype:
  rri_scope = RRIScope 'w 's num 't 'r num
End
Datatype:
  rri_grant = RRIDeny | RRIAllow 'g ((num # rr_msg) list)
End
Datatype:
  rri_status = RRIStale | RRIAwait | RRIDenied | RRIImage | RRIContract
             | RRIStopped num num rrt_fault | RRIPin | RRICommitted
End

Definition rri_menu_def:
  rri_menu flat = set (MAP rr_signature flat)
End

(* Only the success constructor supplies a new active payload. The payload
   carries the donor source and journal, as well as the compiled continuation.
   The receiving site supplies the whitelist. A missing grant cannot install,
   even for an empty journal. *)
Definition rri_admit_def:
  rri_admit contract allowed (code,wires,entry,tape,claimed,head,declared) =
    if entry < LENGTH code then
      case rr_install code wires of NONE => (RRIImage,NONE) | SOME flat =>
      if ~(set declared = rri_menu flat /\ set declared SUBSET contract) then (RRIContract,NONE) else
      case rrt_audit flat (rrc_entry entry wires) allowed tape of
        RRTStop n pc why => (RRIStopped n pc why,NONE)
      | RRTDone pc =>
        if pc = claimed /\ rr_offer flat pc = SOME head then
          (RRICommitted,SOME ((code,wires,entry,tape,claimed,head,declared),flat,pc))
        else (RRIPin,NONE)
    else (RRIImage,NONE)
End

Definition rri_decide_def:
  rri_decide current target contract grant shipment =
    if current <> target then (RRIStale,NONE) else
    case grant of NONE => (RRIAwait,NONE)
    | SOME RRIDeny => (RRIDenied,NONE)
    | SOME (RRIAllow key allowed) =>
      if key = (current,shipment) then rri_admit contract allowed shipment
      else (RRIDenied,NONE)
End

Definition rri_commit_def:
  rri_commit old (status,replacement) =
    case replacement of NONE => old | SOME active => active
End

Theorem rri_admit_exact:
  rri_admit contract allowed (c,ws,e,tape,pc,port,declared) = (RRICommitted,SOME result) <=>
    ?flat. e < LENGTH c /\ rr_install c ws = SOME flat /\ set declared = rri_menu flat /\ set declared SUBSET contract /\
      rrt_audit flat (rrc_entry e ws) allowed tape = RRTDone pc /\ rr_offer flat pc = SOME port /\
      result = ((c,ws,e,tape,pc,port,declared),flat,pc)
Proof
  simp[rri_admit_def] >> BasicProvers.every_case_tac >> gvs[] >> metis_tac[]
QED

Theorem rri_commit_exact:
  rri_decide current target contract grant (c,ws,e,tape,pc,port,declared) = (RRICommitted,SOME result) <=>
    current = target /\ ?allowed flat.
      grant = SOME (RRIAllow (current,(c,ws,e,tape,pc,port,declared)) allowed) /\
      e < LENGTH c /\ rr_install c ws = SOME flat /\ set declared = rri_menu flat /\ set declared SUBSET contract /\
      rrt_audit flat (rrc_entry e ws) allowed tape = RRTDone pc /\ rr_offer flat pc = SOME port /\
      result = ((c,ws,e,tape,pc,port,declared),flat,pc)
Proof
  simp[rri_decide_def] >> BasicProvers.every_case_tac >> gvs[rri_admit_exact] >> metis_tac[]
QED

Theorem rri_noncommit_keeps_old:
  !current target contract grant shipment st replacement.
    rri_decide current target contract grant shipment = (st,replacement) /\ st <> RRICommitted ==>
    replacement = NONE /\ rri_commit old (st,replacement) = old
Proof
  rpt gen_tac >> PairCases_on `shipment` >>
  simp[rri_decide_def,rri_admit_def,rri_commit_def] >>
  BasicProvers.every_case_tac >> gvs[rri_admit_def,rri_commit_def]
QED

Theorem rri_grant_boundary:
  (current <> target ==> rri_decide current target contract grant shipment = (RRIStale,NONE)) /\
  rri_decide target target contract NONE shipment = (RRIAwait,NONE) /\
  rri_decide target target contract (SOME RRIDeny) shipment = (RRIDenied,NONE) /\
  (key <> (target,shipment) ==>
    rri_decide target target contract (SOME (RRIAllow key rows)) shipment = (RRIDenied,NONE))
Proof simp[rri_decide_def]
QED

Theorem rri_whole_interface:
  rri_menu flat SUBSET contract <=> !pc. pc < LENGTH flat ==> rr_signature (EL pc flat) IN contract
Proof simp[rri_menu_def,SUBSET_DEF,MEM_MAP,MEM_EL] >> metis_tac[]
QED

(* A deferred request may be retried against the same occupied slot. Even
   with a matching old grant it cannot cross a fork or advance of that slot. *)
Theorem rri_retry_scope:
  (w <> w' \/ slot <> slot' \/ generation <> generation' \/ ticket <> ticket' \/
   route <> route' \/ cursor <> cursor') ==>
  rri_decide (RRIScope w slot generation ticket route cursor)
    (RRIScope w' slot' generation' ticket' route' cursor') contract grant shipment =
  (RRIStale,NONE)
Proof simp[rri_decide_def] >> metis_tac[]
QED

(* Keep the caller's exact failure offset, control and reason after all
   checks preceding replay succeed. Only the selected row is at issue. *)
Theorem rri_first_stop:
  e < LENGTH c /\ rr_install c ws = SOME flat /\ rr_valid flat /\ rrc_entry e ws < LENGTH flat /\
  set declared = rri_menu flat /\ set declared SUBSET contract ==>
  (rri_admit contract allowed (c,ws,e,tape,claimed,port,declared) = (RRIStopped n pc why,NONE) <=>
    ?pre msg tail. tape = pre ++ msg::tail /\ n = LENGTH pre /\
      rrt_scan flat (λq m. MEM (q,m) allowed) 0 (rrc_entry e ws) pre = RRTDone pc /\
      rrt_check (rrt_fits flat) (rr_advance flat) (λq m. MEM (q,m) allowed) pc msg = INL why)
Proof
  strip_tac >>
  `(rrt_audit flat (rrc_entry e ws) allowed tape = RRTStop n pc why) <=>
    ?pre msg tail. tape = pre ++ msg::tail /\ n = LENGTH pre /\
      rrt_scan flat (λq m. MEM (q,m) allowed) 0 (rrc_entry e ws) pre = RRTDone pc /\
      rrt_check (rrt_fits flat) (rr_advance flat) (λq m. MEM (q,m) allowed) pc msg = INL why`
    by simp[rrt_audit_def,rrt_start_def,rrt_scan_first_stop] >>
  pop_assum (SUBST1_TAC o SYM) >>
  simp[rri_admit_def] >> BasicProvers.every_case_tac >> gvs[]
QED

(* A custodian may bind each permitted (issuing control,whole message) row
   to an endpoint epoch. Unrelated endpoint turns do not invalidate a row.
   The independent permitted list is still necessary when epochs coincide. *)
Definition rri_custody_rows_def:
  rri_custody_rows endpoint before now allowed =
    FILTER (λrow. ec_stamp now (endpoint row) = ec_stamp before (endpoint row)) allowed
End

Theorem rri_custody_replay:
  ec_run live delta turns before = SOME now /\ rr_valid flat /\ start < LENGTH flat /\
  rrt_path (rrt_fits flat) (rr_advance flat) start tape = SOME (pc,used) ==>
  (rrt_audit flat start (rri_custody_rows endpoint before now allowed) tape = RRTDone pc <=>
   set used SUBSET set allowed /\ DISJOINT (IMAGE endpoint (set used)) (ec_footprint turns))
Proof
  strip_tac >> simp[rrt_audit_exact,rri_custody_rows_def,SUBSET_DEF,MEM_FILTER,DISJOINT_ALT] >>
  metis_tac[ec_epoch_unchanged,IN_IMAGE]
QED
(* The old inner controls are reconstructed from the replayed flat PC.
   Only the newly attached wires open at zero. *)
Theorem rri_outer_cut_coordinates:
  rr_install c inner = SOME flat /\ pc < LENGTH flat /\
  irs_unpack inner pc = (p,ps) /\ rr_install flat outer = SOME wrapped /\
  joint = irs_address outer (pc,MAP (K 0n) outer) ==>
  rr_install c (inner ++ outer) = SOME wrapped /\
  irs_fits (LENGTH c) (inner ++ outer) (p,ps ++ MAP (K 0n) outer) /\
  irs_address (inner ++ outer) (p,ps ++ MAP (K 0n) outer) = joint /\
  irs_unpack (inner ++ outer) joint = (p,ps ++ MAP (K 0n) outer) /\
  joint < LENGTH wrapped
Proof
  strip_tac >>
  `rr_install c (inner ++ outer) = SOME wrapped` by simp[irs_install_append] >>
  `irs_fits (LENGTH c) inner (p,ps) /\ irs_address inner (p,ps) = pc` by
    metis_tac[irs_compiled_coordinates] >>
  `irs_fits (LENGTH flat) outer (pc,MAP (K 0n) outer)` by metis_tac[irs_fresh_fits] >>
  `irs_fits (LENGTH c) (inner ++ outer) (p,ps ++ MAP (K 0n) outer)` by
    (fs[irs_fits_def] >> metis_tac[LIST_REL_APPEND_suff]) >>
  `irs_address (inner ++ outer) (p,ps ++ MAP (K 0n) outer) = joint` by
    simp[irs_address_append] >>
  metis_tac[irs_recover,irs_installed,irm_implements_def]
QED

Theorem rri_outer_cut_step:
  rr_install c inner = SOME flat /\ pc < LENGTH flat /\
  irs_unpack inner pc = (p,ps) /\ rr_install flat outer = SOME wrapped /\
  joint = irs_address outer (pc,MAP (K 0n) outer) ==>
  irs_offer c (inner ++ outer) (p,ps ++ MAP (K 0n) outer) = rr_offer wrapped joint /\
  !msg. irs_send c (inner ++ outer) (p,ps ++ MAP (K 0n) outer) msg =
        OPTION_MAP (irs_unpack (inner ++ outer)) (rr_advance wrapped joint msg)
Proof
  strip_tac >> drule_all rri_outer_cut_coordinates >> strip_tac >>
  metis_tac[irs_at_address]
QED

(* Install a new wire stack on the accepted donor's *current* control.
   An interface may have repeated offers, so identify the exact replayed
   address, rather than searching for a node bearing the saved head. *)
Theorem rri_committed_envelope:
  rri_decide current target contract grant (c,inner,e,tape,pc,port,declared) =
    (RRICommitted,SOME ((c,inner,e,tape,pc,port,declared),flat,pc)) /\
  irs_unpack inner pc = (p,ps) /\ rr_install flat outer = SOME wrapped /\
  joint = irs_address outer (pc,MAP (K 0n) outer) ==>
  rr_install c (inner ++ outer) = SOME wrapped /\
  irs_fits (LENGTH c) (inner ++ outer) (p,ps ++ MAP (K 0n) outer) /\
  irs_unpack (inner ++ outer) joint = (p,ps ++ MAP (K 0n) outer) /\
  joint < LENGTH wrapped /\
  irs_offer c (inner ++ outer) (p,ps ++ MAP (K 0n) outer) = rr_offer wrapped joint /\
  !msg. irs_send c (inner ++ outer) (p,ps ++ MAP (K 0n) outer) msg =
    OPTION_MAP (irs_unpack (inner ++ outer)) (rr_advance wrapped joint msg)
Proof
  rewrite_tac[rri_commit_exact] >> strip_tac >> gvs[] >>
  `pc < LENGTH flat` by (fs[rr_offer_def,oEL_THM] >> metis_tac[]) >>
  metis_tac[rri_outer_cut_coordinates,rri_outer_cut_step]
QED

Triviality rri_install_valid:
  !ws c flat. rr_install c ws = SOME flat ==> rr_valid flat
Proof
  Induct >> simp[rr_install_def] >> rw[] >> gvs[AllCaseEqs()] >> metis_tac[]
QED

Triviality rri_sim:
  irm_implements get send good pack flat ==> rrj_sim good pack send flat
Proof rewrite_tac[irm_implements_def,rrj_sim_def] >> metis_tac[]
QED

(* After the installation boundary the log and its grant live in the new
   address space. The original log was already audited under its own grant. *)
Theorem rri_envelope_readmit:
  rr_install c inner = SOME flat /\ pc < LENGTH flat /\
  irs_unpack inner pc = (p,ps) /\ rr_install flat outer = SOME wrapped /\
  joint = irs_address outer (pc,MAP (K 0n) outer) ==>
  (rrt_audit wrapped joint outerGrant newTape = RRTDone exit <=>
   ?s rows. rrj_trace (irs_send c (inner ++ outer)) (p,ps ++ MAP (K 0n) outer) newTape =
                 SOME(s,rows) /\
     irs_fits (LENGTH c) (inner ++ outer) s /\ irs_address (inner ++ outer) s = exit /\
     irs_unpack (inner ++ outer) exit = s /\
     set (rrj_pack (irs_address (inner ++ outer)) rows) SUBSET set outerGrant)
Proof
  strip_tac >> drule_all rri_outer_cut_coordinates >> strip_tac >>
  `rr_valid wrapped` by metis_tac[rri_install_valid] >>
  qpat_x_assum `rr_install c (inner ++ outer) = SOME wrapped`
    (assume_tac o MATCH_MP rri_sim o MATCH_MP irs_installed) >>
  drule_all rrj_audit_exact >>
  disch_then (qspecl_then [`newTape`,`exit`,`outerGrant`] mp_tac) >>
  asm_simp_tac (srw_ss()) [] >> strip_tac >>
  eq_tac >> strip_tac >> fs[] >> metis_tac[irs_recover]
QED

(* The receiver checks binding and route authority again after replay,
   immediately before publishing the replacement. A callback may have
   advanced either while the worker was preparing the private resident. *)
Definition rri_publish_def:
  rri_publish bound permitted (status,replacement) =
    if status <> RRICommitted then (status,replacement)
    else if ~bound then (RRIStale,NONE)
    else if ~permitted then (RRIDenied,NONE)
    else (status,replacement)
End

Theorem rri_publish_exact:
  rri_publish bound permit (rri_decide current target contract grant shipment) =
    (RRICommitted,SOME active) <=>
  bound /\ permit /\ rri_decide current target contract grant shipment = (RRICommitted,SOME active)
Proof
  Cases_on `rri_decide current target contract grant shipment` >>
  rw[rri_publish_def] >> metis_tac[]
QED

Theorem rri_publish_still_current:
  rri_decide current target contract grant shipment = (RRICommitted,SOME prepared) ==>
  rri_commit old (rri_publish bound permit (rri_decide current target contract grant shipment)) =
    if bound /\ permit then prepared else old
Proof strip_tac >> asm_rewrite_tac[] >> Cases_on `bound` >> Cases_on `permit` >> simp[rri_publish_def,rri_commit_def]
QED
