Theory interactionResidentProtocolAdequacy
Ancestors interactionResidentInstallAdequacy interactionResidentContinuation
          interactionResidentAdequacy interactionResidentReplayWire
          interactionResidentProtocolCodec interactionResidentProtocol
          interactionResidentInstall interactionResidentStack interactionResidentSourceJournal
          interactionResidentCodec interactionResidentWords interactionResident
          list option pair pred_set alist

(* This includes the two cut coordinates. A proposal with a short header,
   bad framing, an invalid machine or a nonexistent initial cut has no verdict. *)
Definition irap_decodes_def:
  irap_decodes words pc w c pub rel <=>
    words = pc::w::(iwr_code c ++ (rrpc_put pub ++ rrpc_put_cert rel)) /\
    rrpc_valid pub /\ rr_valid c /\ pc < LENGTH c /\ w < LENGTH pub
End

Theorem irap_native_verdict:
  ira_call (7::words) (tag::out) <=>
    ?pc w c pub rel. irap_decodes words pc w c pub rel /\
      tag = (if rrp_cert c pub rel pc w then 1 else 0) /\ out = []
Proof
  Cases_on `words` >- simp[ira_call_exact,rrx_base,irap_decodes_def] >>
  Cases_on `t` >- simp[ira_call_exact,rrx_base,irap_decodes_def] >>
  simp[ira_call_exact,rrx_cert_exact,irap_decodes_def] >> metis_tac[]
QED

Theorem irap_native_malformed:
  ira_call (7::words) [] <=> ~?pc w c pub rel. irap_decodes words pc w c pub rel
Proof
  Cases_on `words` >- simp[ira_call_exact,rrx_base,irap_decodes_def] >>
  Cases_on `t` >- simp[ira_call_exact,rrx_base,irap_decodes_def] >>
  simp[ira_call_exact,rrx_cert_malformed,irap_decodes_def] >> metis_tac[]
QED

Triviality irap_verdict_tags:
  (!p. (0n = (if p then 1 else 0)) <=> ~p) /\
  (!p. (1n = (if p then 1 else 0)) <=> p)
Proof conj_tac >> Cases >> simp[]
QED

Theorem irap_native_refusal:
  ira_call (7::words) [0] <=>
    ?pc w c pub rel. irap_decodes words pc w c pub rel /\ ~rrp_cert c pub rel pc w
Proof simp[irap_native_verdict,irap_verdict_tags]
QED

Theorem irap_native_accepts:
  ira_call (7::words) [1] <=>
    ?pc w c pub rel. irap_decodes words pc w c pub rel /\ rrp_cert c pub rel pc w
Proof simp[irap_native_verdict,irap_verdict_tags]
QED

Definition irap_check_def:
  irap_check c pc pub w rel <=>
    ira_call (7::pc::w::(iwr_code c ++ (rrpc_put pub ++ rrpc_put_cert rel))) [1]
End

Triviality irap_cert_bounds:
  rrp_cert c pub rel pc w ==> pc < LENGTH c /\ w < LENGTH pub
Proof
  strip_tac >>
  `rrp_check c pub rel (pc,w)` by metis_tac[rrp_cert_def,EVERY_MEM] >>
  Cases_on `oEL pc c` >> Cases_on `oEL w pub` >>
  gvs[rrp_check_def,rrp_select_def,oEL_EQ_EL]
QED

Theorem irap_check_exact:
  rrpc_valid pub ==>
  (irap_check c pc pub w rel <=> rr_valid c /\ rrp_cert c pub rel pc w)
Proof
  strip_tac >> pure_rewrite_tac[irap_check_def,ira_call_exact] >>
  qpat_assum `rrpc_valid pub` (fn th => pure_rewrite_tac[MATCH_MP rrx_cert_round th]) >>
  simp[rrx_cert_result_def] >>
  rpt IF_CASES_TAC >> simp[] >> metis_tac[irap_cert_bounds]
QED

(* Re-submit the exact same table and relation at any related cut. *)
Theorem irap_native_reroot:
  rrpc_valid pub /\ MEM (q,v) rel /\
  ira_call (7::pc::w::(iwr_code c ++ (rrpc_put pub ++ rrpc_put_cert rel))) [1] ==>
  ira_call (7::q::v::(iwr_code c ++ (rrpc_put pub ++ rrpc_put_cert rel))) [1]
Proof
  pure_rewrite_tac[GSYM irap_check_def] >> metis_tac[irap_check_exact,rrp_cert_def]
QED

Triviality rrpc_public_sized:
  rrpc_valid pub ==> EVERY (EVERY rrpc_sized) pub
Proof simp[rrpc_valid_def,rrpc_good_def,EVERY_MEM,FORALL_PROD] >> metis_tac[]
QED

Theorem rrpc_valid_ports:
  rrpc_valid pub ==> rrp_ports_sized pub
Proof
  disch_then (assume_tac o MATCH_MP rrpc_public_sized) >>
  pure_rewrite_tac[rrp_ports_sized_def] >>
  rpt gen_tac >> Cases_on `oEL w pub` >> simp[rrp_select_def] >>
  strip_tac >>
  `MEM x pub` by (
      qpat_x_assum `oEL w pub = SOME x` (strip_assume_tac o REWRITE_RULE [oEL_EQ_EL]) >>
      gvs[EL_MEM]) >>
  `MEM (port,ws) x` by (imp_res_tac ALOOKUP_MEM) >>
  qpat_x_assum `EVERY _ pub` (qspec_then `x` mp_tac o REWRITE_RULE [EVERY_MEM]) >>
  asm_rewrite_tac[] >>
  disch_then (qspec_then `(port,ws)` mp_tac o REWRITE_RULE [EVERY_MEM]) >>
  simp[rrpc_sized_def]
QED

Theorem irap_native_all_tapes:
  rrpc_valid pub /\ rr_valid c ==>
  (irap_check c pc pub w rel <=> MEM (pc,w) rel /\
     !future q v. MEM (q,v) rel ==>
       OPTREL (rrp_results c pub rel)
          (rrj_trace (rr_advance c) q future)
          (rrp_public_trace pub v (rrp_record c q future)))
Proof metis_tac[irap_check_exact,rrpc_valid_ports,rrp_certificate_iff_all_tapes]
QED

(* Empty observations see the displayed offer. A singleton sees refusal or
   the pair reached by a complete message, including its payload arity. *)
Triviality irap_short_tapes:
  rrp_agrees c pub rel <=>
    !q v tape. MEM (q,v) rel /\ (tape = [] \/ ?m. tape = [m]) ==>
      OPTREL (rrp_results c pub rel)
        (rrj_trace (rr_advance c) q tape) (rrp_public_trace pub v (rrp_record c q tape))
Proof
  eq_tac >- metis_tac[rrp_agrees_trace] >>
  strip_tac >> simp[rrp_agrees_def] >> rpt strip_tac >>
  `?port. rr_offer c pc = SOME port /\ rrp_exposes pub w port` by
    (qpat_x_assum `!q v tape. _` (qspecl_then [`pc`,`w`,`[]`] mp_tac) >>
     simp[rrj_trace_def,rrp_record_def,rrp_public_trace_def,rrp_results_def]) >>
  qexists_tac `port` >> simp[] >> gen_tac >>
  qpat_x_assum `!q v tape. _` (qspecl_then [`pc`,`w`,`[msg]`] mp_tac) >>
  Cases_on `rr_advance c pc msg` >> Cases_on `rrp_next pub w port msg` >>
  simp[rrj_trace_def,rrp_record_def,rrp_public_trace_def,rrp_results_def]
QED

(* A proposed relation can include unreachable pairs. The diagnostic belongs
   to one of its submitted rows and may start away from the requested root. *)
Theorem irap_native_refusal_short:
  rrpc_valid pub /\ rr_valid c /\ pc < LENGTH c /\ w < LENGTH pub ==>
  (ira_call (7::pc::w::(iwr_code c ++ (rrpc_put pub ++ rrpc_put_cert rel))) [0] <=>
   ~MEM (pc,w) rel \/ ?q v tape.
      MEM (q,v) rel /\ (tape = [] \/ ?m. tape = [m]) /\
      ~OPTREL (rrp_results c pub rel)
        (rrj_trace (rr_advance c) q tape) (rrp_public_trace pub v (rrp_record c q tape)))
Proof
  strip_tac >> pure_rewrite_tac[ira_call_exact] >>
  qpat_assum `rrpc_valid pub` (fn th => pure_rewrite_tac[MATCH_MP rrx_cert_round th]) >>
  asm_simp_tac (srw_ss()) [rrx_cert_result_def] >> IF_CASES_TAC >> simp[] >>
  metis_tac[rrpc_valid_ports,rrp_cert_iff_agrees,irap_short_tapes]
QED

Triviality irap_install_valid:
  !ws c flat. rr_install c ws = SOME flat ==> rr_valid flat
Proof Induct >> simp[rr_install_def] >> rw[] >> gvs[AllCaseEqs()] >> metis_tac[]
QED

(* The grant names the donor, while the protocol proof is rechecked at the
   receiver's supplied world and the private PC returned by readmission. *)
Theorem irap_commit_native_iff:
  rrpc_valid pub ==>
  (rrp_gate pub w rel (rri_decide current target contract grant (c,ws,e,past,pc,port,declared)) =
      (RRICommitted,SOME ((c,ws,e,past,pc,port,declared),flat,pc)) <=>
   current = target /\ ?allowed.
     grant = SOME (RRIAllow (current,(c,ws,e,past,pc,port,declared)) allowed) /\
     set declared = rri_menu flat /\ set declared SUBSET contract /\
     irac_install c ws e flat (rrc_entry e ws) /\
     irac_readmit flat (rrc_entry e ws) allowed past pc /\
     ira_call (2::pc::iwr_code flat) (1::iwr_port port) /\
     irap_check flat pc pub w rel)
Proof
  strip_tac >> simp[rrp_gate_success,irri_commit_native_exact,irap_check_exact] >>
  metis_tac[irac_install_exact,irap_install_valid]
QED

(* Replay the past on the source stack. Its packed issuing controls and full
   messages are exactly the actions that need authority. At the resulting
   cut all proposed pairs must support every future tape in the public graph. *)
Theorem irap_commit_source_iff:
  rrpc_valid pub ==>
  (rrp_gate pub w rel (rri_decide current target contract grant (c,ws,e,past,pc,port,declared)) =
      (RRICommitted,SOME ((c,ws,e,past,pc,port,declared),flat,pc)) <=>
   current = target /\ (?allowed s rows.
     grant = SOME (RRIAllow (current,(c,ws,e,past,pc,port,declared)) allowed) /\
     set declared = rri_menu flat /\ set declared SUBSET contract /\
     irac_install c ws e flat (rrc_entry e ws) /\
     rrj_trace (irs_send c ws) (irac_initial e ws) past = SOME (s,rows) /\
     irs_fits (LENGTH c) ws s /\ irs_address ws s = pc /\ irs_unpack ws pc = s /\
     set (rrj_pack (irs_address ws) rows) SUBSET set allowed /\
     ira_call (2::pc::iwr_code flat) (1::iwr_port port)) /\
   MEM (pc,w) rel /\ !future q v. MEM (q,v) rel ==>
     OPTREL (rrp_results flat pub rel)
        (rrj_trace (rr_advance flat) q future)
        (rrp_public_trace pub v (rrp_record flat q future)))
Proof
  strip_tac >> pure_rewrite_tac[rrp_gate_success,irri_commit_source_exact] >>
  metis_tac[irac_install_exact,irap_install_valid,rrpc_valid_ports,rrp_certificate_iff_all_tapes]
QED
(* A public observer supplies no private transition table. It checks the
   displayed offer at each cut, recognises refusals, and reads the successor
   offer carried in a successful native reply. The next experiment may use
   the complete byte transcript, including any empty replies. *)
Definition irap_words_def:
  irap_words flat pc msg = rrx_wire (3::pc::(iwr_code flat ++ iwr_msg msg))
End
Triviality irap_words_step:
  irap_words flat pc msg = rrc_step pc (flat,msg)
Proof simp[irap_words_def,GSYM ira_call_exact,ira_step]
QED

Definition irap_edge_def:
  irap_edge pub w (port,msg,out) =
    if rrp_exposes pub w port then
      case rrp_next pub w port msg of
        NONE => if out = [] then SOME w else NONE
      | SOME v => if (?q shown. out = 1n::q::iwr_port shown /\ rrp_exposes pub v shown)
                  then SOME v else NONE
    else NONE
End
Definition irap_public_def:
  irap_public pub w [] = SOME w /\
  irap_public pub w (row::rows) =
    OPTION_BIND (irap_edge pub w row) (λv. irap_public pub v rows)
End
Definition irap_journal_def:
  irap_journal flat pc seen [] = [] /\
  irap_journal flat pc seen (choose::more) =
    case rr_offer flat pc of NONE => [] | SOME port =>
      let msg = choose seen; out = irap_words flat pc msg in
      (port,msg,out)::irap_journal flat (irac_resume_pc pc out) (seen ++ [out]) more
End
Theorem irap_retry:
  rrp_exposes pub w port /\ rrp_next pub w port msg = NONE ==>
    irap_public pub w ((port,msg,[])::rows) = irap_public pub w rows
Proof simp[irap_public_def,irap_edge_def]
QED

Triviality irap_step:
  rr_valid flat /\ rrp_agrees flat pub rel /\ MEM (pc,w) rel /\
  rr_offer flat pc = SOME port ==>
  !msg. ?u. irap_edge pub w (port,msg,irap_words flat pc msg) = SOME u /\
            MEM (irac_resume_pc pc (irap_words flat pc msg),u) rel
Proof
  strip_tac >> gen_tac >>
  `rrp_exposes pub w port /\ OPTREL (λa b. MEM (a,b) rel)
      (rr_advance flat pc msg) (rrp_next pub w port msg)`
      by metis_tac[rrp_agrees_def,SOME_11] >>
  Cases_on `rr_advance flat pc msg` >> Cases_on `rrp_next pub w port msg` >>
  gvs[irap_edge_def,irap_words_step,rrc_step_def,irac_resume_pc_def] >>
  rename1 `MEM (dest,world) rel` >>
  `?shown. rr_offer flat dest = SOME shown /\ rrp_exposes pub world shown`
    by metis_tac[rrp_agrees_def] >>
  simp[] >> metis_tac[]
QED

Theorem irap_agrees_native_future:
  !choices pc w seen. rr_valid flat /\ rrp_agrees flat pub rel /\ MEM (pc,w) rel ==>
    ?world port. LENGTH (irap_journal flat pc seen choices) = LENGTH choices /\
      FST (irac_native_future flat pc seen choices) =
        seen ++ MAP (λ(p,m,out). out) (irap_journal flat pc seen choices) /\
      irap_public pub w (irap_journal flat pc seen choices) = SOME world /\
      MEM (SND (irac_native_future flat pc seen choices),world) rel /\
      rr_offer flat (SND (irac_native_future flat pc seen choices)) = SOME port /\
      rrp_exposes pub world port
Proof
  Induct
  >- (simp[irap_journal_def,irac_native_future_def,irap_public_def] >>
      metis_tac[rrp_agrees_def]) >>
  rpt strip_tac >>
  `?shown. rr_offer flat pc = SOME shown` by metis_tac[rrp_agrees_def] >>
  drule_all irap_step >> disch_then (qspec_then `h seen` strip_assume_tac) >>
  first_x_assum (qspecl_then
     [`irac_resume_pc pc (irap_words flat pc (h seen))`,`u`,`seen ++ [irap_words flat pc (h seen)]`]
     mp_tac) >>
  simp[irap_journal_def,irac_native_future_def,GSYM irap_words_def,irap_public_def,APPEND_ASSOC]
QED
Theorem irap_cert_native_future:
  rr_valid flat /\ rrp_cert flat pub rel pc w ==>
    !choices seen. ?world port.
      LENGTH (irap_journal flat pc seen choices) = LENGTH choices /\
      FST (irac_native_future flat pc seen choices) =
        seen ++ MAP (λ(p,m,out). out) (irap_journal flat pc seen choices) /\
      irap_public pub w (irap_journal flat pc seen choices) = SOME world /\
      MEM (SND (irac_native_future flat pc seen choices),world) rel /\
      rr_offer flat (SND (irac_native_future flat pc seen choices)) = SOME port /\
      rrp_exposes pub world port
Proof metis_tac[rrp_cert_sound,rrp_cert_def,irap_agrees_native_future]
QED

(* Both coordinates can be recovered after every finite adaptive experiment.
   Offer changes, refused messages and byte-dependent retries all preserve
   the original witness, which the resident checks again at the final cut. *)
Theorem irap_resubmit_after_experiment:
  rrpc_valid pub /\ irap_check flat pc pub w rel ==>
  !choices seen. ?v port.
    LENGTH (irap_journal flat pc seen choices) = LENGTH choices /\
    FST (irac_native_future flat pc seen choices) =
      seen ++ MAP (λ(p,m,out). out) (irap_journal flat pc seen choices) /\
    irap_public pub w (irap_journal flat pc seen choices) = SOME v /\
    rr_offer flat (SND (irac_native_future flat pc seen choices)) = SOME port /\
    rrp_exposes pub v port /\
    irap_check flat (SND (irac_native_future flat pc seen choices)) pub v rel
Proof
  strip_tac >>
  `rr_valid flat /\ rrp_cert flat pub rel pc w` by metis_tac[irap_check_exact] >>
  drule_all irap_cert_native_future >> rpt strip_tac >>
  pop_assum (qspecl_then [`choices`,`seen`] strip_assume_tac) >>
  qexistsl_tac [`world`,`port`] >> simp[] >>
  metis_tac[irap_check_exact,rrp_cert_def]
QED

Theorem irap_installed_experiments:
  rrpc_valid pub /\
  rrp_gate pub w rel (rri_decide current target contract grant (c,ws,e,past,pc,port,declared)) =
    (RRICommitted,SOME ((c,ws,e,past,pc,port,declared),flat,pc)) ==>
  !choices seen replies t.
    irac_source_future (irs_offer c ws) (irs_send c ws) (irs_address ws)
      (irs_unpack ws pc) seen choices = (replies,t) ==>
    ?v displayed.
      irac_native_future flat pc seen choices = (replies,irs_address ws t) /\
      irap_public pub w (irap_journal flat pc seen choices) = SOME v /\
      rr_offer flat (irs_address ws t) = SOME displayed /\ rrp_exposes pub v displayed /\
      irap_check flat (irs_address ws t) pub v rel
Proof
  rpt strip_tac >>
  `rri_decide current target contract grant (c,ws,e,past,pc,port,declared) =
      (RRICommitted,SOME ((c,ws,e,past,pc,port,declared),flat,pc))`
    by metis_tac[rrp_gate_success] >>
  `irap_check flat pc pub w rel` by metis_tac[irap_commit_native_iff] >>
  drule irri_commit_experiments >> disch_then (qspecl_then [`choices`,`seen`] mp_tac) >>
  simp[] >> strip_tac >>
  drule_all irap_resubmit_after_experiment >>
  disch_then (qspecl_then [`choices`,`seen`] strip_assume_tac) >>
  gvs[] >> metis_tac[]
QED

(* A cut through one particular adaptive run, with the same experiment
   prefix, the exact bytes at the cut and the original pending suffix. *)
Theorem irap_future_append:
  !bef pc seen aft. irac_native_future flat pc seen (bef ++ aft) =
    irac_native_future flat (SND (irac_native_future flat pc seen bef))
      (FST (irac_native_future flat pc seen bef)) aft
Proof Induct >> simp[irac_native_future_def]
QED

Triviality irap_journal_append:
  !bef pc w seen. rr_valid flat /\ rrp_agrees flat pub rel /\ MEM (pc,w) rel ==>
    !aft. irap_journal flat pc seen (bef ++ aft) = irap_journal flat pc seen bef ++
      irap_journal flat (SND (irac_native_future flat pc seen bef))
        (FST (irac_native_future flat pc seen bef)) aft
Proof
  Induct >- simp[irap_journal_def,irac_native_future_def] >> rpt strip_tac >>
  `?shown. rr_offer flat pc = SOME shown` by metis_tac[rrp_agrees_def] >>
  drule_all irap_step >> disch_then (qspec_then `h seen` strip_assume_tac) >>
  first_x_assum (qspecl_then
    [`irac_resume_pc pc (irap_words flat pc (h seen))`,`u`,`seen ++ [irap_words flat pc (h seen)]`]
    mp_tac) >>
  simp[irap_journal_def,irac_native_future_def,GSYM irap_words_def]
QED

Theorem irap_native_at_cut:
  rr_valid flat /\ rrp_cert flat pub rel pc w ==> !bef aft seen. ?world port.
    irap_public pub w (TAKE (LENGTH bef) (irap_journal flat pc seen (bef ++ aft))) = SOME world /\
    FST (irac_native_future flat pc seen bef) = seen ++ MAP (λ(p,m,out). out)
      (TAKE (LENGTH bef) (irap_journal flat pc seen (bef ++ aft))) /\
    MEM (SND (irac_native_future flat pc seen bef),world) rel /\
    rr_offer flat (SND (irac_native_future flat pc seen bef)) = SOME port /\
    rrp_exposes pub world port
Proof
  strip_tac >> rpt gen_tac >>
  `rrp_agrees flat pub rel /\ MEM (pc,w) rel` by metis_tac[rrp_cert_sound,rrp_cert_def] >>
  drule_all irap_cert_native_future >> disch_then (qspecl_then [`bef`,`seen`] strip_assume_tac) >>
  `irap_journal flat pc seen (bef ++ aft) = irap_journal flat pc seen bef ++
     irap_journal flat (SND (irac_native_future flat pc seen bef))
       (FST (irac_native_future flat pc seen bef)) aft` by metis_tac[irap_journal_append] >>
  `TAKE (LENGTH bef) (irap_journal flat pc seen (bef ++ aft)) = irap_journal flat pc seen bef`
    by metis_tac[TAKE_APPEND1,arithmeticTheory.LESS_EQ_REFL,TAKE_LENGTH_ID] >>
  metis_tac[]
QED
