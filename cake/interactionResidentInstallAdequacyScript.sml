Theory interactionResidentInstallAdequacy
Ancestors interactionResidentInstall interactionResidentContinuation
          interactionResidentAdequacy interactionResidentCodec interactionResidentWords
          interactionResidentParts interactionResidentReplayWire interactionResidentReplay
          interactionResidentStack interactionResidentSourceJournal
          interactionResident list option pair pred_set

Triviality irri_port_injective:
  iwr_port p = iwr_port q <=> p = q
Proof
  reverse eq_tac >- simp[] >> strip_tac >>
  `ird_port (iwr_port p) = SOME (p,[])` by metis_tac[ird_port_exact,ird_exact_def,APPEND_NIL] >>
  `ird_port (iwr_port q) = SOME (q,[])` by metis_tac[ird_port_exact,ird_exact_def,APPEND_NIL] >>
  gvs[]
QED

Triviality irri_show:
  ira_call (2::pc::iwr_code flat) (1::iwr_port port) <=>
    rr_valid flat /\ rr_offer flat pc = SOME port
Proof
  simp[ira_show,rrc_show_def] >> Cases_on `rr_valid flat` >> simp[] >>
  Cases_on `rr_offer flat pc` >> simp[irri_port_injective]
QED

Triviality irri_audit:
  irac_readmit flat start allowed tape pc <=> rrt_audit flat start allowed tape = RRTDone pc
Proof
  pure_rewrite_tac[irac_readmit_def,GSYM (CONJUNCT1 rrx_result_def),ira_audit] >> simp[]
QED

(* The host decides the scope, receiver grant, declaration and contract.
   Installation, full-message readmission and the final pinned offer are
   the results of the shipped CakeML function at opcodes 1, 6 and 2. *)
Theorem irri_commit_native_exact:
  rri_decide current target contract grant (c,ws,e,tape,pc,port,declared) =
    (RRICommitted,SOME ((c,ws,e,tape,pc,port,declared),flat,pc)) <=>
  current = target /\ ?allowed.
    grant = SOME (RRIAllow (current,(c,ws,e,tape,pc,port,declared)) allowed) /\
    set declared = rri_menu flat /\ set declared SUBSET contract /\
    irac_install c ws e flat (rrc_entry e ws) /\
    irac_readmit flat (rrc_entry e ws) allowed tape pc /\
    ira_call (2::pc::iwr_code flat) (1::iwr_port port)
Proof
  simp[rri_commit_exact,irac_install_exact,irac_initial_address,irri_audit,irri_show] >>
  metis_tac[rrt_audit_exact]
QED

(* The source controls execute independently of the compiled PC.
   Replaying the donor's complete tape reconstructs its process and
   every private wire state. Authorization names the actual origin
   control and complete payload of each transition in that execution. *)
Theorem irri_commit_source_exact:
  rri_decide current target contract grant (c,ws,e,tape,pc,port,declared) =
    (RRICommitted,SOME ((c,ws,e,tape,pc,port,declared),flat,pc)) <=>
  current = target /\ ?allowed s rows.
    grant = SOME (RRIAllow (current,(c,ws,e,tape,pc,port,declared)) allowed) /\
    set declared = rri_menu flat /\ set declared SUBSET contract /\
    irac_install c ws e flat (rrc_entry e ws) /\
    rrj_trace (irs_send c ws) (irac_initial e ws) tape = SOME (s,rows) /\
    irs_fits (LENGTH c) ws s /\ irs_address ws s = pc /\ irs_unpack ws pc = s /\
    set (rrj_pack (irs_address ws) rows) SUBSET set allowed /\
    ira_call (2::pc::iwr_code flat) (1::iwr_port port)
Proof
  pure_rewrite_tac[irri_commit_native_exact] >> metis_tac[irac_readmit_source]
QED

Theorem irri_commit_experiments:
  rri_decide current target contract grant (c,ws,e,tape,pc,port,declared) =
    (RRICommitted,SOME ((c,ws,e,tape,pc,port,declared),flat,pc)) ==>
  !choices seen. irac_native_future flat pc seen choices =
    let (replies,t) = irac_source_future (irs_offer c ws) (irs_send c ws) (irs_address ws)
                           (irs_unpack ws pc) seen choices
    in (replies,irs_address ws t)
Proof
  rewrite_tac[irri_commit_native_exact] >> strip_tac >>
  metis_tac[irac_resumed_experiments]
QED

Triviality irri_valid_compiled:
  !ws c flat. rr_install c ws = SOME flat ==> rr_valid flat
Proof
  Induct >> simp[rr_install_def] >> rw[] >> gvs[AllCaseEqs()] >> metis_tac[]
QED

Triviality irri_installed_future:
  rr_install c ws = SOME flat /\ irs_fits (LENGTH c) ws s /\ irs_address ws s = pc ==>
  !choices seen. irac_native_future flat pc seen choices =
    let (replies,t) = irac_source_future (irs_offer c ws) (irs_send c ws) (irs_address ws)
                           s seen choices
    in (replies,irs_address ws t)
Proof
  strip_tac >> drule irs_installed >> strip_tac >>
  metis_tac[irri_valid_compiled,irac_experiment]
QED

(* Wrapping an archived continuation first replays the donor, then loads
   its accepted PC as the entry of the outer stack. The source program
   and previous wires retain their private states. Only the new outer
   wires start at zero. This is also the source of subsequent receipts. *)
Theorem irri_wrap_replayed_continuation:
  irac_install c inner e flat start /\ irac_readmit flat start allowed tape pc /\
  irac_install flat outer pc wrapped joint ==>
  ?p ps rows.
    rrj_trace (irs_send c inner) (irac_initial e inner) tape = SOME ((p,ps),rows) /\
    set (rrj_pack (irs_address inner) rows) SUBSET set allowed /\
    irs_unpack inner pc = (p,ps) /\
    irs_unpack (inner ++ outer) joint = (p,ps ++ MAP (K 0n) outer) /\
    (!port. ira_call (2::joint::iwr_code wrapped) (1::iwr_port port) <=>
      irs_offer c (inner ++ outer) (p,ps ++ MAP (K 0n) outer) = SOME port) /\
    !choices seen. irac_native_future wrapped joint seen choices =
      let (replies,t) = irac_source_future (irs_offer c (inner ++ outer))
            (irs_send c (inner ++ outer)) (irs_address (inner ++ outer))
            (p,ps ++ MAP (K 0n) outer) seen choices
      in (replies,irs_address (inner ++ outer) t)
Proof
  strip_tac >>
  `?s rows. rrj_trace (irs_send c inner) (irac_initial e inner) tape = SOME(s,rows) /\
            irs_unpack inner pc = s /\ set (rrj_pack (irs_address inner) rows) SUBSET set allowed`
    by metis_tac[irac_readmit_source] >>
  Cases_on `s` >> rename1 `irs_unpack inner pc = (p,ps)` >>
  qexistsl_tac [`p`,`ps`,`rows`] >> simp[] >>
  `rr_install c inner = SOME flat /\ pc < LENGTH flat /\ rr_install flat outer = SOME wrapped /\
   joint = irs_address outer (pc,MAP (K 0n) outer)`
    by metis_tac[irac_install_exact,irac_initial_def] >>
  drule_all rri_outer_cut_coordinates >> strip_tac >>
  `irs_offer c (inner ++ outer) (p,ps ++ MAP (K 0n) outer) = rr_offer wrapped joint`
    by metis_tac[irs_at_address] >>
  simp[irri_show] >> metis_tac[irri_valid_compiled,irri_installed_future]
QED

(* The cut at which an outer wire is attached separates two journals
   and two receiver policies. In the second audit, the issuing address
   includes the new outer private controls. *)
Theorem irri_two_cut_readmission:
  irac_install c inner e flat start /\ irac_install flat outer pc wrapped joint /\
  irs_unpack inner pc = (p,ps) ==>
  ((irac_readmit flat start innerGrant oldTape pc /\
    irac_readmit wrapped joint outerGrant newTape exit) <=>
   (?oldRows. rrj_trace (irs_send c inner) (irac_initial e inner) oldTape = SOME ((p,ps),oldRows) /\
      irs_fits (LENGTH c) inner (p,ps) /\ irs_address inner (p,ps) = pc /\
      set (rrj_pack (irs_address inner) oldRows) SUBSET set innerGrant) /\
   (?s rows. rrj_trace (irs_send c (inner ++ outer)) (p,ps ++ MAP (K 0n) outer) newTape =
               SOME (s,rows) /\ irs_fits (LENGTH c) (inner ++ outer) s /\
      irs_address (inner ++ outer) s = exit /\ irs_unpack (inner ++ outer) exit = s /\
      set (rrj_pack (irs_address (inner ++ outer)) rows) SUBSET set outerGrant))
Proof
  strip_tac >>
  `rr_install c inner = SOME flat /\ pc < LENGTH flat /\ rr_install flat outer = SOME wrapped /\
   joint = irs_address outer (pc,MAP (K 0n) outer)`
    by metis_tac[irac_install_exact,irac_initial_def] >>
  `irac_readmit flat start innerGrant oldTape pc <=>
   ?oldRows. rrj_trace (irs_send c inner) (irac_initial e inner) oldTape = SOME ((p,ps),oldRows) /\
      irs_fits (LENGTH c) inner (p,ps) /\ irs_address inner (p,ps) = pc /\
      set (rrj_pack (irs_address inner) oldRows) SUBSET set innerGrant`
    by metis_tac[irac_readmit_source] >>
  pop_assum SUBST1_TAC >> pure_rewrite_tac[irri_audit] >>
  metis_tac[rri_envelope_readmit]
QED
