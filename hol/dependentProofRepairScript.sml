Theory dependentProofRepair
Ancestors
  commonWitness dependentFrame dependentFrameDemand dependentFrameRepair dependentFrameStatus dependentFrameWarrant
  dependentRepairTrace conversionSourceFrame rich_list list pair option pred_set

(* The owner retains the complete canonical empty-facts conversion packet. A
   short digest of that packet travels in the Candle scope. Exact local image
   comparison below needs no cryptographic injectivity assumption. *)
Datatype:
  dpr_site = <| recv : num; branch : num; slot : num; cutver : num;
                rulever : num; donor : num; donorroot : num;
                phase : num; image : num list |>
End

Datatype:
  dpr_claim = <| issued : dpr_site; fact : num # num # num;
                 contracts : (num # num list) list |>
End

Definition dpr_words_def:
  dpr_words digest s (root,key,value) =
    [28;29;s.recv;s.branch;s.slot;s.cutver;s.rulever;s.donor;s.donorroot;
     root;key;value;s.phase] ++ digest s.image
End

(* rules is read from this receiver under its writer lock. The rule for an
   exact (root,key) chooses a provider address and its acceptance premises.
   replay rechecks a certificate on the exact statement encoded by that
   receiver. The trusted Candle process/host bridge supplies this premise. *)
Definition dpr_rule_def:
  dpr_rule rules site (root,key,value) = rules root key site.donor site.donorroot
End

Definition dpr_value_def:
  dpr_value (root:num,key:num,value:num) = value
End

Definition dpr_guard_def:
  dpr_guard digest replay current rules missing q proof <=>
    q.issued = current /\ MEM q.fact missing /\
    dpr_rule rules current q.fact = SOME q.contracts /\
    replay (dpr_words digest current q.fact) q.contracts (dpr_value q.fact) proof /\
    common_decision (dpr_words digest current q.fact)
                    (dpr_words digest q.issued q.fact) q.contracts (dpr_value q.fact) = 0
End

Theorem dpr_admission_exact:
  dpr_guard digest replay current rules missing q proof <=>
    q.issued = current /\ MEM q.fact missing /\
    dpr_rule rules current q.fact = SOME q.contracts /\
    replay (dpr_words digest current q.fact) q.contracts (dpr_value q.fact) proof /\
    q.contracts <> [] /\ !event allowed. MEM (event,allowed) q.contracts ==>
                                          MEM (dpr_value q.fact) allowed
Proof rw[dpr_guard_def,common_decision_exact] >> metis_tac[]
QED

Theorem dpr_stale:
  q.issued.image <> current.image \/ q.issued.cutver <> current.cutver \/
  q.issued.rulever <> current.rulever \/ q.issued.branch <> current.branch \/
  q.issued.slot <> current.slot \/ q.issued.phase <> current.phase \/
  q.issued.recv <> current.recv \/ q.issued.donor <> current.donor \/
  q.issued.donorroot <> current.donorroot ==>
  ~dpr_guard digest replay current rules missing q proof
Proof simp[dpr_guard_def] >> metis_tac[]
QED

Theorem dpr_no_receipt_authority:
  dpr_rule rules current q.fact = NONE \/
  (?rows. dpr_rule rules current q.fact = SOME rows /\
    (rows = [] \/ ?event choices. MEM (event,choices) rows /\ ~MEM (dpr_value q.fact) choices)) ==>
  !proof. ~dpr_guard digest replay current rules missing q proof
Proof simp[dpr_admission_exact] >> metis_tac[SOME_11,NOT_SOME_NONE]
QED

(* A rejected proof can be renewed even when only the cut version changes
   and all choices remain available. The old and new replays refer to their
   own statements, and a revoked premise makes renewal impossible. *)
Theorem dpr_reissued:
  let renewed = q with <| issued := current; contracts := rows |> in
  dpr_guard digest replay current rules missing renewed proof <=>
    MEM q.fact missing /\ dpr_rule rules current q.fact = SOME rows /\
    replay (dpr_words digest current q.fact) rows (dpr_value q.fact) proof /\
    rows <> [] /\ common_value rows (dpr_value q.fact)
Proof simp[LET_THM,dpr_admission_exact,common_value_exact]
QED

(* Recheck each addressed ticket before every use. current(q) reconstructs
   the owner-side image and scope for that ticket. An overlay has no write
   effect on the custodian's fact cut, grants, or rules. *)
Definition dpr_hypotheses_def:
  dpr_hypotheses digest replay current rules missing replies =
    MAP (λ(q,p). q.fact) (FILTER (λ(q,p). dpr_guard digest replay (current q)
                                      rules missing q p) replies)
End

Theorem dpr_hypotheses_exact:
  MEM f (dpr_hypotheses digest replay current rules missing replies) <=>
    ?q p. MEM (q,p) replies /\ q.fact = f /\
          dpr_guard digest replay (current q) rules missing q p
Proof simp[dpr_hypotheses_def,MEM_MAP,MEM_FILTER,EXISTS_PROD] >> metis_tac[]
QED

Theorem dpr_only_requested:
  set (dpr_hypotheses digest replay current rules missing replies) SUBSET set missing
Proof simp[SUBSET_DEF,dpr_hypotheses_exact,dpr_admission_exact] >> metis_tac[]
QED

Triviality dpr_append_missing:
  df_missing (fs ++ more) need = FILTER (λf. ~MEM f more) (df_missing fs need)
Proof
  simp[df_missing_def,FILTER_FILTER,MEM_APPEND] >>
  AP_THM_TAC >> AP_TERM_TAC >> simp[FUN_EQ_THM] >> metis_tac[]
QED

Theorem dpr_residual:
  let missing = df_missing fs demand;
      admitted = dpr_hypotheses digest replay current rules missing replies in
  df_missing (fs ++ admitted) demand =
    FILTER (λf. ~?q p. MEM (q,p) replies /\ q.fact = f /\
                    dpr_guard digest replay (current q) rules missing q p) missing
Proof simp[LET_THM,dpr_append_missing,dpr_hypotheses_exact]
QED

(* With a previously realizable frame the native suspended step yields its
   original result iff every currently absent premise has an admitted
   receipt. Otherwise it returns its exact residual in the original order.
   The archived result may itself be an offer or a further donor request. *)
Triviality dpr_frame_read:
  df_live_result (drt_frame_out past call) ==> !fs.
    drt_frame_out fs call =
      if NULL (df_missing fs (drt_frame_needs call)) then drt_frame_out past call
      else df_facts_report (df_missing fs (drt_frame_needs call))
Proof
  Cases_on `call` >> simp_tac bool_ss [drt_frame_out_def,drt_frame_needs_def,sdf_raw_def] >>
  metis_tac[SIMP_RULE bool_ss [LET_THM] df_run_recheck]
QED

Theorem dpr_frame_resume:
  df_live_result (drt_frame_out past call) ==>
  let missing = df_missing fs (drt_frame_needs call);
      accepted = dpr_hypotheses digest replay current rules missing replies;
      unpaid = FILTER (λf. ~?q p. MEM (q,p) replies /\ q.fact = f /\
                        dpr_guard digest replay (current q) rules missing q p) missing in
  drt_frame_out (fs ++ accepted) call =
    if NULL unpaid then drt_frame_out past call else df_facts_report unpaid
Proof
  strip_tac >> drule dpr_frame_read >>
  disch_then (qspec_then
    `fs ++ dpr_hypotheses digest replay current rules (df_missing fs (drt_frame_needs call)) replies`
    mp_tac) >> simp[LET_THM,dpr_append_missing,dpr_hypotheses_exact]
QED

Triviality dpr_emit_unparked:
  df_emit ph n m i old ds vs s pre post l w a <> df_facts_report missing
Proof
  rw[df_emit_def,df_facts_report_def] >> BasicProvers.every_case_tac >>
  simp[df_value_def,LET_THM]
QED

(* A returned missing-facts report itself establishes the syntactic and
   control prerequisites. Even the first run to reach this point can pay
   partial debts. Paying all of them reaches exactly the continuation that
   the native machine would run with its entire reported demand supplied. *)
Theorem dpr_parked_repair:
  df_run ph n tape m i old fresh ds ss fs vs s pre post l r w a B = df_facts_report missing ==>
  !more. let unpaid = FILTER (λf. ~MEM f more) missing in
    df_run ph n tape m i old fresh ds ss (fs ++ more) vs s pre post l r w a B =
      if NULL unpaid then df_run ph n tape m i old fresh ds ss (fs ++ missing) vs s pre post l r w a B
      else df_facts_report unpaid
Proof
  simp_tac bool_ss [df_run_def,LET_THM] >>
  qabbrev_tac `status = df_prepare ph n tape m i old fresh ds ss vs s pre post l r w B` >>
  qabbrev_tac `need = df_required ph m i old fresh ds ss vs s pre post l r w a B` >>
  `status = [0] \/ status = [1] \/ status = [2] \/ (?hs. status = 3::hs) \/ ?j v. status = [4;j;v]`
    by (qunabbrev_tac `status` >> MATCH_ACCEPT_TAC (GEN_ALL (SIMP_RULE bool_ss [LET_THM] df_prepare_tags))) >>
  pop_assum strip_assume_tac >>
  gvs[df_pending_def,dpr_append_missing] >>
  Cases_on `NULL (df_missing fs need)` >> gvs[dpr_emit_unparked,df_report_injective] >>
  simp[df_facts_report_def,FILTER_EQ_NIL,EVERY_MEM,NULL_EQ] >> rw[] >> gvs[FILTER_EQ_NIL,EVERY_MEM]
QED
