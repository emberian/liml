Theory scopedTraceExecution
Ancestors scopedTraceEliminationGraph scopedTraceElimination scopedDebtCandle scopedFamilyElimination
          scopedOperationExecution scopedOperationAllocation receiptExchange witnessScope
          scopedOperationProgram scopedOperationDispatch residentSubscription
          residentSource residentExpr witnessBinding vatTranslation ml_translator list rich_list option pred_set

(* The compiled client has one strict lexical warrant operand. Its resolved
   natural is spliced as a literal into the same opcode-8 guard tested by
   the source branch. Both branches read the returned carrier from its lexical cell. *)
Definition stx_guard_def:
  stx_guard = WitnessEqual (WitnessVar 0) (ClosedExpr (Number 0))
End

Definition stx_slot_def:
  stx_slot (pick:num option) (i:num) = if i = 0 then pick else NONE
End

Definition stx_after_def:
  stx_after = SOReturn SONat (SOExpr 0 [SOCell 1])
End

Definition stx_program_def:
  stx_program alias pos =
    SOBranch (SOExpr 0 [SOEq (SOLit pos) (SOLit 0)])
      (SOReturn SONat (SOExpr 0 [SOCell 0]))
      (SOPerform alias SONat SONat (SOExpr 0 [SOCell 0]) stx_after)
End

Definition stx_client_def:
  stx_client alias replyWord rows pick replies =
    case pick of NONE => SOFault | SOME pos =>
      so_run_with soe_terms [replyWord] rows replies (stx_program alias pos)
End

Theorem stx_lexical_bytecode:
  so_lower n (SOEq (SOLit pos) (SOLit 0)) =
    lower_witness (\i. THE (stx_slot (SOME pos) i)) stx_guard
Proof simp[so_lower_def,lower_witness_def,stx_slot_def,stx_guard_def]
QED


Theorem stx_guard_operand8:
  EVERY (\r. LENGTH r = 8) rows ==>
  (swe_operand rows {0} (stx_slot pick) stx_guard bit <=>
    ?pos. pick = SOME pos /\ bit = if pos = 0 then 1 else 0)
Proof
  strip_tac >> Cases_on `pick` >>
  simp[stx_guard_def,swe_operand_def,stx_slot_def,lower_witness_def,
       rs_operand_exact,interpret_def] >> metis_tac[]
QED

Theorem stx_client_exact:
  EVERY (\r. LENGTH r = 8) rows ==>
  stx_client alias replyWord rows pick [] =
    case pick of NONE => SOFault | SOME pos =>
      if pos = 0 then SOValue SONat replyWord
      else SORequest alias SONat SONat replyWord [replyWord] rows stx_after
Proof
  strip_tac >> Cases_on `pick` >> simp[stx_client_def,soe_program_exact] >>
  rename1 `stx_program _ pos` >> Cases_on `pos = 0` >>
  simp[so_run_def,stx_program_def,so_run_with_def,so_read_def,so_terms_def,
       so_lower_def,interpret_def,so_one_def,so_take_def,so_env_def,so_cell_def,read_field_def,safe_index_def]
QED

(* A return follows the addressed admission of a real reply. The continuation
   uses its reply cell, even when the original client journal is nonempty. *)
Theorem stx_admitted_answer:
  EVERY (\r. LENGTH r = 8) rows /\ pos <> 0 /\ LENGTH q = 7 /\
  rs_admit q row ==>
  stx_client alias replyWord rows (SOME pos) [(LAST row,[row])] = SOValue SONat (LAST row)
Proof
  strip_tac >>
  `?answer. row = q ++ [answer]` by metis_tac[rs_admit_exact] >> gvs[] >>
  simp[stx_client_def,soe_program_exact,so_run_def,stx_program_def,so_run_with_def,
       so_read_def,so_terms_def,so_env_def,so_cell_def,so_lower_def,interpret_def,
       so_one_def,so_take_def,so_value_def,so_leaves_def,so_capture_def,
       so_bind_expression_def,stx_after_def,read_field_def,safe_index_def]
QED

(* An observed demand can open an installed operation only along the actual
   granted outbound direction. This states the request packet for that event. *)
Theorem stx_installed_ask:
  let opid = soa_mint s i SONat SONat; pub = soa_publish s i SONat SONat;
      b = soa_binding pub i opid; ready = soa_install pub i opid pre post links body;
      q = sod_question caller (ambient.serial caller) b replyWord in
  ambient.knows caller b /\ ambient.allowed F caller i b /\
  ambient.channels F caller i = SOME r /\ ambient.permitted r /\ ambient.prior r = NONE ==>
  stx_client alias replyWord [] (SOME 1) [] =
    SORequest alias SONat SONat replyWord [replyWord] [] stx_after /\
  sod_open soe_deliver (soa_cut ready ambient) [] caller ((alias,b)::names) alias
    SONat SONat replyWord b (SODHandler b pre post links body) [] q
    (SODTransit caller i r n (sod_packet q []))
Proof
  `soe_deliver = sod_event` by simp[FUN_EQ_THM,soe_deliver_exact,sod_event_def] >>
  simp[stx_client_exact] >> metis_tac[REWRITE_RULE[LET_THM] soa_open_minted]
QED

(* The authored client tests offset 2 for presence before inspecting offset
   1. A valid direct path has an endpoint at offset 1. Comparing the case
   label keeps the selector meaningful for other paths of length three. *)
Definition stx_marker_def:
  stx_marker = SOReturn SONat (SOExpr 0 [SOLit 0])
End
Definition stx_point_program_def:
  stx_point_program alias wanted NONE = stx_marker /\
  stx_point_program alias wanted (SOME (STEMark s row label pos)) =
    SOBranch (SOExpr 0 [SOEq (SOLit label) (SOLit wanted)]) (stx_program alias pos) stx_marker
End
Definition stx_inspect_def:
  stx_inspect alias replyWord journal wanted path =
    so_run_with soe_terms [replyWord] journal []
      (SOBranch (SOExpr 0 [SOLit (if IS_SOME (OPTION_BIND path (oEL 2)) then 1 else 0)])
        (stx_point_program alias wanted (OPTION_BIND path (oEL 1))) stx_marker)
End

Triviality stx_guard_literal:
  so_run_with soe_terms cells journal []
    (SOBranch (SOExpr 0 [SOLit (if guard then 1 else 0)]) yes no) =
  if guard then so_run_with soe_terms cells journal [] yes
  else so_run_with soe_terms cells journal [] no
Proof Cases_on `guard` >> simp[so_run_with_def,so_read_def,soe_terms_exact,so_terms_def,so_lower_def,interpret_def]
QED

Triviality stx_guard_label:
  so_run_with soe_terms cells journal []
    (SOBranch (SOExpr 0 [SOEq (SOLit label) (SOLit wanted)]) yes no) =
  if label = wanted then so_run_with soe_terms cells journal [] yes
  else so_run_with soe_terms cells journal [] no
Proof Cases_on `label = wanted` >> simp[so_run_with_def,so_read_def,soe_terms_exact,so_terms_def,so_lower_def,interpret_def]
QED

Triviality stx_mark_returns:
  so_run_with soe_terms cells journal [] stx_marker = SOValue SONat 0
Proof simp[stx_marker_def,so_run_with_def,so_read_def,soe_terms_exact,so_terms_def,
           so_lower_def,interpret_def,so_one_def,so_take_def]
QED

Theorem stx_short_or_unavailable:
  OPTION_BIND path (oEL 2) = NONE ==>
  stx_inspect alias replyWord journal wanted path = SOValue SONat 0
Proof strip_tac >> simp[stx_inspect_def,stx_guard_literal,stx_mark_returns]
QED

Theorem stx_retained_mark:
  IS_SOME (OPTION_BIND path (oEL 2)) /\
  OPTION_BIND path (oEL 1) = SOME (STEMark scope row label pos) ==>
  stx_inspect alias replyWord journal wanted path =
    if label = wanted then stx_client alias replyWord journal (SOME pos) []
    else SOValue SONat 0
Proof strip_tac >> simp[stx_inspect_def,stx_guard_literal,stx_point_program_def,
           stx_guard_label,stx_mark_returns,stx_client_def]
QED

(* The addressed registry supplies the particular job at a retained cut.
   Its replay callback authenticates the event at its own historical scope. *)
Definition stx_cut_def:
  stx_cut archive verify w st <=>
    ?job. archive st = SOME job /\ job.selections = ste_picks st /\
          sdc_valid (verify job) (ste_scope st) (ste_rows st) w job
End

Theorem stx_cut_worker:
  stx_cut archive verify w st <=>
  ?job. archive st = SOME job /\ job.selections = ste_picks st /\
    verify job (ste_scope st) (ste_rows st) w job.selections job.proof_id /\
    job.candidate = w /\ bx_picks job /\
    AppReturns (LIST_TYPE NUM (common_packet w (scope_words job.scope job.cases)
                 (scope_words (ste_scope st) (ste_rows st)) (ste_rows st)))
               vat_wire_v (LIST_TYPE NUM [1;0])
Proof simp[stx_cut_def,sdc_actual_worker]
QED

Definition stx_hops_def:
  stx_hops i =
    [STEHop [20] [(20,[7;7])] [(0,[i])]; STEHop [30] [(30,[7])] [(0,[0;0])]]
End

Triviality stx_checked_sample:
  i <= 1 ==> ste_path 7 [10] [(10,[7])] [0] (stx_hops i) 0 =
    SOME [STEMark [10] 0 10 0; STEMark [20] 0 20 i; STEMark [30] 0 30 0]
Proof simp[stx_hops_def,ste_forgotten_duplicate]
QED

Theorem stx_same_ground_different_control:
  let st = STEAt [10] [(10,[7])] [0]; auth = stx_cut archive verify 7;
      path = λhs. ste_open auth (λms. ms) 7 st hs 0 in
  EVERY (λr. LENGTH r = 8) journal /\
  EVERY auth (ste_cuts st (stx_hops 0)) /\ EVERY auth (ste_cuts st (stx_hops 1)) ==>
  ste_flat st (stx_hops 0) = ste_flat st (stx_hops 1) /\
  stx_inspect alias replyWord journal 20 (path (stx_hops 0)) = SOValue SONat replyWord /\
  stx_inspect alias replyWord journal 20 (path (stx_hops 1)) =
    SORequest alias SONat SONat replyWord [replyWord] journal stx_after
Proof
  pure_rewrite_tac[LET_THM] >> BETA_TAC >> strip_tac >>
  conj_tac >- (simp[stx_hops_def] >> EVAL_TAC) >>
  simp[ste_open_def,ste_elim_path,stx_checked_sample,stx_inspect_def,
       stx_guard_literal,stx_point_program_def,stx_guard_label,oEL_THM,
       SIMP_RULE (srw_ss()) [stx_client_def] (Q.INST [`pick` |-> `SOME pos`] stx_client_exact)]
QED

Theorem stx_contracted_marker:
  ste_path 7 [10] [(10,[7])] [0] [STEHop [30] [(30,[7])] [(0,[0])]] 0 =
    SOME [STEMark [10] 0 10 0; STEMark [30] 0 30 0] /\
  stx_inspect alias replyWord journal 20
    (ste_path 7 [10] [(10,[7])] [0] [STEHop [30] [(30,[7])] [(0,[0])]] 0)
    = SOValue SONat 0 /\
  stx_inspect alias replyWord journal 20 NONE = SOValue SONat 0
Proof
  `ste_path 7 [10] [(10,[7])] [0] [STEHop [30] [(30,[7])] [(0,[0])]] 0 =
     SOME [STEMark [10] 0 10 0; STEMark [30] 0 30 0]` by EVAL_TAC >>
  simp[stx_inspect_def,stx_guard_literal,stx_mark_returns,oEL_THM]
QED

(* The typed request carries the journal from this execution. Every row
   needs its own outbound forwarding grant at the opening cut. *)
Theorem stx_forwarded_ask:
  IS_SOME (OPTION_BIND path (oEL 2)) /\
  OPTION_BIND path (oEL 1) = SOME (STEMark scope row label pos) /\ pos <> 0 /\
  sod_share opening caller (sod_site b) journal /\
  sod_open soe_deliver opening stack caller names alias SONat SONat replyWord b handler [] q
    (SODTransit caller provider route cursor (sod_packet q [])) ==>
  stx_inspect alias replyWord journal label path =
    SORequest alias SONat SONat replyWord [replyWord] journal stx_after /\
  sod_open soe_deliver opening stack caller names alias SONat SONat replyWord b handler journal q
    (SODTransit caller provider route cursor (sod_packet q journal))
Proof
  strip_tac >> conj_tac
  >- (imp_res_tac stx_retained_mark >> fs[sod_share_def,sod_rows_def,stx_client_exact]) >>
  fs[sod_open_def,sod_routed_def]
QED

Theorem stx_presence_operand8:
  so_run_with soe_terms cells rows []
    (SOReturn SOBool (SOExpr 0 [SOLit (if IS_SOME (OPTION_BIND path (oEL offset)) then 1 else 0)])) =
    SOValue SOBool (if IS_SOME (OPTION_BIND path (oEL offset)) then 1 else 0)
Proof
  Cases_on `IS_SOME (OPTION_BIND path (oEL offset))` >>
  simp[so_run_with_def,so_read_def,soe_terms_exact,so_terms_def,so_lower_def,
       interpret_def,so_one_def,so_take_def]
QED

(* Descent reads the particular indexed predecessor and row map of the
   addressed historical node. An approved endpoint alone cannot supply its
   middle node. The extracted branch includes its original occurrence indices. *)
Definition stx_recorded_def:
  stx_recorded w approved graph i j =
    OPTION_MAP stg_marks (stg_extract w approved graph (SUC i) i j)
End
Theorem stx_recorded_exact:
  stx_recorded w approved graph i j = SOME ms <=>
    ?b. stg_attested w approved graph i j b /\ ms = stg_marks b
Proof
  simp[stx_recorded_def,OPTION_MAP_EQ_SOME,stg_extract_exact] >>
  metis_tac[stg_attested_sound]
QED

Definition stx_nodes_def:
  stx_nodes (i:num) : (num list # (num # num list) list # stg_reason) list =
    [([10],[(10,[7])],STGLeaf [0]);
     ([20],[(20,[7;7])],STGFrom [(0,0,SOME [i])]);
     ([30],[(30,[7])],STGFrom [(1,0,SOME [0;0])])]
End
Definition stx_indexed_def:
  stx_indexed archive n node <=> oEL n archive = SOME node
End

Theorem stx_addressed_pair:
  stx_recorded 7 (stx_indexed (stx_nodes 0)) (stx_nodes 0) 2 0 =
    SOME [STEMark [10] 0 10 0; STEMark [20] 0 20 0; STEMark [30] 0 30 0] /\
  stx_recorded 7 (stx_indexed (stx_nodes 1)) (stx_nodes 1) 2 0 =
    SOME [STEMark [10] 0 10 0; STEMark [20] 0 20 1; STEMark [30] 0 30 0] /\
  stx_recorded 7 (stx_indexed (stx_nodes 0)) (stx_nodes 1) 2 0 = NONE /\
  OPTION_BIND (stg_extract 7 (stx_indexed (stx_nodes 0)) (stx_nodes 0) 3 2 0) stg_contract =
    SOME (SOME [0]) /\
  OPTION_BIND (stg_extract 7 (stx_indexed (stx_nodes 1)) (stx_nodes 1) 3 2 0) stg_contract =
    SOME (SOME [0])
Proof EVAL_TAC
QED

Theorem stx_addressed_exit_or_ask:
  let run = λa i. stx_inspect alias replyWord journal 20
        (stx_recorded 7 (stx_indexed (stx_nodes a)) (stx_nodes i) 2 0) in
  EVERY (λr. LENGTH r = 8) journal ==>
  run 0 0 = SOValue SONat replyWord /\
  run 1 1 = SORequest alias SONat SONat replyWord [replyWord] journal stx_after /\
  run 0 1 = SOValue SONat 0
Proof
  pure_rewrite_tac[LET_THM] >> BETA_TAC >> strip_tac >>
  simp[stx_addressed_pair,stx_inspect_def,
    stx_guard_literal,stx_point_program_def,stx_guard_label,stx_mark_returns,oEL_THM,
    SIMP_RULE (srw_ss()) [stx_client_def] (Q.INST [`pick` |-> `SOME pos`] stx_client_exact)]
QED

(* The host pins the complete historical node, including its incoming map.
   Its indexed job then replays the exact local cases, candidate and event.
   A leaf must also agree with the position vector that seeds the path. *)
Definition stx_audited_def:
  stx_audited archive jobs verify w i (scope,rows,reason) <=>
    stx_indexed archive i (scope,rows,reason) /\
    ?job. jobs i = SOME job /\ sdc_valid (verify i reason) scope rows w job /\
      (case reason of STGLeaf ks => job.selections = ks | STGFrom edges => T)
End
Theorem stx_audited_path:
  stx_recorded w (stx_audited archive jobs verify w) graph i j = SOME ms <=>
  ?b. stg_attested w (λn node. T) graph i j b /\ ms = stg_marks b /\
    EVERY (λc. stg_consent (stx_audited archive jobs verify w) graph (stg_index c)) (stg_cells b)
Proof simp[stx_recorded_exact,Q.INST [`approved` |-> `stx_audited archive jobs verify w`] stg_regraft_exact] >> metis_tac[]
QED

Theorem stx_audited_node:
  stg_consent (stx_audited archive jobs verify w) graph i <=>
  ?s rows reason job.
    oEL i graph = SOME (s,rows,reason) /\ oEL i archive = SOME (s,rows,reason) /\
    jobs i = SOME job /\
    (case reason of STGLeaf ks => job.selections = ks | STGFrom edges => T) /\
    verify i reason s rows w job.selections job.proof_id /\ job.candidate = w /\ bx_picks job /\
    AppReturns (LIST_TYPE NUM (common_packet w (scope_words job.scope job.cases)
                 (scope_words s rows) rows)) vat_wire_v (LIST_TYPE NUM [1;0])
Proof
  simp[stg_consent_def,pairTheory.EXISTS_PROD,stx_audited_def,stx_indexed_def,sdc_actual_worker] >>
  metis_tac[]
QED
