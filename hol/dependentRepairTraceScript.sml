Theory dependentRepairTrace
Ancestors conversionSourceFrame dependentFrameRepair dependentFrameDemand dependentFrame
  frontierNative requestGrowthReceipt residentCalculus residentReduction requestTransport
  arithmetic list option pair pred_set

(* At a slot the lexical state determines which donors are available.
   A checked choice produces the premises it read and the state in which
   the remainder of the telescope must be repaired. Replaying a donor ID
   checks it against the inventory and validator at that particular state. *)
Definition drt_replay_def:
  drt_replay offer step [] s ds = (if ds = [] then SOME ([],s) else NONE) /\
  drt_replay offer step (i::is) s ds =
    case ds of [] => NONE | d::rest =>
      if MEM d (offer i s) then
        case step i s d of NONE => NONE | SOME (keys,m) =>
          OPTION_MAP (λ(tail,u). (keys ++ tail,u)) (drt_replay offer step is m rest)
      else NONE
End

Theorem drt_cons:
  drt_replay offer step (i::is) s (d::ds) = SOME (keys,u) <=>
    MEM d (offer i s) /\ ?ks m tail.
      step i s d = SOME (ks,m) /\ drt_replay offer step is m ds = SOME (tail,u) /\
      keys = ks ++ tail
Proof
  simp[drt_replay_def] >> Cases_on `MEM d (offer i s)` >> simp[] >>
  Cases_on `step i s d` >> simp[] >> PairCases_on `x` >> simp[] >>
  Cases_on `drt_replay offer step is x1 ds` >> simp[] >> PairCases_on `x` >>
  simp[] >> metis_tac[]
QED

Theorem drt_length:
  !slots s ds keys u. drt_replay offer step slots s ds = SOME (keys,u) ==>
    LENGTH ds = LENGTH slots
Proof
  Induct >- (rw[drt_replay_def] >> gvs[]) >>
  rpt gen_tac >> Cases_on `ds` >- simp[drt_replay_def] >>
  simp[drt_cons] >> metis_tac[]
QED

(* Cutting the supply dialogue at a fixed slot recovers the exact donor
   prefix, dependent lexical environment and the obligations of its tail. *)
Theorem drt_append:
  !slots s ds. LENGTH ds = LENGTH slots ==>
   !more es keys u. drt_replay offer step (slots ++ more) s (ds ++ es) = SOME (keys,u) <=>
     ?part m tail. drt_replay offer step slots s ds = SOME (part,m) /\
       drt_replay offer step more m es = SOME (tail,u) /\ keys = part ++ tail
Proof
  Induct >- simp[drt_replay_def] >>
  rpt gen_tac >> Cases_on `ds` >> simp[] >> strip_tac >> rpt gen_tac >>
  simp[drt_cons] >> Cases_on `step h s h'` >> simp[] >> PairCases_on `x` >>
  simp[] >> first_x_assum (qspecl_then [`x1`,`t`] mp_tac) >>
  simp[] >> metis_tac[APPEND_ASSOC]
QED

Definition drt_restrict_def:
  drt_restrict cut step i s d =
    case step i s d of NONE => NONE | SOME (ks,m) =>
      if EVERY (λk. MEM k cut) ks then SOME (ks,m) else NONE
End

Theorem drt_restrict_some:
  drt_restrict cut step i s d = SOME (ks,m) <=>
  step i s d = SOME (ks,m) /\ set ks SUBSET set cut
Proof
  simp[drt_restrict_def] >> Cases_on `step i s d` >> simp[] >>
  PairCases_on `x` >> rw[EVERY_MEM,SUBSET_DEF] >> metis_tac[]
QED

Theorem drt_current:
  !slots s ds keys u. drt_replay offer (drt_restrict cut step) slots s ds = SOME (keys,u) <=>
    drt_replay offer step slots s ds = SOME (keys,u) /\ set keys SUBSET set cut
Proof
  Induct >- (rpt gen_tac >> Cases_on `ds` >> Cases_on `keys` >> simp[drt_replay_def]) >>
  rpt gen_tac >> Cases_on `ds` >- simp[drt_replay_def] >>
  simp[drt_cons,drt_restrict_some] >> metis_tac[LIST_TO_SET_APPEND,UNION_SUBSET]
QED

(* Search in slot and supplier order. Different receipts from the same
   documentary source can be different candidates. Successful suffixes are
   enumerated only in the state produced by their own earlier candidate. *)
Definition drt_extend_def:
  drt_extend d built paths =
    case built of NONE => [] | SOME (ks,m) =>
      MAP (λ(ds,tail,u). (d::ds,ks ++ tail,u)) (paths m)
End

Triviality drt_extend_mem:
  MEM (ds,keys,u) (drt_extend d built paths) <=>
  ?ks m es tail. built = SOME (ks,m) /\ ds = d::es /\
    keys = ks ++ tail /\ MEM (es,tail,u) (paths m)
Proof
  Cases_on `built` >> simp[drt_extend_def] >> PairCases_on `x` >>
  simp[MEM_MAP,EXISTS_PROD] >> metis_tac[]
QED

Definition drt_paths_def:
  drt_paths offer step [] s = [([],[],s)] /\
  drt_paths offer step (i::is) s =
    FLAT (MAP (λd. drt_extend d (step i s d) (drt_paths offer step is)) (offer i s))
End

Triviality drt_paths_cons:
  MEM (ds,keys,u) (drt_paths offer step (i::is) s) <=>
  ?d ks m es tail. MEM d (offer i s) /\ step i s d = SOME (ks,m) /\ ds = d::es /\
    keys = ks ++ tail /\ MEM (es,tail,u) (drt_paths offer step is m)
Proof
  simp[drt_paths_def,MEM_FLAT,MEM_MAP,PULL_EXISTS,drt_extend_mem] >> metis_tac[]
QED

Theorem drt_paths_exact:
  !slots s ds keys u. MEM (ds,keys,u) (drt_paths offer step slots s) <=>
    drt_replay offer step slots s ds = SOME (keys,u)
Proof
  Induct >- (rpt gen_tac >> Cases_on `ds` >> simp[drt_paths_def,drt_replay_def] >> metis_tac[]) >>
  rpt gen_tac >> Cases_on `ds` >- simp[drt_paths_cons,drt_replay_def] >>
  simp[drt_paths_cons,drt_cons] >> metis_tac[]
QED

Definition drt_cost_def:
  drt_cost here ks = LENGTH (nub (FILTER (λk. ~MEM k here) ks))
End

Theorem drt_cost_support:
  drt_cost here ks = CARD (set ks DIFF set here)
Proof
  rewrite_tac[drt_cost_def,GSYM CARD_LIST_TO_SET_EQN] >>
  AP_TERM_TAC >> simp[EXTENSION,MEM_FILTER] >> metis_tac[]
QED

Definition drt_best_def:
  drt_best score [] = NONE /\
  drt_best score (x::xs) =
    case drt_best score xs of NONE => SOME x | SOME y =>
      if score x <= score y then SOME x else SOME y
End

Theorem drt_best_none[simp]:
  !xs. drt_best score xs = NONE <=> xs = []
Proof Cases_on `xs` >> simp[drt_best_def] >> Cases_on `drt_best score t` >> simp[] >> rw[]
QED

Theorem drt_best_optimal:
  !xs x. drt_best (score:'a -> num) xs = SOME x ==>
    MEM x xs /\ (!y. MEM y xs ==> score x <= score y) /\
    ?before after. xs = before ++ x::after /\ EVERY (λb. score x < score b) before
Proof
Induct >- simp[drt_best_def] >>
  rpt gen_tac >> Cases_on `drt_best score xs`
  >- (fs[] >> simp[drt_best_def] >> strip_tac >> qexists_tac `[]` >> simp[]) >>
  rename1 `drt_best score xs = SOME best` >>
  first_x_assum (qspec_then `best` mp_tac) >> simp[] >> strip_tac >>
  simp[drt_best_def] >> Cases_on `score h <= score best` >> simp[] >> strip_tac >> gvs[]
  >- (conj_tac >- metis_tac[LESS_EQ_TRANS,LESS_EQ_REFL] >>
      qexists_tac `[]` >> simp[]) >>
  conj_tac >- metis_tac[NOT_LESS_EQUAL,LESS_IMP_LESS_OR_EQ] >>
  map_every qexists_tac [`h::before`,`after`] >> simp[] >> decide_tac
QED

Definition drt_priority_def:
  drt_priority here (ds,ks,u) = drt_cost here ks
End

Definition drt_synth_def:
  drt_synth offer step slots s here =
    drt_best (drt_priority here) (drt_paths offer step slots s)
End

Theorem drt_synth_none:
  drt_synth offer step slots s here = NONE <=>
  ~?ds ks u. drt_replay offer step slots s ds = SOME (ks,u)
Proof
  simp[drt_synth_def,GSYM drt_paths_exact] >>
  Cases_on `drt_paths offer step slots s` >> simp[] >> PairCases_on `h` >> metis_tac[]
QED

Theorem drt_synth_minimum:
  drt_synth offer step slots s here = SOME (ds,ks,u) ==>
    drt_replay offer step slots s ds = SOME (ks,u) /\
    (!es rest v. drt_replay offer step slots s es = SOME (rest,v) ==>
        CARD (set ks DIFF set here) <= CARD (set rest DIFF set here)) /\
    ?before after. drt_paths offer step slots s = before ++ (ds,ks,u)::after /\
        EVERY (λr. drt_cost here ks < drt_priority here r) before
Proof
  rewrite_tac[drt_synth_def] >> strip_tac >> drule drt_best_optimal >>
  PURE_REWRITE_TAC[drt_paths_exact,drt_priority_def,GSYM drt_cost_support] >>
  metis_tac[drt_paths_exact,drt_priority_def]
QED

(* Paying for a previously missing fact makes every later use free. The
   inherited inventory therefore depends on the chosen prefix as well as its
   terminal environment. *)
Theorem drt_cost_append:
  drt_cost here (prefixKeys ++ tail) = drt_cost here prefixKeys + drt_cost (prefixKeys ++ here) tail
Proof
  PURE_REWRITE_TAC[drt_cost_support,LIST_TO_SET_APPEND] >>
  `(set prefixKeys UNION set tail) DIFF set here =
     (set prefixKeys DIFF set here) UNION (set tail DIFF (set prefixKeys UNION set here))`
    by (simp[EXTENSION] >> metis_tac[]) >>
  pop_assum SUBST1_TAC >> irule CARD_UNION_DISJOINT >>
  simp[DISJOINT_DEF,EXTENSION] >> metis_tac[]
QED

Theorem drt_optimal_suffix:
  drt_synth offer step (slots ++ more) s here = SOME (ds ++ es,keys,u) /\
  drt_replay offer step slots s ds = SOME (prefixKeys,m) ==>
  ?tail. keys = prefixKeys ++ tail /\ drt_replay offer step more m es = SOME (tail,u) /\
    !alts need v. drt_replay offer step more m alts = SOME (need,v) ==>
       drt_cost (prefixKeys ++ here) tail <= drt_cost (prefixKeys ++ here) need
Proof
  strip_tac >>
  `LENGTH ds = LENGTH slots` by metis_tac[drt_length] >>
  drule drt_synth_minimum >> PURE_REWRITE_TAC[GSYM drt_cost_support] >> strip_tac >>
  qpat_x_assum `drt_replay _ _ (_ ++ _) _ (_ ++ _) = _` mp_tac >>
  asm_simp_tac bool_ss[drt_append] >> strip_tac >> gvs[] >>
  rename1 `drt_replay offer step slots s ds = SOME (prefixKeys,m)` >>
  rpt strip_tac >>
  `drt_replay offer step (slots ++ more) s (ds ++ alts) = SOME (prefixKeys ++ need,v)`
    by (asm_simp_tac bool_ss[drt_append] >> metis_tac[]) >>
  first_x_assum drule >> simp[drt_cost_append]
QED

Definition drt_missing_def:
  drt_missing here ks = nub (FILTER (λk. ~MEM k here) ks)
End

Theorem drt_missing_set:
  set (drt_missing here ks) = set ks DIFF set here
Proof simp[drt_missing_def,EXTENSION,MEM_FILTER] >> metis_tac[]
QED

(* The selected donation is sufficient at the current cut and no other
   list of donations enabling any complete history can be shorter. *)
Theorem drt_least_donation:
  drt_synth offer step slots s here = SOME (ds,ks,u) ==>
    drt_replay offer (drt_restrict (drt_missing here ks ++ here) step) slots s ds =
      SOME (ks,u) /\
    (!extra es rs v. drt_replay offer (drt_restrict (extra ++ here) step) slots s es =
      SOME (rs,v) ==> LENGTH (drt_missing here ks) <= LENGTH extra)
Proof
  strip_tac >> drule drt_synth_minimum >> strip_tac >>
  simp[drt_current,drt_missing_set] >>
  rpt strip_tac >>
  `set rs DIFF set here SUBSET set extra` by (fs[SUBSET_DEF] >> metis_tac[]) >>
  `CARD (set rs DIFF set here) <= CARD (set extra)` by metis_tac[CARD_SUBSET,FINITE_LIST_TO_SET] >>
  `LENGTH (drt_missing here ks) = CARD (set ks DIFF set here)`
    by metis_tac[drt_missing_set,all_distinct_nub,drt_missing_def,ALL_DISTINCT_CARD_LIST_TO_SET] >>
  metis_tac[LESS_EQ_TRANS,CARD_LIST_TO_SET]
QED

(* A finite budget is observable: this decision is equivalent to existence
   of some authorized cut extension, even if its evidence and donor actions
   differ at every slot from the synthesized plan. *)
Definition drt_affords_def:
  drt_affords offer step slots s here budget =
    case drt_synth offer step slots s here of NONE => F
    | SOME (ds,ks,u) => drt_cost here ks <= budget
End

Theorem drt_budget_exact:
  drt_affords offer step slots s here budget <=>
  ?extra ds ks u. LENGTH extra <= budget /\
    drt_replay offer (drt_restrict (extra ++ here) step) slots s ds = SOME (ks,u)
Proof
  Cases_on `drt_synth offer step slots s here`
  >- (simp[drt_affords_def,drt_current] >> metis_tac[drt_synth_none]) >>
  PairCases_on `x` >> simp[drt_affords_def] >>
  drule drt_least_donation >> rewrite_tac[drt_cost_def,GSYM drt_missing_def] >>
  metis_tac[LESS_EQ_TRANS]
QED

(* Two providers at a common slot can enter different
   lexical environments. The initially free witness incurs the full family
   under its continuation. The competing witness pays once and reuses that
   fact on resumption, for families of arbitrary finite size. *)
Definition drt_fork_offer_def:
  drt_fork_offer finish (saved:bool) = if finish then [F] else [F;T]
End

Definition drt_fork_step_def:
  drt_fork_step pin family finish saved donor =
    if finish then SOME ((if saved then [pin] else family),F)
    else SOME ((if donor then [pin] else []),donor)
End

Theorem drt_local_choice_unbounded:
  ALL_DISTINCT family /\ 1 < LENGTH family ==>
    drt_replay drt_fork_offer (drt_fork_step pin family) [F] F [F] = SOME ([],F) /\
    drt_replay drt_fork_offer (drt_fork_step pin family) [F] F [T] = SOME ([pin],T) /\
    drt_replay drt_fork_offer (drt_fork_step pin family) [F;T] F [F;F] = SOME (family,F) /\
    drt_synth drt_fork_offer (drt_fork_step pin family) [F;T] F [] =
      SOME ([T;F],[pin;pin],F)
Proof
  rw[drt_replay_def,drt_fork_offer_def,drt_fork_step_def,drt_synth_def,drt_paths_def,
     drt_extend_def,drt_best_def,drt_priority_def,drt_cost_def,nub_def,all_distinct_nub_id]
QED

(* An identical prefix manifest also need not determine the demand of the
   continuation. Both donors return the same public observation [pin] and
   close over their own Boolean witness. A one-fact cut distinguishes them
   as soon as the effect of that witness is demanded. *)
Definition drt_common_step_def:
  drt_common_step pin family finish saved donor =
    if finish then drt_fork_step pin family finish saved donor
    else SOME ([pin],donor)
End

Theorem drt_common_prefix_distinguished:
  MEM absent family /\ absent <> pin ==>
    (!d. drt_replay drt_fork_offer (drt_restrict [pin] (drt_common_step pin family))
        [F] F [d] = SOME ([pin],d)) /\
    drt_replay drt_fork_offer (drt_restrict [pin] (drt_common_step pin family))
        [F;T] F [T;F] = SOME ([pin;pin],F) /\
    drt_replay drt_fork_offer (drt_restrict [pin] (drt_common_step pin family))
        [F;T] F [F;F] = NONE
Proof
  strip_tac >>
  `~EVERY (λk. k = pin) family` by (simp[EVERY_MEM,EXISTS_MEM] >> metis_tac[]) >>
  conj_tac >- (Cases >> simp[drt_replay_def,drt_common_step_def,drt_restrict_def,drt_fork_offer_def]) >>
  simp[drt_replay_def,drt_common_step_def,drt_restrict_def,drt_fork_offer_def,drt_fork_step_def]
QED

(* A candidate identifies the native question and receipt at its own historical
   cut. Its question, callback locals, requested result type, and next state
   may all depend on earlier donations. Both whole-family and selected-branch
   judgments are supported. *)
Definition drt_native_archive_def:
  drt_native_archive candidateAt nextContext slot s donor =
    let (past,q,r) = candidateAt slot s donor in
    if afn_success r /\ afn_observe past q = SOME r then
      SOME (afn_require (q,r),nextContext slot s donor r)
    else NONE
End

Definition drt_native_live_def:
  drt_native_live cut candidateAt nextContext slot s donor =
    let (past,q,r) = candidateAt slot s donor in
    if afn_success r /\ afn_observe past q = SOME r /\ afn_observe cut q = SOME r then
      SOME (afn_require (q,r),nextContext slot s donor r)
    else NONE
End

Theorem drt_native_restrict:
  drt_native_live cut candidateAt nextContext = drt_restrict cut (drt_native_archive candidateAt nextContext)
Proof
  simp[FUN_EQ_THM] >> rpt gen_tac >>
  rename1 `drt_native_live cut candidateAt nextContext slot s donor = _` >>
  Cases_on `candidateAt slot s donor` >> rename1 `candidateAt slot s donor = (past,qr)` >>
  Cases_on `qr` >> rename1 `candidateAt slot s donor = (past,q,r)` >>
  simp[drt_native_live_def,drt_native_archive_def,drt_restrict_def] >>
  Cases_on `afn_success r` >> gvs[] >>
  Cases_on `afn_observe past q = SOME r` >> gvs[] >>
  `(afn_observe cut q = SOME r) <=> EVERY (λk. MEM k cut) (afn_require (q,r))`
    by (simp[EVERY_MEM,GSYM SUBSET_DEF] >> metis_tac[afn_observe_one]) >>
  simp[]
QED

Definition drt_asked_def:
  drt_asked (AFNWhole q) = q /\ drt_asked (AFNSelected q) = q
End

Triviality drt_selected_execution:
  afn_observe cut query = SOME r ==>
    afn_execute cut (drt_asked query) (afn_mode (drt_asked query)) = r
Proof
  Cases_on `query` >> simp[drt_asked_def,afn_observe_def,afn_read_def,afn_mode_def] >>
  rw[]
QED

Triviality drt_mode_branch:
  !q. afn_mode q = 1 \/ afn_mode q = 2
Proof rw[afn_mode_def]
QED

(* The witness passed into nextContext carries the dependent result at its source
   telescope and the rekeyed target environment. All four actual endpoint facts
   hold together in the current cut. *)
Theorem drt_native_typed_step:
  candidateAt slot s donor = (past,query,[1;k;src;dst;c;w0;w1;a0;a1;v]) /\
  drt_native_live cut candidateAt nextContext slot s donor = SOME (ks,u) ==>
    let q = drt_asked query;
        r = [1;k;src;dst;c;w0;w1;a0;a1;v];
        e = rq_env (a0::w0::c::src::q.locals)
    in u = nextContext slot s donor r /\ ks = afn_require (query,r) /\
       rc_sem_env (rc_admits cut) (rq_context q.source_key q.locals) e /\
       rc_sem_type (rc_admits cut) e q.result_type v /\
       rc_sem_env (rc_admits cut) (rq_context q.target_key q.locals)
         (rq_env (a1::w1::c::dst::q.locals)) /\
       MEM (src,k,w0) cut /\ MEM (2+src,k,a0) cut /\
       MEM (dst,k,w1) cut /\ MEM (2+dst,k,a1) cut
Proof
  strip_tac >>
  fs[drt_native_live_def] >> BasicProvers.every_case_tac >> gvs[] >>
  drule drt_selected_execution >>
  simp[afn_execute_def,LET_THM] >> strip_tac >>
  qpat_x_assum `rg_run _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ = _`
    (fn run => mp_tac (MATCH_MP rg_selected_typed_receipt
      (CONJ (Q.SPEC `drt_asked query` drt_mode_branch) run))) >>
  simp[]
QED

Theorem drt_native_history:
  drt_replay offer (drt_native_live cut candidateAt nextContext) slots s ds = SOME (ks,u) <=>
  drt_replay offer (drt_native_archive candidateAt nextContext) slots s ds = SOME (ks,u) /\
    set ks SUBSET set cut
Proof simp[drt_native_restrict,drt_current]
QED

(* Removing the cut field leaves precisely the archived resident request and
   its actual control state. Each continuation is the native source machine's
   own successor, including its key prefix or in-flight warrant word. *)
Datatype:
  drt_frame_call = DRTCall num num (num list) sdf_request num
End

Definition drt_frame_dispatch_def:
  drt_frame_dispatch (q,sourcePhase) opn =
    case (sourcePhase,opn) of
      (SDFOpen,SDFCapture n) => SOME (DRTCall 0 n [] q q.sdf_reply)
    | (SDFCaptured n t,SDFReload g) => SOME (DRTCall 1 n t (sdf_grow g q) q.sdf_reply)
    | (SDFCaptured n t,SDFIssue g) => SOME (DRTCall 2 n t (sdf_grow g q) q.sdf_reply)
    | (SDFIssued n t,SDFReturn a) => if q.sdf_reply = 0 /\ LENGTH t = n + 6 then
          SOME (DRTCall 3 n t q a) else NONE
    | _ => NONE
End

Definition drt_frame_apply_def:
  drt_frame_apply fs (DRTCall ph n t q a) = sdf_apply ph n t fs q a
End

Theorem drt_frame_dispatch_source:
  sdf_drive fs q sourcePhase opn =
    case drt_frame_dispatch (q,sourcePhase) opn of NONE => INL SDFWrongPhase
      | SOME frameCall => INR (drt_frame_apply fs frameCall)
Proof
  Cases_on `sourcePhase` >> Cases_on `opn` >>
  rw[sdf_drive_def,drt_frame_dispatch_def,drt_frame_apply_def]
QED

Definition drt_frame_out_def:
  drt_frame_out fs (DRTCall ph n t q a) = sdf_raw ph n t fs q a
End

Definition drt_frame_needs_def:
  drt_frame_needs (DRTCall ph n t q a) =
    df_required ph q.sdf_mode q.sdf_selected q.sdf_old q.sdf_fresh
      q.sdf_donors q.sdf_seams q.sdf_env q.sdf_start q.sdf_pre q.sdf_post
      q.sdf_lhs q.sdf_rhs q.sdf_warrant a q.sdf_type
End

Definition drt_frame_state_def:
  drt_frame_state f = (f.sdf_req,f.sdf_phase)
End

Triviality drt_frame_equal_words:
  drt_frame_out fs frameCall = drt_frame_out gs frameCall ==>
    drt_frame_state (drt_frame_apply fs frameCall) = drt_frame_state (drt_frame_apply gs frameCall)
Proof
  Cases_on `frameCall` >>
  simp[drt_frame_out_def,drt_frame_apply_def,sdf_apply_def,LET_THM] >>
  strip_tac >> simp[] >> BasicProvers.every_case_tac >>
  simp[drt_frame_state_def,sdf_record_def]
QED

Triviality drt_frame_words_iff:
  df_live_result (drt_frame_out fs frameCall) ==>
  ((drt_frame_out gs frameCall = drt_frame_out fs frameCall) <=>
   EVERY (λk. MEM k gs) (drt_frame_needs frameCall))
Proof
  Cases_on `frameCall` >> simp[drt_frame_out_def,drt_frame_needs_def,sdf_raw_def,EVERY_MEM,GSYM SUBSET_DEF] >>
  metis_tac[df_run_recheck_iff,df_missing_empty]
QED

(* Donor proposals can depend on the resident state. A proposal supplies an
   old cut and an operation. The witness in the historical cut is recomputed.
   Live replay runs the action again and uses its current source successor. *)
Definition drt_frame_archive_def:
  drt_frame_archive propose slot s donor =
    let (past,opn) = propose slot s donor in
      case drt_frame_dispatch s opn of NONE => NONE | SOME frameCall =>
        if df_live_result (drt_frame_out past frameCall) then
          SOME (drt_frame_needs frameCall,drt_frame_state (drt_frame_apply past frameCall))
        else NONE
End

Definition drt_frame_live_def:
  drt_frame_live cut propose slot s donor =
    let (past,opn) = propose slot s donor in
      case drt_frame_dispatch s opn of NONE => NONE | SOME frameCall =>
        if df_live_result (drt_frame_out past frameCall) /\ drt_frame_out cut frameCall = drt_frame_out past frameCall then
          SOME (drt_frame_needs frameCall,drt_frame_state (drt_frame_apply cut frameCall))
        else NONE
End

Theorem drt_frame_restrict:
  drt_frame_live cut propose = drt_restrict cut (drt_frame_archive propose)
Proof
  simp[FUN_EQ_THM] >> rpt gen_tac >>
  rename1 `drt_frame_live cut propose slot s donor = _` >>
  Cases_on `propose slot s donor` >> rename1 `propose slot s donor = (past,opn)` >>
  Cases_on `drt_frame_dispatch s opn` >> simp[drt_frame_live_def,drt_frame_archive_def,drt_restrict_def] >>
  rename1 `drt_frame_dispatch s opn = SOME frameCall` >>
  Cases_on `df_live_result (drt_frame_out past frameCall)` >> simp[] >>
  drule drt_frame_words_iff >> disch_then (qspec_then `cut` assume_tac) >>
  Cases_on `drt_frame_out cut frameCall = drt_frame_out past frameCall` >> gvs[] >>
  metis_tac[drt_frame_equal_words]
QED

Theorem drt_frame_history:
  drt_replay offer (drt_frame_live cut propose) slots s ds = SOME (ks,u) <=>
  drt_replay offer (drt_frame_archive propose) slots s ds = SOME (ks,u) /\
    set ks SUBSET set cut
Proof simp[drt_frame_restrict,drt_current]
QED

Theorem drt_frame_least_donation:
  drt_synth offer (drt_frame_archive propose) slots s here = SOME (ds,ks,u) ==>
    drt_replay offer (drt_frame_live (drt_missing here ks ++ here) propose) slots s ds =
      SOME (ks,u) /\
    (!extra es rest v. drt_replay offer (drt_frame_live (extra ++ here) propose) slots s es =
      SOME (rest,v) ==> LENGTH (drt_missing here ks) <= LENGTH extra)
Proof PURE_REWRITE_TAC[drt_frame_restrict] >> metis_tac[drt_least_donation]
QED

(* A resumed image already possesses its prefix state. An audit which replays
   that prefix today may fail on a right that the suffix never exercises. *)
Theorem drt_frame_changed_cut:
  drt_replay offer (drt_frame_archive propose) headSlots s headDonors = SOME (prefixFacts,m) /\
  drt_replay offer (drt_frame_archive propose) tailSlots m tailDonors = SOME (tail,u) ==>
  ((drt_replay offer (drt_frame_live beforeCut propose) headSlots s headDonors = SOME (prefixFacts,m) /\
    drt_replay offer (drt_frame_live afterCut propose) tailSlots m tailDonors = SOME (tail,u)) <=>
      set prefixFacts SUBSET set beforeCut /\ set tail SUBSET set afterCut) /\
  (drt_replay offer (drt_frame_live afterCut propose) (headSlots ++ tailSlots) s
       (headDonors ++ tailDonors) = SOME (prefixFacts ++ tail,u) <=>
      set prefixFacts SUBSET set afterCut /\ set tail SUBSET set afterCut)
Proof
  strip_tac >>
  `LENGTH headDonors = LENGTH headSlots` by metis_tac[drt_length] >>
  `drt_replay offer (drt_frame_archive propose) (headSlots ++ tailSlots) s
     (headDonors ++ tailDonors) = SOME (prefixFacts ++ tail,u)`
     by (asm_simp_tac bool_ss [drt_append] >> metis_tac[]) >>
  simp[drt_frame_history,UNION_SUBSET]
QED
