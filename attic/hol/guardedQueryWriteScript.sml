Theory guardedQueryWrite
Ancestors foliationSettlement regraftGuard fiberEvidence scopedOperationProgram
          derivedQueryLexical residentExpr residentSource frontierReplay numpair list option pair arithmetic

(* The source and root are values, not hash axioms. The root includes its
   typed argument. External rebinding advances the interpretation generation.
   The ordinary execution ticket may advance while this identity persists. *)
Datatype:
  gqw_pin = GQWAt num num 'source 'root num
End

Datatype:
  gqw_verdict = GQWGate num | GQWIdentity | GQWSurvey | GQWOpen |
                GQWFalse | GQWIllTyped | GQWWrite num
End

Definition gqw_query_def:
  gqw_query SOFault = GQWIllTyped /\
  gqw_query (SORequest name A B arg cells facts tail) = GQWOpen /\
  gqw_query (SOValue A word) =
    if A <> SOPair SOBool SONat \/ ~so_value A word then GQWIllTyped
    else if nfst word = 1 then GQWWrite (nsnd word) else GQWFalse
End

Theorem gqw_payload_exact:
  (gqw_query result = GQWWrite n) <=> result = SOValue (SOPair SOBool SONat) (npair 1 n)
Proof
  Cases_on `result` >> simp[gqw_query_def] >>
  rw[] >> gvs[so_value_def] >> metis_tac[npair,nfst_npair,nsnd_npair,DECIDE “1 <= 1”]
QED

(* The consumed mutable publications are checked at this owner transaction.
   A row that the query never read is absent. A missing entry and a new
   ticket on the same owner both fail the particular old obligation. *)
Definition gqw_current_def:
  gqw_current lookup used <=> EVERY (λ(k,t). lookup k = SOME t) used
End

Definition gqw_decide_def:
  gqw_decide gate frozen at lookup used query =
    if gate <> 0 then GQWGate gate
    else if frozen <> at then GQWIdentity
    else if ~gqw_current lookup used then GQWSurvey
    else gqw_query query
End

(* The successful write seals its original and current query tickets, the
   reached mutable warrants and actual derivation with its chosen payload.
   The regraft primitive separately checks the captured write epoch, object
   version and current all/any evidence. *)
Definition gqw_run_def:
  gqw_run mode ds facts (frozen,start,cap,base) (at,finish,used,derivation,query)
          lookup token active (version,old,archive) =
    let code = regraft_fiber mode ds facts cap token base version active;
        choice = gqw_decide code frozen at lookup used query
    in (choice,case choice of
      GQWWrite n =>
        let sealed = (frozen,start,finish,used,derivation,n)::archive in
        regraft_step cap token base active (evidence_ready mode ds facts)
                     n (version,old,sealed)
    | _ => (version,old,archive))
End

Theorem gqw_decide_exact:
  (gqw_decide code frozen at lookup used query = GQWWrite n) <=>
  code = 0 /\ frozen = at /\
  (!k t. MEM (k,t) used ==> lookup k = SOME t) /\
  query = SOValue (SOPair SOBool SONat) (npair 1 n)
Proof
  simp[gqw_decide_def,gqw_current_def,EVERY_MEM,FORALL_PROD] >>
  rw[] >> gvs[gqw_payload_exact] >> metis_tac[]
QED

(* wire_settlement in cake/vatWireScript.sml returns this decision word
   followed by the same demand mask for a well-formed opcode 12 packet. *)
Theorem gqw_packet_decision:
  regraft_fiber (mode = 0n) ds facts cap token base ver active =
  regraft_decision cap token base ver active
    (if mode = 0 then ~MEM 0 (demand_mask ds facts) else MEM 1 (demand_mask ds facts))
Proof
  `EVERY (λv. v = 1) (demand_mask ds facts) <=> ~MEM 0 (demand_mask ds facts)`
    by (Induct_on `ds` >> simp[demand_mask_def] >>
        Cases_on `demand_supported facts h` >> fs[demand_mask_def]) >>
  Cases_on `mode = 0` >> simp[regraft_fiber_def,evidence_ready_def]
QED

Theorem gqw_joint_readiness:
  (FST (gqw_run mode ds facts (frozen,start,[w;a;k;e],base)
       (at,finish,used,deriv,query) lookup [v;b;j;g] active (ver,old,archive)) = GQWWrite n) <=>
  w = v /\ a = b /\ k = j /\ e = g /\ active /\ base = ver /\
  (if mode then (!d. MEM d ds ==> ?f. MEM f facts /\ matches_demand d f)
   else (?d f. MEM d ds /\ MEM f facts /\ matches_demand d f)) /\
  frozen = at /\ (!key ticket. MEM (key,ticket) used ==> lookup key = SOME ticket) /\
  query = SOValue (SOPair SOBool SONat) (npair 1 n)
Proof simp[gqw_run_def,gqw_decide_exact,regraft_fiber_exact,CONJ_ASSOC]
QED

Theorem gqw_write_and_seal:
  (gqw_run mode ds facts (frozen,start,cap,base) (at,finish,used,deriv,query)
     lookup token active (ver,old,archive) =
     (GQWWrite n,(SUC ver,n,(frozen,start,finish,used,deriv,n)::archive))) <=>
  gqw_decide (regraft_fiber mode ds facts cap token base ver active)
      frozen at lookup used query = GQWWrite n
Proof
  simp[gqw_run_def] >>
  Cases_on `gqw_decide (regraft_fiber mode ds facts cap token base ver active)
                        frozen at lookup used query` >> simp[] >>
  fs[gqw_decide_exact,regraft_fiber_def,regraft_step_def]
QED

Theorem gqw_nonwrite_unchanged:
  (!n. q <> GQWWrite n) /\
  FST (gqw_run mode ds facts (frozen,start,cap,base) (at,finish,used,deriv,query)
       lookup token active (ver,old,archive)) = q ==>
  SND (gqw_run mode ds facts (frozen,start,cap,base) (at,finish,used,deriv,query)
       lookup token active (ver,old,archive)) = (ver,old,archive)
Proof
  simp[gqw_run_def] >> Cases_on `q` >> simp[] >> metis_tac[]
QED

Theorem gqw_no_value_no_write:
  (!n. query <> SOValue (SOPair SOBool SONat) (npair 1 n)) ==>
  SND (gqw_run mode ds facts (pin,start,cap,base) (at,finish,used,deriv,query)
       lookup token active (ver,old,archive)) = (ver,old,archive)
Proof
  strip_tac >> irule gqw_nonwrite_unchanged >>
  qexists_tac `gqw_decide (regraft_fiber mode ds facts cap token base ver active)
                               pin at lookup used query` >>
  simp[gqw_run_def,gqw_decide_exact] >> metis_tac[]
QED

Theorem gqw_op12_has_priority:
  regraft_fiber mode ds facts cap token base ver active = code /\ code <> 0 ==>
  gqw_run mode ds facts (pin,start,cap,base) (at,finish,used,deriv,query)
    lookup token active (ver,old,archive) = (GQWGate code,(ver,old,archive))
Proof simp[gqw_run_def,gqw_decide_def]
QED

Theorem gqw_revocation_precedes_query:
  !edits. let law = run_policy (F::edits) (e,had) in
    gqw_run mode ds facts (pin,start,[w;a;k;e],base) (at,finish,used,deriv,query)
      lookup [w;a;k;FST law] (SND law) (ver,old,archive) =
        (GQWGate 2,(ver,old,archive))
Proof
  simp[gqw_run_def,regraft_fiber_def,revoked_never_resurrects,regraft_decision_def,
       policy_generation,gqw_decide_def]
QED

(* The original query branch can be renewed and later point to identical
   source, root and interpretation data. Once its binding changes, returning
   to these bytes leaves the incremented generation visible. *)
Theorem gqw_rebinding_stays_stale:
  gqw_decide 0 (GQWAt world branch src root gen)
    (GQWAt world branch src root (gen + SUC edits)) lookup used query = GQWIdentity
Proof simp[gqw_decide_def]
QED

Theorem gqw_reached_survey_only:
  (!k t. MEM (k,t) used ==> (before k = SOME t <=> after k = SOME t)) ==>
  gqw_decide code frozen at before used query = gqw_decide code frozen at after used query
Proof simp[gqw_decide_def,gqw_current_def,EVERY_MEM,FORALL_PROD] >> metis_tac[]
QED

(* A genuine open root calls one typed primitive and returns its two leaves.
   The caller sees the same pending source on both histories at capture. *)
Definition gqw_source_def:
  gqw_source = SOPerform 5 SONat (SOPair SOBool SONat) (SOExpr 0 [SOLit 0])
                 (SOReturn (SOPair SOBool SONat) (SOExpr 0 [SOCell 0; SOCell 1]))
End

Theorem gqw_source_waits:
  gqw_query (so_run [] [] [] gqw_source) = GQWOpen
Proof EVAL_TAC
QED

Theorem gqw_source_replies:
  !n. so_run [] [] [(npair 1 n,[])] gqw_source = SOValue (SOPair SOBool SONat) (npair 1 n) /\
      so_run [] [] [(npair 0 n,[])] gqw_source = SOValue (SOPair SOBool SONat) (npair 0 n)
Proof
  simp[so_run_def,gqw_source_def,so_run_with_def,so_read_def,so_terms_def,so_lower_def,
       so_env_def,so_cell_def,so_one_def,so_take_def,so_leaves_def,so_value_def,
       so_scoped_def,so_capture_def,so_bind_expression_def,interpret_def] >>
  EVAL_TAC >> simp[]
QED

(* The pending residual is actually reachable under a physical cut. Presenting
   an answer at its typed key advances exactly once and records that read. *)
Theorem gqw_physical_cut:
  let key = (5,SONat,SOPair SOBool SONat,0);
      s = so_run [] [] [] gqw_source
  in af_walk (dql_step so_terms) db 1 s =
     case db key of NONE => ([],s) |
       SOME a => ([(key,a)],so_run [] [] [(a,[])] gqw_source)
Proof
  pure_rewrite_tac[DECIDE “1 = SUC 0”,af_walk_def] >>
  Cases_on `db (5,SONat,SOPair SOBool SONat,0)` >>
  simp[gqw_source_def,so_run_def,so_run_with_def,so_read_def,so_terms_def,so_lower_def,
       so_env_def,so_cell_def,so_one_def,so_take_def,so_leaves_def,
       so_value_def,so_scoped_def,so_capture_def,so_bind_expression_def,
       interpret_def,dql_step_def,af_transition_def,af_walk_def] >>
  IF_CASES_TAC >> simp[]
QED

(* Identify the query result with its actual primitive-read derivation. A
   trusted interpretation supplies the mutable references reached by that
   query, including any pending read counted by that implementation. *)
Definition gqw_reopen_def:
  gqw_reopen mode ds facts snap qw branch source root gen finish used enter budget db
             lookup token active state =
    let (p,cells,rows) = enter source root;
        (t,u) = af_walk (dql_step so_terms) db budget (so_run cells rows [] p) in
      gqw_run mode ds facts snap
        (GQWAt qw branch source root gen,finish,used t u,t,u) lookup token active state
End

Theorem gqw_readback_source:
  af_walk (dql_step so_terms) db budget (so_run cells rows [] p) = (t,u) ==>
  so_run cells rows (dql_answers t) p = u /\ af_valid db t
Proof
  strip_tac >>
  `af_run (dql_step so_terms) db (so_run cells rows [] p) t u`
    by metis_tac[af_walk_sound] >>
  fs[af_run_def,so_run_def] >> imp_res_tac dql_follow >> fs[]
QED

Theorem gqw_reopen_exact:
  enter source root = (p,cells,rows) /\
  af_walk (dql_step so_terms) db budget (so_run cells rows [] p) = (t,u) ==>
  ((FST (gqw_reopen mode ds facts (frozen,start,cap,base) qw branch source root gen
       finish used enter budget db lookup token active (ver,old,archive)) = GQWWrite n) <=>
    regraft_fiber mode ds facts cap token base ver active = 0 /\
    frozen = GQWAt qw branch source root gen /\
    (!key ticket. MEM (key,ticket) (used t u) ==> lookup key = SOME ticket) /\
    so_run cells rows (dql_answers t) p = SOValue (SOPair SOBool SONat) (npair 1 n))
Proof
  strip_tac >> imp_res_tac gqw_readback_source >>
  simp[gqw_reopen_def,gqw_run_def,gqw_decide_exact]
QED

Theorem gqw_stale_survey_refuses:
  MEM (key,issued) used /\ lookup key <> SOME issued /\
  regraft_fiber mode ds facts cap token base ver active = 0 ==>
  gqw_run mode ds facts (pin,start,cap,base) (pin,finish,used,deriv,query)
    lookup token active (ver,old,archive) = (GQWSurvey,(ver,old,archive))
Proof
  strip_tac >>
  `~gqw_current lookup used` by (simp[gqw_current_def,EVERY_MEM,FORALL_PROD] >> metis_tac[]) >>
  simp[gqw_run_def,gqw_decide_def]
QED

Theorem gqw_costep_conflict:
  gqw_run mode ds facts (pin,start,[w;a;k;e],ver) (at,finish,used,deriv,query)
    lookup [w;a;k;e] T (SUC ver,value,journal) = (GQWGate 3,(SUC ver,value,journal))
Proof
  simp[gqw_run_def,regraft_fiber_def,regraft_decision_def,gqw_decide_def]
QED

(* Both hypothetical futures start at the same open screenshot and write
   version. Each can subsequently receive a different typed payload and a
   current survey warrant. Sequentializing their writes is ruled out above. *)
Theorem gqw_same_capture_open_branches:
  let pin = GQWAt qw branch gqw_source (method,argument) gen;
      token = [owner;actor;key;epoch];
      snap = (pin,initial,token,ver);
      pending = so_run [] [] [] gqw_source;
      respond = (λbit n. so_run [] [] [(npair bit n,[])] gqw_source);
      run = (λfinish ticket proof query.
        gqw_run T [] [] snap (pin,finish,[(survey,ticket)],proof,query)
          (λk. if k = survey then SOME ticket else NONE) token T (ver,old,archive))
  in run initial expected citation pending = (GQWOpen,(ver,old,archive)) /\
     run l tl pl (respond 0 n) = (GQWFalse,(ver,old,archive)) /\
     run l tl pl (respond 1 n) =
       (GQWWrite n,(SUC ver,n,(pin,initial,l,[(survey,tl)],pl,n)::archive)) /\
     run r tr pr (respond 1 m) =
       (GQWWrite m,(SUC ver,m,(pin,initial,r,[(survey,tr)],pr,m)::archive))
Proof
  simp[gqw_run_def,gqw_decide_def,gqw_current_def,gqw_source_waits,gqw_source_replies,
       regraft_fiber_def,regraft_step_def,regraft_decision_def,evidence_ready_def,demand_mask_def,
       gqw_query_def,so_value_def]
QED

val _ = List.app (fn (name,th) => if null (hyp th) then () else raise Fail name)
  (DB.thms "guardedQueryWrite");
