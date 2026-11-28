Theory scopedDebtCandle
Ancestors
  scopedFamilyExecution calculusWire residentCalculus residentChecker receiptExchangeExecution witnessScope receiptCells commonWitness
  receiptExchange vatWire vatTranslation requestMoveExecution ml_translator list option pair

(* common-witness-v1 supplies one position per ordered case. These are the
   choices used by the existing Candle leaf to build its disjunction and
   select the corresponding scoped acceptance premise from the conjunction. *)
Triviality sdc_pick_relation:
  !rows ks. LIST_REL (λrow i. i < LENGTH (SND row) /\ EL i (SND row) = w) rows ks <=>
            valid_picks w ks rows
Proof Induct >> Cases_on `ks` >> simp[valid_picks_def,CONJ_ASSOC]
QED

Theorem sdc_job_picks:
  bx_picks job <=> valid_picks job.candidate job.selections job.cases
Proof simp[bx_picks_def,sdc_pick_relation]
QED

Triviality sdc_pick_complete:
  !rows. common_value rows w ==> ?ks. valid_picks w ks rows
Proof
  Induct >- (strip_tac >> qexists_tac `[]` >> simp[valid_picks_def]) >>
  gen_tac >> simp[Once common_value_def,MEM_EL] >> strip_tac >>
  `common_value rows w` by (pure_rewrite_tac [common_value_def,MEM_EL] >> first_assum ACCEPT_TAC) >>
  `?ks. valid_picks w ks rows` by metis_tac[] >>
  qexists_tac `n::ks` >> simp[valid_picks_def]
QED

Theorem sdc_picks_exist:
  !rows. (?ks. valid_picks w ks rows) <=> common_value rows w
Proof metis_tac[sdc_pick_complete,valid_picks_sound]
QED

(* The replay argument is supplied by the receiving service. Its input is
   the locally reconstructed scope, case table and candidate plus the donor
   positions and event identity. Acceptance of the donor's own replay is
   never a premise. Profile parsing and the kernel-export digest are the
   same external boundary as in bx_wire_claim. *)
Definition sdc_valid_def:
  sdc_valid verify scope rows w job <=>
    job.candidate = w /\
    bx_wire_claim (λj. verify scope rows w j.selections j.proof_id)
                  (λj. (scope,rows)) job
End

Theorem sdc_valid_exact:
  sdc_valid verify scope rows w job <=>
    verify scope rows w job.selections job.proof_id /\
    job.candidate = w /\ job.cases = rows /\ valid_picks w job.selections rows /\
    common_decision scope job.scope rows w = 0
Proof
  simp[sdc_valid_def,bx_checked_leaf_is_native,bx_claim_def,sdc_job_picks] >> metis_tac[]
QED

Theorem sdc_actual_worker:
  sdc_valid verify scope rows w job <=>
    verify scope rows w job.selections job.proof_id /\
    job.candidate = w /\ bx_picks job /\
    AppReturns (LIST_TYPE NUM (common_packet w (scope_words job.scope job.cases)
                   (scope_words scope rows) rows)) vat_wire_v (LIST_TYPE NUM [1;0])
Proof simp[sdc_valid_def,bx_wire_claim_def,worker_returns_exact] >> metis_tac[]
QED

Theorem sdc_scope_and_rules_pinned:
  sdc_valid verify scope rows w job ==> job.scope = scope /\ job.cases = rows /\
    rows <> [] /\ (!id allowed. MEM (id,allowed) rows ==> MEM w allowed)
Proof simp[sdc_valid_exact,common_decision_exact] >> metis_tac[]
QED

Theorem sdc_rule_change_rejects:
  scope <> scope' \/ rows <> rows' \/ w <> v ==>
    ~(sdc_valid donor scope rows w job /\ sdc_valid local scope' rows' v job)
Proof metis_tac[sdc_scope_and_rules_pinned,sdc_valid_exact]
QED

(* This gives the exact cost of an independent check at another custodian:
   once the finite claim is identical, every remaining premise is the
   receiver's own replay of this very transcript and event identity. *)
Theorem sdc_independent_replay:
  sdc_valid provider scope rows w job ==>
  (sdc_valid receiver scope rows w job <=> receiver scope rows w job.selections job.proof_id)
Proof simp[sdc_valid_exact] >> metis_tac[]
QED

(* The caller constructs scope and the active acceptance table from the
   requested ground. The host's authority to publish that particular fact
   is an independent condition of its admission protocol. *)
Definition sdc_install_def:
  sdc_install verify scope rule (r:num,q:num,w) job fs =
    if sdc_valid verify (scope (r,q,w)) (rule (r,q,w)) w job then fs ++ [(r,q,w)] else fs
End

Theorem sdc_ground_exact:
  AppReturns (LIST_TYPE NUM (17::rc_check_packet
      (sdc_install verify scope rule (r,q,w) job fs) [] (RKnown a b v)
      (RGround (RLit a) (RLit b)))) vat_wire_v (LIST_TYPE NUM [1]) <=>
  MEM (a,b,v) fs \/ ((a,b,v) = (r,q,w) /\ sdc_valid verify (scope (r,q,w)) (rule (r,q,w)) w job)
Proof
  pure_once_rewrite_tac [GSYM sfe_ground_def] >>
  simp[sfe_ground_exact,sdc_install_def] >> rw[] >> metis_tac[]
QED

Theorem sdc_independent_ground:
  ~MEM (r,q,w) fs /\ sdc_valid provider (scope (r,q,w)) (rule (r,q,w)) w job ==>
  (AppReturns (LIST_TYPE NUM (17::rc_check_packet (sdc_install receiver scope rule (r,q,w) job fs)
      [] (RKnown r q w) (RGround (RLit r) (RLit q)))) vat_wire_v (LIST_TYPE NUM [1]) <=>
   receiver (scope (r,q,w)) (rule (r,q,w)) w job.selections job.proof_id)
Proof simp[sdc_ground_exact] >> metis_tac[sdc_independent_replay]
QED

(* The per-case conclusion exported by wit_case has an arbitrary acceptance
   predicate depending on scope, row id and candidate. The receiver may
   instantiate that predicate only after establishing its row premises. *)
Theorem sdc_scoped_acceptance:
  sdc_valid verify scope rows w job ==>
  !accept id options. MEM (id,options) rows /\
    EVERY (accept scope id) options ==> accept scope id w
Proof simp[EVERY_MEM] >> metis_tac[sdc_scope_and_rules_pinned]
QED

(* The selected positions exhaust the finite logical content of a leaf.
   Issuing or authenticating a kernel event is an additional service step. *)
Theorem sdc_leaf_admissible_iff:
  common_decision scope offered rows w = 0 <=>
  scope = offered /\ rows <> [] /\ ?ks. valid_picks w ks rows
Proof rw[common_decision_def,sdc_picks_exist] >> gvs[]
QED
