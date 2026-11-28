Theory scopedRepairAdmission
Ancestors receiptRepairPlan receiptRepairAntichain receiptRepairExecution scopedDebtMapped scopedDebtCandle
          scopedDebtScope commonWitness receiptCells receiptExchange receiptExchangeExecution regraftGuard vatTranslation
          residentCalculus calculusWire ml_translator list option pair

(* The historical subject and the receiving subject can have different
   owners, branches, images and rule descriptions. Their provider world,
   publication root and complete Ground triple must agree. A local grant
   can reject even a matching historical subject. *)
Definition rrs_provider_ground_def:
  rrs_provider_ground (SDSPin a b e im d pub fact rule)
    (SDSPin a' b' e' im' d' pub' fact' rule') <=>
    d = d' /\ pub = pub' /\ fact = fact'
End
Definition rrs_catalog_def:
  rrs_catalog image_key rule_key pins cases token =
    (sds_words image_key rule_key (pins token),cases token)
End
Definition rrs_allowed_def:
  rrs_allowed target pins grant token row <=>
    rrs_provider_ground target (pins token) /\ grant target token row
End
Theorem rrs_funding_worker:
  AppReturns (LIST_TYPE NUM (rrx_packet (rrf_plan options rows) bank)) vat_wire_v (LIST_TYPE NUM [1;1]) <=>
    ?routes. rrf_selected options bank rows routes
Proof
  mp_tac (Q.SPEC `rows` rrf_funds_exact) >> simp[rrx_worker_exact] >>
  Cases_on `rrp_authorizes (rrf_plan options rows) bank` >> gvs[]
QED
Theorem rrs_wrong_provider:
  (d <> d' \/ pub <> pub' \/ fact <> fact') /\
  pins k = SDSPin a' b' e' im' d' pub' fact' rule' ==>
  ~MEM (RRFOrigin k i js)
    (rrf_menu catalog (rrs_allowed (SDSPin a b e im d pub fact rule) pins grant) declared w row)
Proof simp[rrf_menu_exact,rrf_usable_def,rrs_allowed_def,rrs_provider_ground_def] >> metis_tac[]
QED
(* At this point the receiver has resolved each selected origin token
   to one actual receipt. The catalog and replay are owned by the receiver.
   A token naming a prospective donor case contributes a debt. One proof
   must pay all such debts for the same candidate and addressed selection. *)
Definition rrs_prior_def:
  rrs_prior verify catalog w archive routes <=>
    !k i js. MEM (RRFOrigin k i js) routes ==>
      sdc_valid (verify k) (FST (catalog k)) (SND (catalog k)) w (archive k)
End
Definition rrs_donor_def:
  rrs_donor replay address w routes rows response fresh <=>
    let debts = rrf_debts routes rows in
    if debts = [] then response = NONE /\ fresh = [] else
      ?j. response = SOME j /\ fresh = j.selections /\ sdc_valid replay (address routes) debts w j
End
Theorem rrs_prior_pinned:
  rrs_prior verify (rrs_catalog ik rk pins cases) w archive routes /\
  MEM (RRFOrigin k i js) routes ==>
  (archive k).scope = sds_words ik rk (pins k) /\ (archive k).cases = cases k /\
  (archive k).candidate = w /\
  verify k (sds_words ik rk (pins k)) (cases k) w (archive k).selections (archive k).proof_id
Proof
  strip_tac >> `sdc_valid (verify k) (sds_words ik rk (pins k)) (cases k) w (archive k)` by
    (fs[rrs_prior_def,rrs_catalog_def] >> metis_tac[]) >>
  metis_tac[sdc_scope_and_rules_pinned,sdc_valid_exact]
QED
Theorem rrs_realized_picks:
  rrf_selected (rrf_menu catalog eligible declared w) bank rows routes /\
  rrs_prior verify catalog w archive routes /\
  rrs_donor replay address w routes rows response fresh ==>
  ?out. rrf_merge (λk. (archive k).selections) routes fresh = SOME out /\ valid_picks w out rows
Proof
  strip_tac >>
  `rrf_source_picks catalog w (λk. (archive k).selections) routes` by
    (fs[rrs_prior_def,rrf_source_picks_def] >> metis_tac[sdc_valid_exact]) >>
  `valid_picks w fresh (rrf_debts routes rows)` by
    (fs[rrs_donor_def,LET_THM] >> Cases_on `rrf_debts routes rows = []` >>
     gvs[valid_picks_def,sdc_valid_exact]) >>
  drule_all rrf_merge_exact >> metis_tac[]
QED
(* A newly proven membership is visible to the deployed Ground check
   when the target owner accepts this particular assembled certificate.
   The original ticket, world, root, candidate, and table come from the
   owner's live job. Cleaning the grant menu cannot grant a database write. *)
Theorem rrs_native_ground:
  rrf_selected (rrf_menu catalog eligible declared w) bank (rule (r,q,w)) routes /\
  rrs_prior verify catalog w archive routes /\
  rrs_donor donor address w routes (rule (r,q,w)) response fresh /\
  rule (r,q,w) <> [] /\ target.scope = scope (r,q,w) /\
  target.cases = rule (r,q,w) /\ target.candidate = w /\ ~MEM (r,q,w) fs ==>
  ?out. rrf_merge (λk. (archive k).selections) routes fresh = SOME out /\
    (AppReturns (LIST_TYPE NUM (17::rc_check_packet
      (sdc_install local scope rule (r,q,w) (sdm_answer target out eid) fs)
      [] (RKnown r q w) (RGround (RLit r) (RLit q)))) vat_wire_v (LIST_TYPE NUM [1]) <=>
     local (scope (r,q,w)) (rule (r,q,w)) w out eid)
Proof
  strip_tac >> drule_all rrs_realized_picks >> strip_tac >> qexists_tac `out` >>
  `common_value (rule (r,q,w)) w` by metis_tac[valid_picks_sound] >>
  simp[sdc_ground_exact,sdc_valid_exact,sdm_answer_def,common_decision_def]
QED

(* Use the existing admission protocol on the reconstructed job. The target
   may have advanced or revoked a write after the bank was paid. Both the
   owner's observations and its current grant still enter this decision. *)
Theorem rrs_commit_exact:
  rrf_selected (rrf_menu catalog eligible declared w) bank target.cases routes /\
  rrs_prior verify catalog w archive routes /\
  rrs_donor donor address w routes target.cases response fresh /\
  target.candidate = w /\ target.cases <> [] /\ grants target.object_key = (v,a,k,e,active) ==>
  ?out. rrf_merge (λk. (archive k).selections) routes fresh = SOME out /\
    (bx_wire_enabled replay (λj. (target.scope,target.cases)) grants store (sdm_answer target out eid) <=>
      EVERY (λkv. SND (store (FST kv)) = SND kv) target.observations /\
      target.issuing_world = v /\ target.writer = a /\ target.object_key = k /\ target.grant_epoch = e /\
      active /\ target.expected_version = FST (store target.object_key) /\ replay (sdm_answer target out eid))
Proof
  strip_tac >> drule_all rrs_realized_picks >> strip_tac >> qexists_tac `out` >>
  `common_value target.cases w` by metis_tac[valid_picks_sound] >>
  simp[bx_admission_packets_exact,bx_enabled_def,bx_grants_def,sdm_answer_def,
       admit_regraft_iff,bx_claim_def,sdc_job_picks,common_decision_def]
QED
