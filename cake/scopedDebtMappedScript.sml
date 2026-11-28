Theory scopedDebtMapped
Ancestors scopedDebtCandle commonWitnessInterpretation commonWitnessOptionMap
          commonWitnessTableMap commonWitnessMapDebt receiptExchange regraftGuard receiptCells
          commonWitness vatTranslation residentCalculus calculusWire ml_translator list pair

(* An actual target row can project a source theorem through any word
   interpretation, including an interpretation that identifies distinct
   numerals. Its destination may bind a different scope and event name. *)
Theorem sdm_sequent:
  cwt_valid src dst f /\ cwi_sequent read os oname src w ==>
    cwi_sequent read ns nname dst w
Proof
  simp[cwt_valid_exact,cwi_membership] >> rpt strip_tac >>
  `?j. j < LENGTH dst /\ EL j dst = (e,opts)` by metis_tac[MEM_EL] >>
  qpat_x_assum `!j. j < LENGTH dst ==> _` (qspec_then `j` mp_tac) >> simp[] >> strip_tac >>
  qabbrev_tac `i = FST (EL j f)` >>
  Cases_on `EL i src` >> gvs[] >>
  metis_tac[MEM_EL,cwi_offers]
QED

(* The receiver already has its own issued job, scope, candidate, rights,
   and expected version. Only the reply's positions and proof identifier
   are installed in that job. The receiving verifier authenticates the
   freshly exported sequent at those exact inputs. *)
Definition sdm_answer_def:
  sdm_answer target js eid = target with <|selections := js; proof_id := eid|>
End
Triviality sdm_installable:
  valid_picks w ks dst /\ dst <> [] /\ target.scope = scope /\
  target.cases = dst /\ target.candidate = w ==>
  (sdc_valid local scope dst w (sdm_answer target ks eid) <=> local scope dst w ks eid)
Proof
  strip_tac >> `common_value dst w` by metis_tac[valid_picks_sound] >>
  simp[sdc_valid_exact,sdm_answer_def,common_decision_def]
QED
Theorem sdm_replay:
  sdc_valid donor old src w prior /\ cwt_valid src dst f /\ dst <> [] /\
  target.scope = scope /\ target.cases = dst /\ target.candidate = w ==>
  (sdc_valid local scope dst w (sdm_answer target (cwt_picks f prior.selections) eid) <=>
   local scope dst w (cwt_picks f prior.selections) eid)
Proof
  strip_tac >> irule sdm_installable >> simp[] >> irule cwt_transport >>
  qexists_tac `src` >> gvs[sdc_valid_exact]
QED
Triviality sdm_append:
  !ks rows. valid_picks w ks rows ==> !js dst. valid_picks w js dst ==>
    valid_picks w (ks ++ js) (rows ++ dst)
Proof Induct >> Cases_on `rows` >> simp[valid_picks_def]
QED
(* Receipt graph edges can select different prior jobs, each replayed at
   its own historical scope. Flattening here concatenates the row banks
   and pick vectors only after those replays, in the same order. *)
Theorem sdm_bundle:
  !jobs. EVERY (λj. sdc_valid (donor j) j.scope j.cases w j) jobs ==>
    valid_picks w (FLAT (MAP (λj. j.selections) jobs)) (FLAT (MAP (λj. j.cases) jobs))
Proof Induct >> simp[valid_picks_def] >> rpt strip_tac >> irule sdm_append >> gvs[sdc_valid_exact]
QED
Theorem sdm_mapped_receipts:
  EVERY (λj. sdc_valid (donor j) j.scope j.cases w j) jobs /\
  cwt_valid (FLAT (MAP (λj. j.cases) jobs)) dst f /\ dst <> [] /\
  target.scope = scope /\ target.cases = dst /\ target.candidate = w ==>
  let ks = cwt_picks f (FLAT (MAP (λj. j.selections) jobs)) in
  (sdc_valid local scope dst w (sdm_answer target ks eid) <=> local scope dst w ks eid)
Proof
  strip_tac >> simp[LET_THM] >> irule sdm_installable >> simp[] >>
  irule cwt_transport >> qexists_tac `FLAT (MAP (λj. j.cases) jobs)` >>
  simp[] >> irule sdm_bundle >> qexists_tac `donor` >> simp[]
QED
Theorem sdm_native_ground:
  sdc_valid donor old src w prior /\ cwt_valid src (rule (r,q,w)) f /\
  rule (r,q,w) <> [] /\ target.scope = scope (r,q,w) /\
  target.cases = rule (r,q,w) /\ target.candidate = w /\ ~MEM (r,q,w) fs ==>
  (AppReturns (LIST_TYPE NUM (17::rc_check_packet
     (sdc_install local scope rule (r,q,w) (sdm_answer target (cwt_picks f prior.selections) eid) fs)
     [] (RKnown r q w) (RGround (RLit r) (RLit q)))) vat_wire_v (LIST_TYPE NUM [1]) <=>
   local (scope (r,q,w)) (rule (r,q,w)) w (cwt_picks f prior.selections) eid)
Proof strip_tac >> simp[sdc_ground_exact] >> irule sdm_replay >> metis_tac[]
QED
Theorem sdm_authority:
  bx_enabled replay live grants store (sdm_answer target js eid) ==>
    SND (grants target.object_key) /\ FST (store target.object_key) = target.expected_version
Proof rw[bx_enabled_def,sdm_answer_def] >> gvs[regraft_decision_def,AllCaseEqs()]
QED

(* When a view grows, even a correct residual vector is usable only with
   an independently replayed event for its merged receiving statement. *)
Theorem sdm_delta_at_receiver:
  sdc_valid donor old src w prior /\ cwd_valid eligible src ds dst /\ dst <> [] /\
  target.scope = scope /\ target.cases = dst /\ target.candidate = w ==>
  ((?out. cwd_merge prior.selections ds fresh = SOME out /\
          sdc_valid local scope dst w (sdm_answer target out eid)) <=>
    valid_picks w fresh (cwd_debt ds dst) /\
    ?out. cwd_merge prior.selections ds fresh = SOME out /\ local scope dst w out eid)
Proof
  strip_tac >>
  `valid_picks w prior.selections src` by gvs[sdc_valid_exact] >>
  mp_tac (Q.INST [`ks` |-> `prior.selections`] (Q.SPECL [`ds`,`dst`,`fresh`] cwd_delta)) >>
  simp[] >> Cases_on `cwd_merge prior.selections ds fresh` >> simp[] >>
  simp[sdc_valid_exact,sdm_answer_def,common_decision_def] >> metis_tac[valid_picks_sound]
QED
