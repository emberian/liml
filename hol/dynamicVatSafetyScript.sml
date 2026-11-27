Theory dynamicVatSafety
Ancestors
  dynamicVatModel residentDynamics vatReceiptContext witnessHole commonWitness regraftGuard list option pair

Theorem vat_ask_journals_exact_residual:
  let debt = transport_debt (archived_rows w s.proof_log) rows in
  debt <> [] /\ supply s.present_cut debt w = SOME (issued,proof) ==>
    ((?i. SND (request_here supply replay s rows w) = Granted w i) <=>
       issued = s.present_cut /\ replay ([s.present_cut],debt) w proof /\ common_value debt w)
Proof
  simp[LET_THM] >> strip_tac >>
  Cases_on `issued = s.present_cut` >>
  Cases_on `replay ([s.present_cut],transport_debt (archived_rows w s.proof_log) rows) w proof` >>
  Cases_on `common_value (transport_debt (archived_rows w s.proof_log) rows) w` >>
  gvs[request_here_def,return_guard_def,common_decision_def,admit_node_def,receipt_witness_def]
QED

Theorem admit_node_checks[local]:
  checks_receipts replay [] s.proof_log /\ node_ok replay s.proof_log th ==>
    checks_receipts replay [] (FST (admit_node s th)).proof_log
Proof
  simp[admit_node_def,check_receipt_splice,checks_receipts_def]
QED

Theorem join_keeps_context[local]:
  checks_receipts replay [] s.proof_log ==>
  checks_receipts replay [] (FST (join_here s rows w)).proof_log
Proof
  strip_tac >> simp[join_here_def] >> IF_CASES_TAC >> simp[] >>
  Cases_on `row_projection w s.proof_log rows` >> simp[] >>
  irule admit_node_checks >> simp[] >> metis_tac[current_compose_admissible]
QED

Theorem ask_keeps_context[local]:
  checks_receipts replay [] s.proof_log ==>
  checks_receipts replay [] (FST (request_here supply replay s rows w)).proof_log
Proof
  strip_tac >> simp[request_here_def] >> IF_CASES_TAC
  >- simp[join_keeps_context] >>
  Cases_on `supply s.present_cut (transport_debt (archived_rows w s.proof_log) rows) w` >>
  simp[] >> PairCases_on `x` >> simp[] >> IF_CASES_TAC >> simp[] >>
  irule admit_node_checks >> gvs[node_ok_def,return_guard_def] >>
  BasicProvers.every_case_tac >> gvs[]
QED

Theorem vat_effect_preserves_proof_context:
  checks_receipts replay [] s.proof_log ==>
  checks_receipts replay [] (FST (vat_effect chart supply replay s cmd arg)).proof_log
Proof
  strip_tac >> Cases_on `cmd` >> simp[vat_effect_def] >>
  BasicProvers.every_case_tac >> gvs[join_keeps_context,ask_keeps_context,vat_write_def] >>
  BasicProvers.every_case_tac >> gvs[]
QED

Theorem dyn_state_invariant:
  (!s c x. P s ==> P (FST (H s c x))) ==>
  !p env s tr dst r. P s /\ drun H p env s tr dst r ==> P dst
Proof
  strip_tac >> Induct
  >- (rw[drun_def,dexec_def] >> gvs[])
  >- (rw[drun_def,dexec_def] >> BasicProvers.every_case_tac >> gvs[] >>
      Cases_on `H s d x` >> gvs[] >> metis_tac[FST])
  >- (rw[drun_def,dexec_def] >> gvs[])
  >- (rw[run_alt] >> metis_tac[])
  >> (rw[run_bind] >> metis_tac[])
QED

(* A proof context can cross any resident run, including a blocked run.
   Its old addresses keep both their original statements and their premises. *)
val vat_invariant = Q.INST_TYPE [`:'a` |-> `:proof_vat`] dyn_state_invariant;

Theorem every_resident_run_preserves_derivations:
  checks_receipts replay [] s.proof_log /\
  drun (vat_effect chart supply replay) p env s tr dst r ==>
  checks_receipts replay [] dst.proof_log
Proof
  strip_tac >>
  mp_tac (Q.INST [`P` |-> `\s:proof_vat. checks_receipts replay [] s.proof_log`,
                  `H` |-> `vat_effect chart supply replay`] vat_invariant) >>
  simp[vat_effect_preserves_proof_context] >> metis_tac[]
QED

Theorem every_resident_run_has_sound_receipts:
  checks_receipts replay [] s.proof_log /\
  drun (vat_effect chart supply replay) p env s tr dst r ==>
  good_proofs dst.proof_log
Proof
  metis_tac[every_resident_run_preserves_derivations,closed_context_sound]
QED

Theorem append_keeps_receipt[local]:
  oEL i ctx = SOME th ==> oEL i (ctx ++ more) = SOME th
Proof
  simp[oEL_THM] >> rpt IF_CASES_TAC >> gvs[listTheory.EL_APPEND_EQN]
QED

Theorem primitive_receipt_weakening:
  oEL i s.proof_log = SOME th ==>
  oEL i (FST (vat_effect chart supply replay s cmd arg)).proof_log = SOME th
Proof
  strip_tac >> Cases_on `cmd` >>
  simp[vat_effect_def] >> BasicProvers.every_case_tac >>
  gvs[request_here_def,join_here_def,vat_write_def,admit_node_def] >>
  BasicProvers.every_case_tac >>
  gvs[join_here_def,admit_node_def,append_keeps_receipt] >>
  BasicProvers.every_case_tac >> gvs[admit_node_def,append_keeps_receipt]
QED

Theorem archived_proof_survives_every_run:
  oEL i s.proof_log = SOME th /\
  drun (vat_effect chart supply replay) p env s tr dst r ==>
  oEL i dst.proof_log = SOME th
Proof
  strip_tac >>
  mp_tac (Q.INST [`P` |-> `\s:proof_vat. oEL i s.proof_log = SOME th`,
                  `H` |-> `vat_effect chart supply replay`] vat_invariant) >>
  simp[primitive_receipt_weakening] >> metis_tac[]
QED

val _ = List.app (fn (n,th) => if null (hyp th) then () else raise Fail n)
  (DB.thms "dynamicVatSafety");
