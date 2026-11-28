Theory dependentProofRelay
Ancestors dependentProofRepair commonWitness list pair

(* A publisher offers the scope, proof, and complete cases of a previously
   admitted claim. A current target premise may be borrowed from a distinct
   source at each row. Changed alternatives, even at the same event name,
   require new evidence under this exact-row transport. *)  
Definition dpr_row_supported_def:
  dpr_row_supported proved sources fact row <=>
    ?q cert. MEM (q,cert) sources /\ proved q cert /\ q.fact = fact /\
             MEM row q.contracts
End

Theorem dpr_relay_finite_judgment:
  (!q cert. proved q cert ==> dpr_guard digest replay (site q) (rules q) (needs q) q cert) /\
  target.contracts <> [] /\
  EVERY (dpr_row_supported proved sources target.fact) target.contracts ==>
  common_decision (dpr_words hash here target.fact) (dpr_words hash here target.fact)
                  target.contracts (dpr_value target.fact) = 0
Proof
  simp[common_decision_exact,EVERY_MEM,dpr_row_supported_def,dpr_admission_exact] >>
  metis_tac[]
QED

(* The aggregate can establish the finite membership part of the new
   judgment. All addressing, present authority, and target-graph replay
   obligations stay with the receiving vat. Old cut versions can differ. *)
Theorem dpr_relay_admission:
  (!q cert. proved q cert ==> dpr_guard digest replay (site q) (rules q) (needs q) q cert) /\
  target.contracts <> [] /\
  EVERY (dpr_row_supported proved sources target.fact) target.contracts ==>
  (dpr_guard hash verify here owner missing target graph <=>
    target.issued = here /\ MEM target.fact missing /\
    dpr_rule owner here target.fact = SOME target.contracts /\
    verify (dpr_words hash here target.fact) target.contracts (dpr_value target.fact) graph)
Proof
  strip_tac >>
  `common_decision (dpr_words hash here target.fact) (dpr_words hash here target.fact)
       target.contracts (dpr_value target.fact) = 0`
    by metis_tac[dpr_relay_finite_judgment] >>
  simp[dpr_guard_def] >> metis_tac[]
QED

Theorem dpr_relay_residual:
  MEM row (FILTER (λr. ~dpr_row_supported proved sources target.fact r) target.contracts) <=>
  MEM row target.contracts /\
    !q cert. MEM (q,cert) sources /\ proved q cert /\ q.fact = target.fact ==>
             ~MEM row q.contracts
Proof simp[MEM_FILTER,dpr_row_supported_def] >> metis_tac[]
QED

(* This is the exact query sent to the provider. Acceptance of covered
   rows follows from previously admitted source judgments, so checking the
   residual suffices, including when there is no new row to send. *)
Definition dpr_outstanding_def:
  dpr_outstanding proved sources target =
    FILTER (λrow. ~dpr_row_supported proved sources target.fact row) target.contracts
End

Theorem dpr_delta_membership:
  (!q cert. proved q cert ==> dpr_guard digest replay (site q) (rules q) (needs q) q cert) ==>
  (common_value target.contracts (dpr_value target.fact) <=>
   common_value (dpr_outstanding proved sources target) (dpr_value target.fact))
Proof
  simp[dpr_outstanding_def,common_value_exact,MEM_FILTER,dpr_admission_exact,
       dpr_row_supported_def] >> metis_tac[]
QED

Theorem dpr_delta_admission:
  let delta = dpr_outstanding proved sources target in
  (!q cert. proved q cert ==> dpr_guard digest replay (site q) (rules q) (needs q) q cert) /\
  target.contracts <> [] /\
  (delta = [] \/
    (replay_delta delta_scope delta (dpr_value target.fact) leaf /\
     common_decision delta_scope delta_scope delta (dpr_value target.fact) = 0)) ==>
  (dpr_guard hash verify here authority missing target graph <=>
     target.issued = here /\ MEM target.fact missing /\
     dpr_rule authority here target.fact = SOME target.contracts /\
     verify (dpr_words hash here target.fact) target.contracts (dpr_value target.fact) graph)
Proof
  simp_tac bool_ss [LET_THM] >> strip_tac >>
  `common_value (dpr_outstanding proved sources target) (dpr_value target.fact)`
    by metis_tac[common_decision_exact,common_value_exact,MEM] >>
  `common_value target.contracts (dpr_value target.fact)`
    by metis_tac[dpr_delta_membership] >>
  simp[dpr_admission_exact,GSYM common_value_exact] >> metis_tac[]
QED
