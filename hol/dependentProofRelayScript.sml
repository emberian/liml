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
