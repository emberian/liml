Theory holeResident
Ancestors holeObservation holeResidual holeProtocol list

(* Certificate interface for an authored and subsequently specialized
   resident. The proof checker substitutes the compiled tree back into the
   user's original expression. *)
Theorem hpr_empty_cert:
  (!w. LENGTH w = n ==> ~permit w) ==> !w. ~hpo_possible n permit w
Proof simp[hpo_possible_def] >> metis_tac[]
QED

Theorem hpr_forced_cert:
  !src residual. src = residual ==>
  ((((LENGTH hit = n /\ permit hit) /\ hpo_observe channel residual hit = result) /\
   (!w. LENGTH w = n ==> permit w ==> hpo_observe channel residual w = result)) ==>
  hpo_possible n permit hit /\ hpo_observe channel src hit = result /\
    hpo_forces (hpo_possible n permit) (hpo_observe channel src) result)
Proof simp[hpo_possible_def,hpo_forces_def] >> metis_tac[]
QED

Theorem hpr_split_cert:
  !src residual. src = residual ==>
  (((LENGTH left = n /\ permit left) /\
    (LENGTH right = n /\ permit right) /\
     hpo_observe channel residual left <> hpo_observe channel residual right) ==>
   hpo_split (hpo_possible n permit) (hpo_observe channel src) left right)
Proof simp[hpo_possible_def,hpo_split_def]
QED
