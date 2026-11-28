Theory transportPolicy
Ancestors
  witnessTransport commonWitness list

(* select is the resident's donor decision at this cut for this witness.
   Only an exact archived case can discharge a selected premise. Each
   occurrence in the target costs one row when sent in a residual batch. *)
Definition policy_debt_def:
  policy_debt select archive rows = transport_debt (FILTER select archive) rows
End

Definition refresh_rows_def:
  refresh_rows broad narrow archive (rows:(num # num list) list) =
    FILTER (λrow. MEM row archive ∧ broad row ∧ ¬narrow row) rows
End

Definition serviceable_def:
  serviceable available select archive rows =
    EVERY available (policy_debt select archive rows)
End

Theorem policy_debt_exact:
  !rows. policy_debt select archive rows =
    FILTER (λrow. ¬MEM row archive ∨ ¬select row) rows
Proof
  Induct >> simp[policy_debt_def,transport_debt_def,MEM_FILTER] >>
  rw[] >> fs[policy_debt_def,transport_debt_def,MEM_FILTER]
QED

(* A broader donor policy can only delete requests. This equality keeps
   the original order and multiplicity, including repeated target rows. *)
Theorem broader_debt_filter:
  (!r. narrow r ==> broad r) ==>
  !rows. policy_debt broad archive rows =
    FILTER (λr. ¬MEM r archive ∨ ¬broad r) (policy_debt narrow archive rows)
Proof
  strip_tac >> Induct >> simp[policy_debt_exact] >> rw[] >>
  fs[policy_debt_exact] >> metis_tac[]
QED

Theorem exact_refresh_cost:
  (!r. narrow r ==> broad r) ==>
  !rows. LENGTH (policy_debt narrow archive rows) =
    LENGTH (policy_debt broad archive rows) + LENGTH (refresh_rows broad narrow archive rows)
Proof
  strip_tac >> Induct >> simp[policy_debt_exact,refresh_rows_def] >>
  rw[] >> fs[policy_debt_exact,refresh_rows_def] >> metis_tac[]
QED

Theorem policy_frontier_service:
  serviceable available select archive rows <=>
    !r. MEM r rows /\ (~MEM r archive \/ ~select r) ==> available r
Proof
  simp[serviceable_def,policy_debt_exact,EVERY_MEM,MEM_FILTER] >> metis_tac[]
QED

(* A successful broader policy stalls under the narrower one precisely
   when it declines an archived case whose remote provider is unavailable.
   'available' is an external premise about a particular provider and cut. *)
Theorem restrictive_policy_stalls_iff:
  (!r. narrow r ==> broad r) /\ serviceable available broad archive rows ==>
  (~serviceable available narrow archive rows <=>
    ?r. MEM r (refresh_rows broad narrow archive rows) /\ ~available r)
Proof
  simp[refresh_rows_def,policy_frontier_service,MEM_FILTER] >> metis_tac[]
QED

Theorem offline_needs_no_batch:
  serviceable (λr. F) select archive rows <=> policy_debt select archive rows = []
Proof
  simp[serviceable_def] >> Cases_on `policy_debt select archive rows` >> simp[]
QED

Theorem acceptance_independent_of_selection:
  common_value archive w ==>
    (common_value (policy_debt select archive rows) w <=> common_value rows w)
Proof
  simp[common_value_exact,policy_debt_def,debt_exact,MEM_FILTER] >> metis_tac[]
QED

Theorem explicit_refresh_costs_contact:
  let src = [(19n,[3n]);(4,[3;8])] in
  let dst = REVERSE src in
   common_value dst 3 /\ policy_debt (λr. T) src dst = [] /\
   policy_debt (λr. FST r <> 19) src dst = [(19,[3])] /\
   serviceable (λr. F) (λr. T) src dst /\ ~serviceable (λr. F) (λr. FST r <> 19) src dst
Proof
  EVAL_TAC
QED

val _ = List.app (fn (name,th) => if null (hyp th) then () else raise Fail name)
  (DB.thms "transportPolicy");
