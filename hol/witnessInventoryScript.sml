Theory witnessInventory
Ancestors
  commonWitness list pair option

(* The issuer's immutable inventory order is its choice of search policy.
   This definition models next(w for w in candidates if ...), or no reply
   value when no available candidate fills the nonempty class. *)
Definition inventory_witness_def:
  inventory_witness cases candidates =
    FIND (\w:num. cases <> [] /\ common_value cases w) candidates
End

Theorem search_order:
  inventory_witness cases [] = NONE /\
  (inventory_witness cases (w::ws) =
    if cases <> [] /\ common_value cases w then SOME w else inventory_witness cases ws)
Proof
  simp[inventory_witness_def,FIND_thm]
QED

Theorem inventory_acceptance:
  !pool. inventory_witness cases pool = SOME w ==>
     MEM w pool /\ common_decision scope scope cases w = 0
Proof
  Induct >> simp[search_order] >> rw[] >> gvs[common_decision_def]
QED

Theorem current_admissible[local]:
  common_decision scope scope cases w = 0 <=> cases <> [] /\ common_value cases w
Proof
  rw[common_decision_def] >> fs[]
QED

Theorem inventory_exhausted_exact:
  !pool. (inventory_witness cases pool = NONE <=>
    !w. MEM w pool ==> common_decision scope scope cases w <> 0)
Proof
  Induct >> simp[search_order,current_admissible,DISJ_IMP_THM,FORALL_AND_THM] >> rw[] >> fs[]
QED

Theorem inventory_choice_exact:
  (IS_SOME (inventory_witness cases pool) <=>
    ?w. MEM w pool /\ common_decision scope scope cases w = 0)
Proof
  simp[IS_SOME_EXISTS] >>
  Cases_on `inventory_witness cases pool` >>
  metis_tac[inventory_exhausted_exact,inventory_acceptance,NOT_SOME_NONE]
QED

Theorem first_admissible:
  !prefix. EVERY (\v. common_decision scope scope cases v <> 0) prefix /\
  common_decision scope scope cases w = 0 ==>
  inventory_witness cases (prefix ++ w::suffix) = SOME w
Proof
  Induct >> simp[search_order,current_admissible] >> rw[] >> gvs[current_admissible]
QED

(* One fully represented member suffices for completeness over all natural
   values. Every uniform answer must lie in that member's acceptance set.
   Otherwise an empty inventory result is only a fact about this issuer. *)
Theorem inventory_covers_one_member:
  MEM (id,choices) cases /\ (!v. MEM v choices ==> MEM v pool) ==>
  (IS_SOME (inventory_witness cases pool) <=> ?w. common_value cases w)
Proof
  simp[Q.INST [`scope` |-> `[]:num list`] inventory_choice_exact,common_decision_exact,common_value_exact] >>
  strip_tac >> `cases <> []` by (strip_tac >> gvs[]) >> metis_tac[]
QED

(* The option-valued section is an actual finite search at each observation,
   without a Hilbert-choice or skolemized witness oracle. *)
Theorem executable_response_per_observation:
  ((!obs. active obs ==> IS_SOME (inventory_witness (class_at obs) (available obs))) <=>
   !obs. active obs ==> ?w. MEM w (available obs) /\ class_at obs <> [] /\
       !id choices. MEM (id,choices) (class_at obs) ==> MEM w choices)
Proof
  simp[Q.INST [`scope` |-> `[]:num list`] inventory_choice_exact,common_decision_exact]
QED

Theorem inventory_limit_example:
  inventory_witness [(1,[7;9]);(2,[8;9])] [7;8] = NONE /\
  inventory_witness [(1,[7;9]);(2,[8;9])] [7;8;9] = SOME 9
Proof
  EVAL_TAC
QED

val _ = List.app (fn (n,th) => if null (hyp th) then () else raise Fail n)
  (DB.thms "witnessInventory");
