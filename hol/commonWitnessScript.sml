Theory commonWitness
Ancestors
  fiberEvidence list pair

(* A case contains its stable member ID and its finite acceptable outputs.
   Membership is checked separately for every case in this class. *)
Definition common_value_def:
  common_value (cases:(num # num list) list) (w:num) =
    EVERY (\entry. MEM w (SND entry)) cases
End

(* The receiving world constructs the current scope. The certified scope
   names the claim established by the proof service. A live hole represents
   an inhabited observation class. *)
Definition common_decision_def:
  common_decision (current:num list) (certified:num list) cases w =
    if current <> certified then 1n
    else if cases = [] then 2
    else if common_value cases w then 0 else 3
End

Theorem common_value_exact:
  common_value cases w <=> !id choices. MEM (id,choices) cases ==> MEM w choices
Proof
  simp[common_value_def,EVERY_MEM,FORALL_PROD]
QED

Theorem common_decision_exact:
  (common_decision current certified cases w = 0 <=>
   current = certified /\ cases <> [] /\
   !id choices. MEM (id,choices) cases ==> MEM w choices)
Proof
  rw[common_decision_def,common_value_exact] >> fs[]
QED

Theorem wrong_scope_refused:
  current <> certified ==> common_decision current certified cases w = 1
Proof
  simp[common_decision_def]
QED

Theorem empty_class_refused:
  common_decision scope scope [] w = 2
Proof
  simp[common_decision_def]
QED

Theorem unsupported_iff_countercase:
  (common_decision current certified cases w = 3 <=>
   current = certified /\ ?id choices. MEM (id,choices) cases /\ ~MEM w choices)
Proof
  Cases_on `current = certified` >> Cases_on `cases = []` >>
  Cases_on `common_value cases w` >> gvs[common_decision_def] >>
  fs[common_value_exact] >> metis_tac[]
QED

Theorem value_on_merge:
  common_value (left ++ right) w <=> common_value left w /\ common_value right w
Proof
  simp[common_value_def,EVERY_APPEND]
QED

(* A previously accepted value needs a new acceptance test exactly on
   fresh or changed case contracts. Literal retention can save rechecking
   that case even if a different member changed or disappeared. The new
   scope is used for recertification; the old proof keeps its old scope. *)
Theorem recertify_after_change:
  common_decision old old previous w = 0 ==>
  (common_decision fresh fresh current w = 0 <=>
   current <> [] /\ !id choices. MEM (id,choices) current /\
     ~MEM (id,choices) previous ==> MEM w choices)
Proof
  simp[common_decision_exact] >> metis_tac[]
QED

(* A one-class instance of the observer-section law, with no historical
   witness pins. Requiring agreement with a pinned output at a case
   amounts to imposing a singleton acceptable-output contract. *)
Theorem finite_class_witness_at:
  common_value cases w <=>
    witness_at (\x:unit. F) (\x:unit. ()) (\x:unit. 0)
      (\row. MEM row cases) (\row:(num # num list). ())
      (\row v. MEM v (SND row)) () w
Proof
  simp[common_value_def,EVERY_MEM,witness_at_def]
QED

Theorem merged_hole_without_common_value:
  (EVERY (\row:num # num list. ?w. MEM w (SND row)) [(1,[7]);(2,[8])]) /\
  !w. common_decision scope scope [(1,[7]);(2,[8])] w = 3
Proof
  simp[common_decision_def,common_value_def] >> metis_tac[DECIDE ``7n <> 8``]
QED

Theorem common_value_is_one_for_both:
  common_decision scope scope [(1,[7;9]);(2,[8;9])] w = 0 <=> w = 9
Proof
  simp[common_decision_def,common_value_def] >> metis_tac[DECIDE ``7n <> 8``]
QED

val _ = List.app (fn (n,th) => if null (hyp th) then () else raise Fail n)
  (DB.thms "commonWitness");
