Theory witnessTransport
Ancestors
  commonWitness list pair pred_set option

(* An archived contract names its case and all alternatives in the order
   checked by its membership proof. Each archive is for a single witness.
   Its custodian must first admit the proofs and their issuing context. *)
Definition transport_mask_def:
  transport_mask (archive:(num # num list) list) target =
    MAP (\row. if MEM row archive then 1n else 0) target
End

Definition transport_debt_def:
  transport_debt (archive:(num # num list) list) target =
    FILTER (\row. ~MEM row archive) target
End

Definition transport_archive_def:
  transport_archive archive target = archive ++ transport_debt archive target
End

Theorem debt_exact:
  MEM row (transport_debt archive target) <=> MEM row target /\ ~MEM row archive
Proof
  simp[transport_debt_def,MEM_FILTER,CONJ_COMM]
QED

Theorem mask_at_case:
  !target n. n < LENGTH target ==>
    EL n (transport_mask archive target) = if MEM (EL n target) archive then 1 else 0
Proof
  simp[transport_mask_def,EL_MAP]
QED

Theorem mask_exact:
  LENGTH (transport_mask archive target) = LENGTH target /\
  (MEM 0 (transport_mask archive target) <=> ?row. MEM row (transport_debt archive target))
Proof
  Induct_on `target` >> simp[transport_mask_def,transport_debt_def] >>
  rw[] >> fs[transport_mask_def,transport_debt_def] >> metis_tac[]
QED

Theorem archive_exact:
  MEM row (transport_archive archive target) <=> MEM row archive \/ MEM row target
Proof
  simp[transport_archive_def,debt_exact] >> metis_tac[]
QED

Theorem debt_if_covered:
  (!row. MEM row target ==> MEM row archive) ==> transport_debt archive target = []
Proof
  Induct_on `target` >> fs[transport_debt_def] >> metis_tac[]
QED

Theorem transport_identity:
  transport_debt archive archive = [] /\ transport_archive archive archive = archive
Proof
  simp[debt_if_covered,transport_archive_def]
QED

Theorem regrade_or_reorder:
  set previous = set current /\ set previous SUBSET set archive ==>
    transport_debt archive current = []
Proof
  strip_tac >> irule debt_if_covered >> fs[EXTENSION,SUBSET_DEF] >> metis_tac[]
QED

Theorem fixed_witness_repair:
  common_value archive w ==>
    (common_value target w <=> common_value (transport_debt archive target) w)
Proof
  simp[common_value_exact,debt_exact] >> metis_tac[]
QED

Theorem archive_proof_invariant:
  common_value (transport_archive archive target) w <=>
  common_value archive w /\ common_value target w
Proof
  simp[common_value_exact,archive_exact] >> metis_tac[]
QED

Theorem repair_recovers_current_admission:
  common_value archive w ==>
    (common_decision scope scope target w = 0 <=>
       target <> [] /\ common_value (transport_debt archive target) w)
Proof
  Cases_on `target = []` >> rw[common_decision_def] >> metis_tac[fixed_witness_repair]
QED

Theorem debts_after_one_stop:
  !target. transport_debt (transport_archive archive via) target =
    FILTER (\row. ~MEM row via) (transport_debt archive target)
Proof
  Induct >> simp[transport_debt_def,archive_exact] >>
  rw[] >> fs[transport_debt_def,archive_exact]
QED

Theorem once_learned_survives_culling:
  MEM row (transport_archive archive first) ==>
  ~MEM row (transport_debt (transport_archive (transport_archive archive first) smaller) later)
Proof
  simp[debt_exact,archive_exact] >> metis_tac[]
QED

(* A scope check is required anew at each hop. Each successful hop also
   checks the delta for its fixed witness. The equations compose archives as
   data even when an intermediate class disappears from a later observer. *)
Definition transport_hop_def:
  transport_hop w archive target =
    if target <> [] /\ common_value (transport_debt archive target) w then
      SOME (transport_archive archive target)
    else NONE
End

Definition transport_route_def:
  transport_route w archive [] = SOME archive /\
  transport_route w archive (target::rest) =
    OPTION_BIND (transport_hop w archive target)
      (\next. transport_route w next rest)
End

Theorem transport_composes:
  !stages archive tail.
    transport_route w archive (stages ++ tail) =
    OPTION_BIND (transport_route w archive stages)
      (\intermediate. transport_route w intermediate tail)
Proof
  Induct >> simp[transport_route_def] >>
  rpt gen_tac >> Cases_on `transport_hop w archive h` >> simp[]
QED

Theorem route_archive_exact:
  !stages archive result. transport_route w archive stages = SOME result ==>
    !row. MEM row result <=> MEM row archive \/ ?stage. MEM stage stages /\ MEM row stage
Proof
  Induct >> simp[transport_route_def] >>
  rpt gen_tac >> Cases_on `transport_hop w archive h` >> simp[] >>
  strip_tac >> first_x_assum drule >> fs[transport_hop_def] >>
  gvs[AllCaseEqs(),archive_exact] >> metis_tac[]
QED

Theorem checked_route_exact:
  !stages archive. common_value archive w ==>
    (IS_SOME (transport_route w archive stages) <=>
     EVERY (\stage. stage <> [] /\ common_value stage w) stages)
Proof
  Induct >> simp[transport_route_def] >> rpt strip_tac >>
  Cases_on `h = []` >> simp[transport_hop_def] >>
  `common_value (transport_debt archive h) w <=> common_value h w`
    by metis_tac[fixed_witness_repair] >>
  Cases_on `common_value h w` >> gvs[archive_proof_invariant]
QED

(* Direct and two-stage transports can observe the very same destination
   and keep different evidence: the intermediate-only rows survive in the
   two-stage archive and can discharge a still later return. *)
Theorem final_admission_via_checked_stop:
  common_value archive w /\ via <> [] /\ common_value via w ==>
   (IS_SOME (transport_route w archive [via;dst]) <=>
    IS_SOME (transport_route w archive [dst]))
Proof
  simp[checked_route_exact]
QED

Theorem returning_case_example:
  transport_debt [(1,[7n;9])] [(1,[7;9]);(2,[9;11])] = [(2,[9;11])] /\
  transport_debt (transport_archive [(1,[7;9])] [(2,[9;11])]) [(1,[7;9])] = [] /\
  transport_debt [(1,[7;9])] [(1,[7;11])] = [(1,[7;11])] /\
  transport_hop 9 [(1,[7;9])] [(1,[7;11])] = NONE
Proof
  EVAL_TAC
QED

val _ = List.app (fn (name,th) => if null (hyp th) then () else raise Fail name)
  (DB.thms "witnessTransport");
