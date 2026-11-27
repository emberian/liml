Theory vatReceiptContext
Ancestors
  commonWitness witnessHole witnessTransport list option pair arithmetic

(* Nodes are in oldest-first order. Numbers in a projection are stable
   addresses in the strictly earlier prefix. An importer supplies the
   replay verdict for each primitive leaf at its original cut and witness. *)
Type vat_rows = ``:(num # num list) list``
Datatype:
  receipt_origin = ServiceProof num | ProjectRows (num list)
End
Datatype:
  vat_receipt = VatProof num vat_rows num receipt_origin
End

Definition receipt_cases_def:
  receipt_cases (VatProof cut rows w how) = rows
End
Definition receipt_witness_def:
  receipt_witness (VatProof cut rows w how) = w
End
Definition witnesses_row_def:
  witnesses_row w row th <=> receipt_witness th = w /\ MEM row (receipt_cases th)
End

Definition find_donor_def:
  find_donor w row [] = NONE /\
  find_donor w row (th::rest) =
    if witnesses_row w row th then SOME 0 else OPTION_MAP SUC (find_donor w row rest)
End

Theorem donor_is_earlier_proof:
  !ctx i. find_donor w row ctx = SOME i ==>
    ?th. oEL i ctx = SOME th /\ witnesses_row w row th
Proof
  Induct >> simp[find_donor_def,oEL_def] >> rw[] >> gvs[oEL_def] >>
  Cases_on `find_donor w row ctx` >> gvs[oEL_def]
QED

Theorem donor_exists:
  !ctx. IS_SOME (find_donor w row ctx) <=> EXISTS (witnesses_row w row) ctx
Proof
  Induct >> simp[find_donor_def] >> rw[] >> Cases_on `find_donor w row ctx` >> fs[]
QED

Definition row_projection_def:
  row_projection w ctx [] = SOME [] /\
  row_projection w ctx (r::rs) =
    OPTION_BIND (find_donor w r ctx) (\i.
      OPTION_MAP (CONS i) (row_projection w ctx rs))
End

Definition all_origins_def:
  all_origins ctx w rows indices <=>
    LIST_REL (\r i. ?th. oEL i ctx = SOME th /\ witnesses_row w r th) rows indices
End

Theorem computed_projection_has_origins:
  !rows refs. row_projection w ctx rows = SOME refs ==> all_origins ctx w rows refs
Proof
  Induct >> simp[row_projection_def,all_origins_def] >> rw[] >> fs[all_origins_def] >>
  metis_tac[donor_is_earlier_proof]
QED

Definition archived_rows_def:
  archived_rows w ctx = FLAT (MAP receipt_cases (FILTER (\th. receipt_witness th = w) ctx))
End

Theorem archived_iff_donor:
  !ctx. MEM r (archived_rows w ctx) <=> IS_SOME (find_donor w r ctx)
Proof
  Induct >> rw[archived_rows_def,find_donor_def,witnesses_row_def] >>
  fs[archived_rows_def,optionTheory.IS_SOME_MAP]
QED

Theorem projection_exactly_when_no_debt:
  !rows. IS_SOME (row_projection w ctx rows) <=>
         transport_debt (archived_rows w ctx) rows = []
Proof
  Induct >> simp[row_projection_def,transport_debt_def] >> gen_tac >>
  Cases_on `find_donor w h ctx` >>
  fs[archived_iff_donor,transport_debt_def,optionTheory.IS_SOME_MAP]
QED

Definition node_ok_def:
  (node_ok replay ctx (VatProof cut rows w (ServiceProof p)) <=>
    replay ([cut],rows) w p /\ common_decision [cut] [cut] rows w = 0) /\
  (node_ok replay ctx (VatProof cut rows w (ProjectRows refs)) <=>
    rows <> [] /\ all_origins ctx w rows refs)
End

Definition checks_receipts_def:
  checks_receipts replay ctx [] = T /\
  checks_receipts replay ctx (th::more) =
    (node_ok replay ctx th /\ checks_receipts replay (ctx ++ [th]) more)
End

Theorem snoc_then_append[local]:
  (ctx ++ [x]) ++ a = ctx ++ (x::a)
Proof
  REWRITE_TAC[GSYM APPEND_ASSOC,APPEND]
QED

Theorem check_receipt_splice:
  !a ctx b. checks_receipts replay ctx (a ++ b) <=>
    checks_receipts replay ctx a /\ checks_receipts replay (ctx ++ a) b
Proof
  Induct >> simp[checks_receipts_def,snoc_then_append,CONJ_ASSOC]
QED

Definition good_proofs_def:
  good_proofs ctx = EVERY (\th. receipt_cases th <> [] /\
                               common_value (receipt_cases th) (receipt_witness th)) ctx
End

Theorem origin_member[local]:
  oEL i ctx = SOME th ==> MEM th ctx
Proof
  rw[oEL_THM] >> gvs[] >> metis_tac[EL_MEM]
QED

Theorem projected_row_witnessed[local]:
  all_origins ctx w rows refs /\ MEM row rows ==> ?th. MEM th ctx /\ witnesses_row w row th
Proof
  rw[all_origins_def] >>
  drule_all LIST_REL_MEM_IMP >> simp[] >>
  metis_tac[origin_member]
QED

Theorem projection_preserves_membership:
  !rows refs. all_origins ctx w rows refs /\ good_proofs ctx ==> common_value rows w
Proof
  rw[good_proofs_def,EVERY_MEM,common_value_exact] >>
  drule_all projected_row_witnessed >> rw[witnesses_row_def] >>
  first_x_assum drule >> metis_tac[]
QED

Theorem sound_node:
  good_proofs ctx /\ node_ok replay ctx th ==> good_proofs (ctx ++ [th])
Proof
  Cases_on `th` >> Cases_on `r` >>
  simp[node_ok_def,good_proofs_def,receipt_cases_def,receipt_witness_def,common_decision_exact] >>
  metis_tac[projection_preserves_membership,good_proofs_def,common_value_exact]
QED

Theorem sound_checked_context:
  !future ctx. good_proofs ctx /\ checks_receipts replay ctx future ==>
    good_proofs (ctx ++ future)
Proof
  Induct >> simp[checks_receipts_def] >> metis_tac[sound_node,APPEND_ASSOC,APPEND]
QED

Theorem closed_context_sound:
  checks_receipts replay [] ctx ==> good_proofs ctx
Proof
  metis_tac[sound_checked_context,good_proofs_def,EVERY_DEF,APPEND]
QED

Theorem current_compose_admissible:
  rows <> [] /\ row_projection w ctx rows = SOME refs ==>
    node_ok replay ctx (VatProof cut rows w (ProjectRows refs))
Proof
  simp[node_ok_def] >> metis_tac[computed_projection_has_origins]
QED

val _ = List.app (fn (n,th) => if null (hyp th) then () else raise Fail n)
  (DB.thms "vatReceiptContext");
