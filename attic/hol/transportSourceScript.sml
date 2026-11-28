Theory transportSource
Ancestors
  witnessBinding witnessTransport commonWitness residentSource residentExpr list option arithmetic pred_set pair

(* A resident's previous statements, previous witnesses, and the current
   target case are separate lexical binders. The host appends exactly one
   synthetic VM row at expression execution, after the statement rows. *)
Datatype:
  transport_term = TLit num | TStatement num num | TWitness num | TCase num
    | TAdd transport_term transport_term | TEq transport_term transport_term
    | TIf transport_term transport_term transport_term
End

Definition transport_scoped_def:
  transport_scoped k (TLit n) = T /\
  transport_scoped k (TStatement i f) = (i < k /\ f < 8) /\
  transport_scoped k (TWitness i) = T /\
  transport_scoped k (TCase f) = (f < 8) /\
  transport_scoped k (TAdd a b) = (transport_scoped k a /\ transport_scoped k b) /\
  transport_scoped k (TEq a b) = (transport_scoped k a /\ transport_scoped k b) /\
  transport_scoped k (TIf c a b) =
    (transport_scoped k c /\ transport_scoped k a /\ transport_scoped k b)
End

Definition lower_transport_def:
  lower_transport k (TLit n) = ClosedExpr (Number n) /\
  lower_transport k (TStatement i f) = ClosedExpr (Field i f) /\
  lower_transport k (TWitness i) = WitnessVar i /\
  lower_transport k (TCase f) = ClosedExpr (Field k f) /\
  lower_transport k (TAdd a b) = WitnessAdd (lower_transport k a) (lower_transport k b) /\
  lower_transport k (TEq a b) = WitnessEqual (lower_transport k a) (lower_transport k b) /\
  lower_transport k (TIf c a b) =
    WitnessSelect (lower_transport k c) (lower_transport k a) (lower_transport k b)
End

Definition denote_transport_def:
  denote_transport rows live row (TLit n) = SOME n /\
  denote_transport rows live row (TStatement i f) = read_field rows i f /\
  denote_transport rows live row (TWitness i) = live i /\
  denote_transport rows live row (TCase f) = safe_index row f /\
  denote_transport rows live row (TAdd a b) =
    OPTION_BIND (denote_transport rows live row a) (\x.
      OPTION_MAP (\y. x + y) (denote_transport rows live row b)) /\
  denote_transport rows live row (TEq a b) =
    OPTION_BIND (denote_transport rows live row a) (\x.
      OPTION_MAP (\y. if x = y then 1 else 0) (denote_transport rows live row b)) /\
  denote_transport rows live row (TIf c a b) =
    OPTION_BIND (denote_transport rows live row c) (\x.
      OPTION_BIND (denote_transport rows live row a) (\y.
        OPTION_MAP (\z. if x = 0 then z else y) (denote_transport rows live row b)))
End

Theorem safe_index_old_scope[local]:
  !rows i. i < LENGTH rows ==> safe_index (rows ++ [row]) i = safe_index rows i
Proof
  Induct >> simp[] >> rw[safe_index_def] >> simp[]
QED

Theorem safe_index_case_scope[local]:
  !rows. safe_index (rows ++ [row]) (LENGTH rows) = SOME row
Proof
  Induct >> simp[safe_index_def]
QED

Theorem lexical_case_adequacy:
  !term rows live row. transport_scoped (LENGTH rows) term ==>
    denote_witness (rows ++ [row]) live (lower_transport (LENGTH rows) term) =
    denote_transport rows live row term
Proof
  Induct >> simp[transport_scoped_def,lower_transport_def,denote_transport_def,
                  denote_witness_def,interpret_def,read_field_def,
                  safe_index_old_scope,safe_index_case_scope]
QED

(* run_bound checks every referenced witness at the current cut and only then
   resolves its value to a literal. It executes the compiled resident tape. *)
Definition run_transport_def:
  run_transport rows live row term =
    run_bound (rows ++ [row]) live (lower_transport (LENGTH rows) term)
End

Theorem compiled_transport_adequacy:
  transport_scoped (LENGTH rows) term ==>
    run_transport rows live row term = denote_transport rows live row term
Proof
  simp[run_transport_def,witness_lowering_correct,lexical_case_adequacy]
QED

Definition case_row_def:
  case_row (old:(num # num list) list) w old_h new_h old_l new_l (id,offers) =
    [id; if MEM id (MAP FST old) then 1 else 0; w; old_h; new_h; old_l; new_l;
     if MEM w offers then 1 else 0]
End

(* The sole admissible donor id is the current event. A zero is an explicit
   hole even for event zero. The event's full contract must still match a
   checked archived premise before its proof can be used at the new cut. *)
Definition offers_donor_def:
  offers_donor archived old w old_h new_h old_l new_l rows live term (id,offers) <=>
    MEM id (archived:num list) /\
    run_transport rows live
      (case_row old w old_h new_h old_l new_l (id,offers)) term = SOME (SUC id)
End

Theorem authored_offer_exact:
  transport_scoped (LENGTH rows) term ==>
    (offers_donor archived old w oh nh ol nl rows live term (id,offers) <=>
     MEM id (archived:num list) /\
     denote_transport rows live (case_row old w oh nh ol nl (id,offers)) term = SOME (SUC id))
Proof
  simp[offers_donor_def,compiled_transport_adequacy]
QED

Theorem explicit_hole:
  ~offers_donor archived old w oh nh ol nl rows live (TLit 0) entry
Proof
  Cases_on `entry` >> simp[offers_donor_def,compiled_transport_adequacy,
    transport_scoped_def,denote_transport_def]
QED

Theorem foreign_donor_rejected:
  n <> id ==> ~offers_donor archived old w oh nh ol nl rows live (TLit (SUC n)) (id,offers)
Proof
  simp[offers_donor_def,compiled_transport_adequacy,transport_scoped_def,denote_transport_def]
QED

Theorem identity_donor:
  offers_donor archived old w oh nh ol nl rows live (TAdd (TLit 1) (TCase 0)) (id,offers) <=>
  MEM id (archived:num list)
Proof
  simp[offers_donor_def,compiled_transport_adequacy,transport_scoped_def,
       denote_transport_def,case_row_def,safe_index_def,ADD1]
QED

(* This authored transport offers its archival donor only on the selected
   side of an actual level change, using a previously acquired resident
   witness to choose the destination level. A missing witness suspends it. *)
Definition level_policy_def:
  level_policy i = TIf (TEq (TCase 5) (TCase 6)) (TLit 0)
    (TIf (TEq (TCase 6) (TWitness i)) (TAdd (TLit 1) (TCase 0)) (TLit 0))
End

Theorem level_policy_exact:
  offers_donor archived old w oh nh ol nl rows live (level_policy i) (id,offers) <=>
  MEM id (archived:num list) /\ ol <> nl /\ live i = SOME nl
Proof
  Cases_on `live i` >> rw[offers_donor_def,compiled_transport_adequacy,
    level_policy_def,transport_scoped_def,denote_transport_def,case_row_def,
    safe_index_def,ADD1] >> gvs[]
QED

(* Composing two restrictions inside the resident language is executable:
   submit the second donor only when the first offered this very case. The
   selection law holds even with unavailable proof reads under strict TIf. *)
Definition both_policies_def:
  both_policies a b = TIf (TEq a (TAdd (TLit 1) (TCase 0))) b (TLit 0)
End

Theorem composed_resident_policies:
  transport_scoped (LENGTH rows) a /\ transport_scoped (LENGTH rows) b ==>
    (offers_donor archived old w oh nh ol nl rows live (both_policies a b) (id,os) <=>
     offers_donor archived old w oh nh ol nl rows live a (id,os) /\
     offers_donor archived old w oh nh ol nl rows live b (id,os))
Proof
  strip_tac >>
  Cases_on `denote_transport rows live (case_row old w oh nh ol nl (id,os)) a` >>
  Cases_on `denote_transport rows live (case_row old w oh nh ol nl (id,os)) b` >>
  gvs[offers_donor_def,both_policies_def,compiled_transport_adequacy,transport_scoped_def,
      denote_transport_def,case_row_def,safe_index_def,ADD1] >> rw[] >> gvs[] >> metis_tac[]
QED

(* The resident selection returns IDs in target order. cmd16 receives the
   certified archive restricted to those IDs and checks whole contract rows. *)
Definition selected_ids_def:
  selected_ids (offer:num # num list -> bool) target = MAP FST (FILTER offer target)
End

Definition eligible_archive_def:
  eligible_archive offer target archive =
    FILTER (\row. MEM (FST row) (selected_ids offer target)) archive
End

Theorem selected_id_exact:
  MEM id (selected_ids offer target) <=> ?os. MEM (id,os) target /\ offer (id,os)
Proof
  simp[selected_ids_def,MEM_MAP,MEM_FILTER,EXISTS_PROD] >> metis_tac[]
QED

Theorem authored_residual_exact:
  MEM (id,os) (transport_debt (eligible_archive offer target archive) target) <=>
  MEM (id,os) target /\
    (~MEM (id,os) archive \/ ~?xs. MEM (id,xs) target /\ offer (id,xs))
Proof
  simp[debt_exact,eligible_archive_def,MEM_FILTER,selected_id_exact] >> metis_tac[]
QED

Theorem authored_repair_at_current_cut:
  common_value archive w ==>
   (common_decision scope scope target w = 0 <=>
    target <> [] /\ common_value (transport_debt (eligible_archive offer target archive) target) w)
Proof
  strip_tac >> irule repair_recovers_current_admission >>
  fs[eligible_archive_def,common_value_exact,MEM_FILTER] >> metis_tac[]
QED

Theorem identity_recovers_previously_culled_case:
  ~MEM id (MAP FST old) /\ MEM (id,os) archive /\ MEM (id,os) target ==>
    ~MEM (id,os) (transport_debt (eligible_archive
      (offers_donor (MAP FST archive) old w oh nh ol nl rows live (TAdd (TLit 1) (TCase 0)))
      target archive) target)
Proof
  simp[authored_residual_exact,identity_donor,MEM_MAP,EXISTS_PROD] >> metis_tac[]
QED

val _ = List.app (fn (name,th) => if null (hyp th) then () else raise Fail name)
  (DB.thms "transportSource");
