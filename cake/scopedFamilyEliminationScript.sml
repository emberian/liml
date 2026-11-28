Theory scopedFamilyElimination
Ancestors scopedReplyFamily scopedFamilyExecution scopedOperationExecution residentSubscription
          residentSource residentExpr witnessBinding alist list pair option pred_set

Datatype:
  swe_field = SWPresent | SWRoot | SWQuestion | SWWitness
End

Definition swe_view_def:
  swe_view declared (slots:(num#num#num#num) list) site component =
    if ~MEM site declared then NONE
    else case ALOOKUP slots site of
      NONE => (if component = SWPresent then SOME 0 else NONE)
    | SOME (r,q,w) =>
      SOME (case component of SWPresent => 1 | SWRoot => r | SWQuestion => q | SWWitness => w)
End

(* The client scope assigns an answer to each lexical binder. Neither its
   carrier nor its forwarded receipt fields participate in this lookup. *)
Definition swe_lookup_def:
  swe_lookup scope (binder:num,site:num,component) =
    OPTION_BIND (ALOOKUP scope binder) (\(declared,slots). swe_view declared slots site component)
End

Theorem swe_new_binding:
  swe_lookup ((binder,(declared,slots))::scope) (binder,site,component) =
    swe_view declared slots site component
Proof simp[swe_lookup_def]
QED

Theorem swe_other_binder:
  other <> binder ==>
  swe_lookup ((other,answer)::scope) (binder,site,component) = swe_lookup scope (binder,site,component)
Proof simp[swe_lookup_def]
QED

Theorem swe_inactive:
  MEM site declared /\ ALOOKUP slots site = NONE ==>
    swe_view declared slots site SWPresent = SOME 0 /\
    swe_view declared slots site SWWitness = NONE /\
    swe_view declared slots site SWRoot = NONE /\ swe_view declared slots site SWQuestion = NONE
Proof simp[swe_view_def]
QED

Theorem swe_active_at_paid_cut:
  sfe_report fs (SFEdition A v cs) request row journal = SFPaid slots /\
  MEM site (MAP sf_id pinned) /\ ALOOKUP slots site = SOME (r,q,w) ==>
  swe_view (MAP sf_id pinned) slots site SWPresent = SOME 1 /\
  swe_view (MAP sf_id pinned) slots site SWRoot = SOME r /\
  swe_view (MAP sf_id pinned) slots site SWQuestion = SOME q /\
  swe_view (MAP sf_id pinned) slots site SWWitness = SOME w /\
  sfe_ground fs (r,q,w)
Proof
  rw[swe_view_def,sfe_report_exact,sf_gate_paid_iff,sfe_ground_exact] >>
  imp_res_tac ALOOKUP_MEM >> fs[MEM_MAP] >> metis_tac[SND]
QED

(* Ordinary expression bytecode fills each selected slot as a literal.
   Its chronological statement rows are byte-for-byte the same environment.
   The static support may include a strict component omitted by projection. *)
Definition swe_operand_def:
  swe_operand rows demand at_slot e value <=>
    (!i. i IN demand ==> IS_SOME (at_slot i)) /\
    rs_operand rows (lower_witness (\i. THE (at_slot i)) e) value
End

Theorem swe_native_elimination:
  EVERY (\r. LENGTH r = 8) rows /\ witness_support e SUBSET demand ==>
  (swe_operand rows demand at_slot e value <=>
   (!i. i IN demand ==> IS_SOME (at_slot i)) /\ denote_witness rows at_slot e = SOME value)
Proof
  strip_tac >> simp[swe_operand_def,rs_operand_exact,GSYM witness_lowering_correct,run_bound_def] >>
  Cases_on `!i. i IN demand ==> IS_SOME (at_slot i)` >> simp[] >>
  `!i. i IN witness_support e ==> IS_SOME (at_slot i)` by metis_tac[SUBSET_DEF] >>
  simp[source_lowering_correct]
QED

Theorem swe_absence_cannot_be_repaired_by_rows:
  i IN demand /\ at_slot i = NONE ==> !rows value. ~swe_operand rows demand at_slot e value
Proof rw[swe_operand_def] >> metis_tac[IS_SOME_DEF]
QED
