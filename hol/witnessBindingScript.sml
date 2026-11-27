Theory witnessBinding
Ancestors
  residentSource residentExpr commonWitness list option pred_set

(* ClosedExpr includes all of the original expression language. A witness
   binder has its own index space. Its lookup at the consuming cut returns
   SOME only for a witness admitted there. The host supplies that lookup. *)
Datatype:
  witness_expr = ClosedExpr source_expr | WitnessVar num
               | WitnessAdd witness_expr witness_expr
               | WitnessEqual witness_expr witness_expr
               | WitnessSelect witness_expr witness_expr witness_expr
End

Definition witness_support_def:
  witness_support (ClosedExpr e) = ({}:num set) /\
  witness_support (WitnessVar i) = {i} /\
  witness_support (WitnessAdd a b) = witness_support a UNION witness_support b /\
  witness_support (WitnessEqual a b) = witness_support a UNION witness_support b /\
  witness_support (WitnessSelect c a b) =
    witness_support c UNION witness_support a UNION witness_support b
End

Definition lower_witness_def:
  lower_witness get (ClosedExpr e) = e /\
  lower_witness get (WitnessVar i) = Number (get i) /\
  lower_witness get (WitnessAdd a b) = AddExpr (lower_witness get a) (lower_witness get b) /\
  lower_witness get (WitnessEqual a b) = EqualExpr (lower_witness get a) (lower_witness get b) /\
  lower_witness get (WitnessSelect c a b) =
    SelectExpr (lower_witness get c) (lower_witness get a) (lower_witness get b)
End

Definition denote_witness_def:
  denote_witness rows lookup (ClosedExpr e) = interpret rows e /\
  denote_witness rows lookup (WitnessVar i) = lookup i /\
  denote_witness rows lookup (WitnessAdd a b) =
    OPTION_BIND (denote_witness rows lookup a) (\x.
      OPTION_MAP (\y. x + y) (denote_witness rows lookup b)) /\
  denote_witness rows lookup (WitnessEqual a b) =
    OPTION_BIND (denote_witness rows lookup a) (\x.
      OPTION_MAP (\y. if x = y then 1 else 0) (denote_witness rows lookup b)) /\
  denote_witness rows lookup (WitnessSelect c a b) =
    OPTION_BIND (denote_witness rows lookup c) (\t.
      OPTION_BIND (denote_witness rows lookup a) (\y.
        OPTION_MAP (\n. if t = 0 then n else y) (denote_witness rows lookup b)))
End

(* This is the program planner's two steps: validate every referenced slot,
   then emit its value as an ordinary literal in the original machine. *)
Definition run_bound_def:
  run_bound rows lookup e =
    if (!i. i IN witness_support e ==> IS_SOME (lookup i)) then
      eval_expr rows (compile_source (lower_witness (\i. THE (lookup i)) e))
    else NONE
End

Theorem lowering_preserves_row_support:
  !e f g. source_reads (lower_witness f e) = source_reads (lower_witness g e)
Proof
  Induct >> simp[lower_witness_def,source_reads_def] >> metis_tac[]
QED

Theorem lowering_uses_only_named_witnesses:
  !e f g. (!i. i IN witness_support e ==> f i = g i) ==>
    lower_witness f e = lower_witness g e
Proof
  Induct >> simp[lower_witness_def,witness_support_def] >> metis_tac[]
QED

Theorem lowered_denotation[local]:
  !e lookup values rows.
    (!i. i IN witness_support e ==> lookup i = SOME (values i)) ==>
    interpret rows (lower_witness values e) = denote_witness rows lookup e
Proof
  Induct >> simp[interpret_def,lower_witness_def,denote_witness_def,witness_support_def] >>
  metis_tac[]
QED

Theorem strict_pair[local]:
  IS_SOME (OPTION_BIND a (\x. OPTION_MAP (f x) b)) <=> IS_SOME a /\ IS_SOME b
Proof
  Cases_on `a` >> Cases_on `b` >> simp[]
QED

Theorem strict_triple[local]:
  IS_SOME (OPTION_BIND a (\x. OPTION_BIND b (\y. OPTION_MAP (f x y) c))) <=>
  IS_SOME a /\ IS_SOME b /\ IS_SOME c
Proof
  Cases_on `a` >> Cases_on `b` >> Cases_on `c` >> simp[]
QED

Theorem denotation_requires_live_witnesses[local]:
  !e rows lookup. IS_SOME (denote_witness rows lookup e) ==>
    !i. i IN witness_support e ==> IS_SOME (lookup i)
Proof
  Induct >> simp[denote_witness_def,witness_support_def,strict_pair,strict_triple] >>
  metis_tac[]
QED

Theorem witness_lowering_correct:
  run_bound rows lookup e = denote_witness rows lookup e
Proof
  rw[run_bound_def,source_lowering_correct]
  >- (irule lowered_denotation >> rw[] >>
      first_x_assum drule >> Cases_on `lookup i` >> simp[])
  >> Cases_on `denote_witness rows lookup e` >> simp[] >>
     metis_tac[denotation_requires_live_witnesses,IS_SOME_DEF]
QED

Theorem runnable_at_current_cut_iff:
  IS_SOME (run_bound rows lookup e) <=>
    (!i. i IN witness_support e ==> IS_SOME (lookup i)) /\
    (!r f. (r,f) IN source_reads (lower_witness (\i. 0) e) ==>
           IS_SOME (read_field rows r f))
Proof
  rw[run_bound_def,source_lowering_correct,source_reads_available_iff] >>
  metis_tac[lowering_preserves_row_support]
QED

Theorem rechecked_context_agreement:
  (!i. i IN witness_support e ==> at_old i = at_new i) /\
  (!r f. (r,f) IN source_reads (lower_witness (\i. 0) e) ==>
         read_field old_rows r f = read_field new_rows r f) ==>
  run_bound old_rows at_old e = run_bound new_rows at_new e
Proof
  strip_tac >>
  `lower_witness (\i. THE (at_old i)) e = lower_witness (\i. THE (at_new i)) e`
    by (irule lowering_uses_only_named_witnesses >> simp[]) >>
  simp[run_bound_def] >>
  Cases_on `!i. i IN witness_support e ==> IS_SOME (at_old i)` >>
  simp[] >> metis_tac[compiled_reads_suffice,lowering_preserves_row_support]
QED

(* A same-numbered custody row cannot supply or masquerade as a live proof. *)
Theorem stale_witness_blocks_with_any_rows:
  i IN witness_support e /\ current i = NONE ==> run_bound rows current e = NONE
Proof
  rw[run_bound_def] >> metis_tac[IS_SOME_DEF]
QED

(* For the concrete repair policy the proof checker supplies a replay
   verdict for the claim naming this scope, those cases, and that value.
   The native common-decision check enforces the current scope and all
   member contracts. An old proof can still exist with lookup = NONE. *)
Definition checked_binding_def:
  checked_binding replayed current certified cases candidate i =
    if replayed (certified i) (cases i) (candidate i) /\
       common_decision (current i) (certified i)
                              (cases i) (candidate i) = 0 then
      SOME (candidate i)
    else NONE
End

Theorem checked_binding_available:
  IS_SOME (checked_binding replayed current certified cases candidate i) <=>
    replayed (certified i) (cases i) (candidate i) /\
    current i = certified i /\ cases i <> [] /\
    !id choices. MEM (id,choices) (cases i) ==> MEM (candidate i) choices
Proof
  rw[checked_binding_def,common_decision_exact] >> metis_tac[]
QED

Theorem runnable_with_common_witnesses_iff:
  IS_SOME (run_bound rows (checked_binding replayed current certified cases candidate) e) <=>
  (!i. i IN witness_support e ==>
    replayed (certified i) (cases i) (candidate i) /\
    current i = certified i /\ cases i <> [] /\
    !id choices. MEM (id,choices) (cases i) ==> MEM (candidate i) choices) /\
  (!r f. (r,f) IN source_reads (lower_witness (\i. 0) e) ==>
    IS_SOME (read_field rows r f))
Proof
  simp[runnable_at_current_cut_iff,checked_binding_available]
QED

val _ = List.app (fn (name,th) => if null (hyp th) then ()
  else raise Fail ("unexpected hypotheses on " ^ name)) (DB.thms "witnessBinding");
