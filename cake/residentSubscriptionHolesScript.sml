Theory residentSubscriptionHoles
Ancestors residentSubscriptionLocality residentSubscription residentSource residentExpr
          list option arithmetic pred_set

(* A NONE occupies the chronological position at which its row will arrive. *)
Definition rs_fill_def:
  rs_fill pad (slots:num list option list) =
    MAP (λslot. case slot of NONE => pad | SOME row => row) slots
End

Definition rs_framed_def:
  rs_framed (slots:num list option list) <=>
    EVERY (λslot. !row. slot = SOME row ==> LENGTH row = 8) slots
End

Definition rs_completes_def:
  rs_completes slots env <=>
    LENGTH env = LENGTH slots /\ EVERY (λrow. LENGTH row = 8) env /\
    !i row. safe_index slots i = SOME (SOME row) ==> safe_index env i = SOME row
End

Definition rs_supported_def:
  rs_supported (slots:num list option list) e <=>
    !i f. (i,f) IN source_reads e ==> ?row. safe_index slots i = SOME (SOME row)
End

Triviality rs_index_map:
  !xs i. safe_index (MAP g xs) i = OPTION_MAP g (safe_index xs i)
Proof Induct >> simp[safe_index_def] >> gen_tac >> Cases_on `i` >> simp[safe_index_def]
QED

Triviality rs_index_bounds:
  !xs i. IS_SOME (safe_index xs i) <=> i < LENGTH xs
Proof Induct >> simp[safe_index_def] >> gen_tac >> Cases_on `i` >> simp[safe_index_def,GSYM ADD1]
QED

Triviality rs_index_member:
  !xs i row. safe_index xs i = SOME row ==> MEM row xs
Proof Induct >> simp[safe_index_def] >> rw[] >> metis_tac[]
QED

(* A dense worker invocation needs eight actual words even for each absent
   row. This particular padding is what the membrane uses on the wire. *)
Theorem rs_zero_completion:
  rs_framed slots ==> rs_completes slots (rs_fill (REPLICATE 8 0) slots)
Proof
  simp[rs_framed_def,rs_completes_def,rs_fill_def,rs_index_map,EVERY_MEM,MEM_MAP,PULL_EXISTS] >>
  strip_tac >> Cases >> simp[] >> metis_tac[]
QED

Triviality rs_partial_field:
  rs_framed slots ==>
  (IS_SOME (read_field (rs_fill [] slots) i f) <=>
   f < 8 /\ ?row. safe_index slots i = SOME (SOME row))
Proof
  rw[rs_framed_def,EVERY_MEM,read_field_def,rs_fill_def,rs_index_map] >>
  Cases_on `safe_index slots i` >> simp[] >> Cases_on `x` >>
  simp[safe_index_def,rs_index_bounds] >> metis_tac[rs_index_member]
QED

(* Masking holes by empty rows gives a source-level partial evaluator. Under
   the language's field bounds, its domain is exactly the runtime support test. *)
Theorem rs_sparse_defined:
  rs_framed slots /\ (!i f. (i,f) IN source_reads e ==> f < 8) ==>
  (IS_SOME (interpret (rs_fill [] slots) e) <=> rs_supported slots e)
Proof simp[source_reads_available_iff,rs_supported_def] >> metis_tac[rs_partial_field]
QED

Theorem rs_sparse_operand:
  rs_completes slots env /\ rs_supported slots e ==>
  (rs_operand env e n <=> interpret (rs_fill [] slots) e = SOME n)
Proof
  rw[rs_completes_def,rs_supported_def,rs_operand_exact] >>
  `interpret env e = interpret (rs_fill [] slots) e` suffices_by simp[] >>
  irule interpret_reads_suffice >> rpt strip_tac >>
  `?row. safe_index slots i = SOME (SOME row)` by metis_tac[] >>
  `safe_index env i = SOME row` by metis_tac[] >>
  simp[read_field_def,rs_fill_def,rs_index_map]
QED

Theorem rs_completion_independent:
  rs_completes slots env /\ rs_completes slots alt /\ rs_supported slots e ==>
  (rs_operand env e n <=> rs_operand alt e n)
Proof metis_tac[rs_sparse_operand]
QED

(* All four dynamically evaluated operands use the same completed bank. *)
Theorem rs_ask_completion:
  rs_completes slots env /\ rs_completes slots alt /\ EVERY (rs_supported slots) es ==>
  (rs_address env es addr <=> rs_address alt es addr)
Proof
  rw[EVERY_MEM] >>
  `LIST_REL (rs_operand env) es addr = LIST_REL (rs_operand alt) es addr`
     by (irule LIST_REL_cong >> simp[] >> metis_tac[rs_completion_independent]) >>
  simp[rs_address_def]
QED

(* The compiled selector evaluates the unchosen branch. Padding before
   checking support would make this blocked query falsely look ready. *)
Theorem rs_unchosen_hole:
  let e = SelectExpr (Number 1) (Number 7) (Field 0 7) in
    ~rs_supported [NONE] e /\ interpret (rs_fill [] [NONE]) e = NONE /\
    rs_operand (rs_fill (REPLICATE 8 0) [NONE]) e 7
Proof
  simp[LET_THM,rs_supported_def,source_reads_def,safe_index_def,rs_fill_def,rs_operand_exact,
       interpret_def,read_field_def] >> EVAL_TAC >> simp[]
QED
