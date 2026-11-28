Theory receiptRepairExecution
Ancestors
  receiptRepairAntichain residentExecution requestMoveExecution vatWire vatTranslation
  scopedOperationProgram residentSource residentExpr ml_translator list arithmetic

(* A compiled tape depends on the plan and number of rows. Each candidate
   bank supplies the actual tokens in field 7 of the resident scalar cells. *)
Definition rrx_token_def:
  rrx_token 0 t = Number 0 /\
  rrx_token (SUC n) t = SelectExpr (EqualExpr (Number t) (Field n 7))
                                   (Number 1) (rrx_token n t)
End

Definition rrx_clause_def:
  rrx_clause n [] = Number 0 /\
  rrx_clause n (t::ts) = SelectExpr (rrx_token n t) (Number 1) (rrx_clause n ts)
End

Definition rrx_plan_def:
  rrx_plan n [] = Number 1 /\
  rrx_plan n (cl::rest) = SelectExpr (rrx_clause n cl) (rrx_plan n rest) (Number 0)
End

Definition rrx_packet_def:
  rrx_packet plan bank =
    8::LENGTH bank::(FLAT (MAP so_cell bank) ++ compile_source (rrx_plan (LENGTH bank) plan))
End

Triviality rrx_safe_el:
  !xs i. i < LENGTH xs ==> safe_index xs i = SOME (EL i xs)
Proof
  Induct >> simp[] >> gen_tac >> Cases >> simp[safe_index_def]
QED

Triviality rrx_bank_read:
  i < LENGTH bank ==> read_field (MAP so_cell bank) i 7 = SOME (EL i bank)
Proof
  strip_tac >> simp[read_field_def,rrx_safe_el,EL_MAP,so_cell_def,safe_index_def]
QED

Triviality rrx_below_suc:
  (?i. i < SUC n /\ t = EL i bank) <=> t = EL n bank \/ ?i. i < n /\ t = EL i bank
Proof metis_tac[prim_recTheory.LESS_THM]
QED

Triviality rrx_token_prefix:
  !n. n <= LENGTH bank ==> interpret (MAP so_cell bank) (rrx_token n t) =
    SOME (if ?i. i < n /\ t = EL i bank then 1 else 0)
Proof
  Induct >> simp[rrx_token_def,interpret_def] >> strip_tac >>
  `n < LENGTH bank /\ n <= LENGTH bank` by decide_tac >>
  simp[rrx_bank_read,rrx_below_suc] >>
  Cases_on `t = EL n bank` >> Cases_on `?i. i < n /\ t = EL i bank` >> simp[]
QED

Theorem rrx_token_exact:
  interpret (MAP so_cell bank) (rrx_token (LENGTH bank) t) =
    SOME (if MEM t bank then 1 else 0)
Proof simp[rrx_token_prefix,MEM_EL]
QED

Theorem rrx_clause_exact:
  !cl. interpret (MAP so_cell bank) (rrx_clause (LENGTH bank) cl) =
    SOME (if EXISTS (λt. MEM t bank) cl then 1 else 0)
Proof
  Induct >> simp[rrx_clause_def,interpret_def,rrx_token_exact] >>
  gen_tac >> Cases_on `MEM h bank` >> simp[]
QED

Theorem rrx_plan_exact:
  !plan. interpret (MAP so_cell bank) (rrx_plan (LENGTH bank) plan) =
    SOME (if rrp_authorizes plan bank then 1 else 0)
Proof
  simp[rrp_authorizes_def] >> Induct >>
  simp[rrx_plan_def,interpret_def,rrx_clause_exact] >>
  gen_tac >> Cases_on `EXISTS (λt. MEM t bank) h` >> simp[]
QED

Theorem rrx_worker_exact:
  AppReturns (LIST_TYPE NUM (rrx_packet plan bank)) vat_wire_v (LIST_TYPE NUM out) <=>
    out = [1; if rrp_authorizes plan bank then 1 else 0]
Proof
  mp_tac (Q.INST [`rows` |-> `MAP so_cell bank`,
                  `e` |-> `rrx_plan (LENGTH (bank:num list)) plan`] resident_wire_source) >>
  simp[worker_returns_exact,rrx_packet_def,EVERY_MAP,so_cell_def,rrx_plan_exact] >>
  metis_tac[]
QED

(* The emitted tape contains nine additional words per token/row comparison. *)
Triviality rrx_token_words:
  !n rest. LENGTH (emit_expr (rrx_token n t) rest) = 2 + 9 * n + LENGTH rest
Proof Induct >> simp[rrx_token_def,emit_expr_def,arithmeticTheory.MULT_CLAUSES]
QED

Triviality rrx_clause_words:
  !cl rest. LENGTH (emit_expr (rrx_clause n cl) rest) =
    2 + (5 + 9 * n) * LENGTH cl + LENGTH rest
Proof Induct >> simp[rrx_clause_def,emit_expr_def,rrx_token_words,arithmeticTheory.MULT_CLAUSES]
QED

Theorem rrx_tape_words:
  LENGTH (compile_source (rrx_plan n plan)) =
    2 + 5 * LENGTH plan + (5 + 9 * n) * LENGTH (FLAT plan)
Proof
  qsuff_tac `!plan rest. LENGTH (emit_expr (rrx_plan n plan) rest) =
    2 + 5 * LENGTH plan + (5 + 9 * n) * LENGTH (FLAT plan) + LENGTH rest`
  >- simp[compile_source_def] >>
  Induct >> simp[rrx_plan_def,emit_expr_def,rrx_clause_words,
                 arithmeticTheory.MULT_CLAUSES,arithmeticTheory.LEFT_ADD_DISTRIB]
QED
