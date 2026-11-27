Theory residentSource
Ancestors
  residentExpr list option arithmetic pred_set

(* Source expressions operate on an ordered environment of checked statement
   rows. Selection is strict in its three inputs, as are stack operands. *)
Datatype:
  source_expr = Number num | Field num num | AddExpr source_expr source_expr
              | EqualExpr source_expr source_expr
              | SelectExpr source_expr source_expr source_expr
End

Definition interpret_def:
  interpret env (Number n) = SOME n /\
  interpret env (Field i f) = read_field env i f /\
  interpret env (AddExpr a b) =
    OPTION_BIND (interpret env a) (\x.
      OPTION_MAP (\y. x + y) (interpret env b)) /\
  interpret env (EqualExpr a b) =
    OPTION_BIND (interpret env a) (\x.
      OPTION_MAP (\y. if x = y then 1 else 0) (interpret env b)) /\
  interpret env (SelectExpr test yes no) =
    OPTION_BIND (interpret env test) (\t.
      OPTION_BIND (interpret env yes) (\y.
        OPTION_MAP (\n. if t = 0 then n else y) (interpret env no)))
End

(* Emitting into a suffix makes sequential compilation linear in the number
   of emitted tokens. No stack map or sizes are supplied by the author. *)
Definition emit_expr_def:
  emit_expr (Number n) rest = 0n::n::rest /\
  emit_expr (Field i f) rest = 1::i::f::rest /\
  emit_expr (AddExpr a b) rest = emit_expr a (emit_expr b (2::rest)) /\
  emit_expr (EqualExpr a b) rest = emit_expr a (emit_expr b (3::rest)) /\
  emit_expr (SelectExpr test yes no) rest =
    emit_expr test (emit_expr yes (emit_expr no (4::rest)))
End

Definition compile_source_def:
  compile_source e = emit_expr e []
End

Theorem emit_expr_suffix:
  !e xs ys. emit_expr e xs ++ ys = emit_expr e (xs ++ ys)
Proof
  Induct >> simp[emit_expr_def]
QED

Theorem emitted_program_suffix:
  !e suffix. compile_source e ++ suffix = emit_expr e suffix
Proof
  simp[compile_source_def,emit_expr_suffix]
QED

Theorem compile_suffix:
  !e rest env stk. expr_run (emit_expr e rest) env OpPhase stk =
    OPTION_BIND (interpret env e) (\n. expr_run rest env OpPhase (n::stk))
Proof
  Induct >> rpt gen_tac
  >- simp[emit_expr_def,interpret_def,expr_step_def,expr_run_def]
  >- (rename1 `emit_expr (Field i f) rest` >> Cases_on `read_field env i f` >>
      simp[emit_expr_def,interpret_def,expr_step_def,expr_run_def])
  >- (rename1 `emit_expr (AddExpr a b) rest` >>
      Cases_on `interpret env a` >> Cases_on `interpret env b` >>
      asm_simp_tac (srw_ss()) [emit_expr_def,interpret_def,expr_step_def,expr_run_def])
  >- (rename1 `emit_expr (EqualExpr a b) rest` >>
      Cases_on `interpret env a` >> Cases_on `interpret env b` >>
      asm_simp_tac (srw_ss()) [emit_expr_def,interpret_def,expr_step_def,expr_run_def])
  >> rename1 `emit_expr (SelectExpr c a b) rest` >>
     Cases_on `interpret env c` >> Cases_on `interpret env a` >>
     Cases_on `interpret env b` >>
     asm_simp_tac (srw_ss()) [emit_expr_def,interpret_def,expr_step_def,expr_run_def]
QED

Theorem source_lowering_correct:
  eval_expr env (compile_source e) = interpret env e
Proof
  simp[compile_source_def,eval_expr_def,compile_suffix] >>
  Cases_on `interpret env e` >> simp[expr_run_def]
QED

(* SELECT evaluates both operands. Consequently the occurrence set is exact
   for availability, even when a branch will not provide the selected value. *)
Definition source_reads_def:
  source_reads (Number n) = ({} : (num # num) set) /\
  source_reads (Field i f) = {(i,f)} /\
  source_reads (AddExpr a b) = source_reads a UNION source_reads b /\
  source_reads (EqualExpr a b) = source_reads a UNION source_reads b /\
  source_reads (SelectExpr c a b) =
    source_reads c UNION source_reads a UNION source_reads b
End

Theorem interpret_reads_suffice:
  !e env other.
    (!i f. (i,f) IN source_reads e ==> read_field env i f = read_field other i f)
    ==> interpret env e = interpret other e
Proof
  Induct >> simp[source_reads_def,interpret_def] >> metis_tac[]
QED

Theorem compiled_reads_suffice:
  (!i f. (i,f) IN source_reads e ==> read_field env i f = read_field other i f) ==>
  eval_expr env (compile_source e) = eval_expr other (compile_source e)
Proof
  simp[source_lowering_correct,interpret_reads_suffice]
QED

Theorem strict_binary_available[local]:
  IS_SOME (OPTION_BIND a (\x. OPTION_MAP (f x) b)) <=> IS_SOME a /\ IS_SOME b
Proof
  Cases_on `a` >> Cases_on `b` >> simp[]
QED

Theorem strict_ternary_available[local]:
  IS_SOME (OPTION_BIND a (\x. OPTION_BIND b (\y. OPTION_MAP (f x y) c))) <=>
  IS_SOME a /\ IS_SOME b /\ IS_SOME c
Proof
  Cases_on `a` >> Cases_on `b` >> Cases_on `c` >> simp[]
QED

Theorem source_reads_available_iff:
  !e env. IS_SOME (interpret env e) <=>
    !i f. (i,f) IN source_reads e ==> IS_SOME (read_field env i f)
Proof
  Induct >> simp[source_reads_def,interpret_def,strict_binary_available,
                 strict_ternary_available] >> metis_tac[]
QED
