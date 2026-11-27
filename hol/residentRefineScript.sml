Theory residentRefine
Ancestors
  residentSource residentExpr arithmetic list option pred_set

(* A refined read may emit several statements. Later expressions must refer
   to the exposed last statement of the replacement and to the relocated
   downstream statements. Field numbers themselves are preserved. *)
Definition rename_expr_def:
  rename_expr rho (Number n) = Number n /\
  rename_expr rho (Field i f) = Field (rho i) f /\
  rename_expr rho (AddExpr a b) = AddExpr (rename_expr rho a) (rename_expr rho b) /\
  rename_expr rho (EqualExpr a b) = EqualExpr (rename_expr rho a) (rename_expr rho b) /\
  rename_expr rho (SelectExpr t a b) =
    SelectExpr (rename_expr rho t) (rename_expr rho a) (rename_expr rho b)
End

Theorem rename_expr_identity:
  !e. rename_expr (\i. i) e = e
Proof
  Induct >> simp[rename_expr_def]
QED

Theorem rename_expr_compose:
  !e r s. rename_expr s (rename_expr r e) = rename_expr (s o r) e
Proof
  Induct >> simp[rename_expr_def]
QED

Theorem interpret_reindexed:
  !e env expanded rho.
    (!i f. (i,f) IN source_reads e ==>
       read_field env i f = read_field expanded (rho i) f) ==>
    interpret expanded (rename_expr rho e) = interpret env e
Proof
  Induct >> simp[rename_expr_def,source_reads_def,interpret_def] >> metis_tac[]
QED

Theorem compiled_reindexed:
  (!i f. (i,f) IN source_reads e ==>
    read_field env i f = read_field expanded (rho i) f) ==>
  eval_expr expanded (compile_source (rename_expr rho e)) =
  eval_expr env (compile_source e)
Proof
  simp[source_lowering_correct,interpret_reindexed]
QED

(* Every addressable field can be queried directly, including the issuing
   slot. Thus equal answers alone do not make the replacement transparent. *)
Theorem all_reindexed_observations:
  (!e. eval_expr expanded (compile_source (rename_expr rho e)) =
       eval_expr env (compile_source e)) <=>
  (!i f. read_field expanded (rho i) f = read_field env i f)
Proof
  eq_tac
  >- (strip_tac >> rpt gen_tac >>
      first_x_assum (qspec_then `Field i f` mp_tac) >>
      simp[source_lowering_correct,rename_expr_def,interpret_def])
  >> metis_tac[compiled_reindexed]
QED

Definition lift_row_def:
  lift_row before_count added i =
    if i < before_count then i else i + added
End

Theorem safe_index_drop_prefix[local]:
  !xs ys i. safe_index (xs ++ ys) (i + LENGTH xs) = safe_index ys i
Proof
  Induct >> simp[safe_index_def,ADD_CLAUSES]
QED

Theorem inserting_rows:
  !pre extra post i.
    safe_index (pre ++ extra ++ post)
      (lift_row (LENGTH pre) (LENGTH extra) i) =
    safe_index (pre ++ post) i
Proof
  Induct
  >- simp[lift_row_def,safe_index_drop_prefix]
  >> gen_tac >> gen_tac >> gen_tac >> Cases >>
     simp[lift_row_def,safe_index_def,ADD_CLAUSES] >>
     first_x_assum (qspecl_then [`extra`,`post`,`n`] mp_tac) >>
     Cases_on `n < LENGTH pre` >> simp[lift_row_def]
QED

(* Inserting any statements before an exposed row leaves all the previous
   projections available under the reindexing. Replacing the exposed row
   itself may change observations; compiled_reindexed then states exactly
   which field agreement suffices for that particular client expression. *)
Theorem compiled_after_insertion:
  eval_expr (pre ++ extra ++ post)
    (compile_source (rename_expr (lift_row (LENGTH pre) (LENGTH extra)) e)) =
  eval_expr (pre ++ post) (compile_source e)
Proof
  irule compiled_reindexed >> simp[read_field_def,inserting_rows]
QED
