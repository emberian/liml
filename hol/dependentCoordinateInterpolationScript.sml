Theory dependentCoordinateInterpolation
Ancestors
  dependentCoordinateProgram openImage alist list option pair arithmetic

(* Literal tests report false on an absent observation. Consequently the
   generated document matcher is total even on empty and ragged histories. *)
Definition dci_all_def:
  dci_all [] = DCPConst 1 /\
  dci_all ((term,value)::checks) =
    DCPOrElse (DCPIf term (DCPConst value) (dci_all checks) (DCPConst 0)) (DCPConst 0)
End

Theorem dci_all_exact:
  !checks. dcp_eval (dci_all checks) rows =
    SOME (if EVERY (λ(t,v). dcp_eval t rows = SOME v) checks then 1 else 0)
Proof
  Induct >> simp[dci_all_def,dcp_eval_def] >> gen_tac >> PairCases_on `h` >>
  simp[dci_all_def,dcp_eval_def] >> Cases_on `dcp_eval h0 rows` >> simp[] >> rw[] >> fs[]
QED

Definition dci_cells_def:
  dci_cells (rows:num list list) =
    (DCPRows,LENGTH rows)::
    FLAT (GENLIST
      (λi. (DCPWidth i,LENGTH (EL i rows))::
         GENLIST (λj. (DCPField i j,EL j (EL i rows))) (LENGTH (EL i rows)))
      (LENGTH rows))
End

Triviality dci_fetch:
  !xs i. oi_fetch xs i = if i < LENGTH xs then SOME (EL i xs) else NONE
Proof Induct >> simp[oi_fetch_def] >> gen_tac >> Cases >> simp[oi_fetch_def]
QED

Theorem dci_cells_equal:
  EVERY (λ(t,v). dcp_eval t ys = SOME v) (dci_cells xs) <=> ys = xs
Proof
  simp[dci_cells_def,EVERY_FLAT,EVERY_GENLIST,dcp_eval_def,dci_fetch] >>
  eq_tac >> rw[] >> gvs[] >>
  irule LIST_EQ >> simp[] >> rpt strip_tac >>
  first_x_assum (drule_then strip_assume_tac) >>
  irule LIST_EQ >> simp[] >> rpt strip_tac >> first_x_assum irule >> simp[]
QED

Definition dci_literal_def:
  dci_literal NONE = DCPFail /\ dci_literal (SOME n) = DCPConst n
End

Definition dci_compile_def:
  dci_compile [] = DCPFail /\
  dci_compile ((rows,out)::rest) =
    DCPIf (dci_all (dci_cells rows)) (DCPConst 1) (dci_literal out) (dci_compile rest)
End

Theorem dci_literal_value[simp]:
  dcp_eval (dci_literal value) rows = value
Proof Cases_on `value` >> simp[dci_literal_def,dcp_eval_def]
QED

(* All finite presentations admit an internal program. A deliberate refusal
   in the table can shadow a later row just like a numeric answer. *)
Theorem dci_compile_exact:
  !table. dcp_eval (dci_compile table) rows = OPTION_JOIN (ALOOKUP table rows)
Proof
  Induct >> simp[dci_compile_def,dcp_eval_def] >> gen_tac >> PairCases_on `h` >>
  simp[dci_compile_def,dcp_eval_def,dci_all_exact,dci_cells_equal] >>
  Cases_on `rows = h0` >> simp[]
QED

Theorem dci_roster:
  MEM rows roster ==>
  dcp_eval (dci_compile (MAP (λdoc. (doc,f doc)) roster)) rows = f rows
Proof
  simp[dci_compile_exact] >> Induct_on `roster` >> simp[] >>
  gen_tac >> Cases_on `h = rows` >> simp[] >> metis_tac[]
QED
