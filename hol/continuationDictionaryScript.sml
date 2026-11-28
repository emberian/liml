Theory continuationDictionary
Ancestors continuationDiscriminator list pred_set option pair arithmetic

(* A vat owns the numbering it already issued. Read incoming signatures in
   encounter order and allocate each new one once, at the end of that table.
   The order chosen for the initial table can be the static cdi_values order. *)
Definition cdd_extend_def:
  cdd_extend table [] = table /\
  cdd_extend table (v::rest) =
    cdd_extend (if MEM v table then table else table ++ [v]) rest
End

Theorem cdd_compose:
  !xs table ys. cdd_extend (cdd_extend table xs) ys = cdd_extend table (xs ++ ys)
Proof Induct >> simp[cdd_extend_def]
QED

Theorem cdd_member:
  !xs table v. MEM v (cdd_extend table xs) <=> MEM v table \/ MEM v xs
Proof Induct >> simp[cdd_extend_def] >> rw[] >> simp[] >> metis_tac[]
QED

Theorem cdd_distinct:
  !xs table. ALL_DISTINCT table ==> ALL_DISTINCT (cdd_extend table xs)
Proof Induct >> simp[cdd_extend_def] >> rw[] >> metis_tac[ALL_DISTINCT_APPEND,MEM,ALL_DISTINCT]
QED

Theorem cdd_prefix:
  !xs table. ?delta. cdd_extend table xs = table ++ delta
Proof
  Induct >- simp[cdd_extend_def] >> rpt gen_tac >> simp[cdd_extend_def] >>
  Cases_on `MEM h table` >> simp[] >>
  first_x_assum (qspec_then `table ++ [h]` strip_assume_tac) >>
  qexists_tac `h::delta` >> simp[]
QED

(* Split the actual allocated suffix from the old IDs. Its length charges
   precisely the newly observed signatures; duplicates have zero cost. *)
Theorem cdd_new_slots:
  ALL_DISTINCT table ==>
  ?delta. cdd_extend table xs = table ++ delta /\ ALL_DISTINCT delta /\
    set delta = set xs DIFF set table /\
    LENGTH delta = CARD (set xs DIFF set table)
Proof
  strip_tac >> qspecl_then [`xs`,`table`] strip_assume_tac cdd_prefix >>
  qexists_tac `delta` >> simp[] >>
  `ALL_DISTINCT (table ++ delta)` by metis_tac[cdd_distinct] >>
  fs[ALL_DISTINCT_APPEND] >>
  `set delta = set xs DIFF set table` by
    (simp[EXTENSION] >> metis_tac[cdd_member,MEM_APPEND]) >>
  `LENGTH delta = CARD (set xs DIFF set table)` by metis_tac[ALL_DISTINCT_CARD_LIST_TO_SET] >>
  fs[]
QED

Theorem cdd_read_old:
  i < LENGTH table ==> EL i (cdd_extend table xs) = EL i table
Proof
  strip_tac >> qspecl_then [`xs`,`table`] strip_assume_tac cdd_prefix >>
  simp[EL_APPEND_EQN]
QED

Theorem cdd_index_old:
  ALL_DISTINCT table /\ MEM v table ==>
  INDEX_OF v (cdd_extend table xs) = INDEX_OF v table
Proof
  strip_tac >> Cases_on `INDEX_OF v table` >- fs[INDEX_OF_eq_NONE] >>
  fs[INDEX_OF_eq_SOME] >>
  qspecl_then [`xs`,`table`] strip_assume_tac cdd_prefix >>
  simp[EL_APPEND_EQN] >> metis_tac[LESS_TRANS]
QED

Definition cdd_add_rows_def:
  cdd_add_rows table rows chart sigof here =
    cdd_extend table (MAP sigof (FILTER (λr. chart r = here) rows))
End

Theorem cdd_add_rows_compose:
  cdd_add_rows (cdd_add_rows table xs chart sigof here) ys chart sigof here =
    cdd_add_rows table (xs ++ ys) chart sigof here
Proof simp[cdd_add_rows_def,cdd_compose,FILTER_APPEND_DISTRIB]
QED

(* One may start with *any* sound numbering of the original fiber. A growing
   fiber's stable table occupies exactly as many slots as a fresh optimum. *)
Theorem cdd_stays_optimal:
  ALL_DISTINCT table /\ set table = set (cdi_values rows chart sigof here) ==>
  LENGTH (cdd_add_rows table more chart sigof here) =
    LENGTH (cdi_values (rows ++ more) chart sigof here)
Proof
  strip_tac >>
  `set (cdd_add_rows table more chart sigof here) = set (cdi_values (rows ++ more) chart sigof here)` by
    (simp[EXTENSION,cdd_add_rows_def,cdd_member,MEM_MAP,MEM_FILTER,cdi_member,MEM_APPEND] >>
     fs[EXTENSION,cdi_member] >> metis_tac[]) >>
  `ALL_DISTINCT (cdd_add_rows table more chart sigof here)`
    by simp[cdd_add_rows_def,cdd_distinct] >>
  metis_tac[ALL_DISTINCT_CARD_LIST_TO_SET,cdi_size]
QED

Theorem cdd_issued_label:
  MEM r rows ==>
  INDEX_OF (sigof r)
    (cdd_add_rows (cdi_values rows chart sigof (chart r)) more chart sigof (chart r)) =
  SOME (cdi_label rows chart sigof r)
Proof
  strip_tac >>
  `MEM (sigof r) (cdi_values rows chart sigof (chart r))` by (simp[cdi_member] >> metis_tac[]) >>
  `ALL_DISTINCT (cdi_values rows chart sigof (chart r))` by simp[cdi_values_def] >>
  simp[cdd_add_rows_def,cdd_index_old,cdi_label_def,cdi_code_def] >>
  Cases_on `INDEX_OF (sigof r) (cdi_values rows chart sigof (chart r))` >> fs[INDEX_OF_eq_NONE]
QED
