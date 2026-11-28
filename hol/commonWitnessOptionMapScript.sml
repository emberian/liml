Theory commonWitnessOptionMap
Ancestors list rich_list option arithmetic

(* A port supplies one receiving position for every position in the source
   offer. A witness certificate may have chosen either occurrence of a
   repeated value. The wire preserves its particular address. *)
Definition cwm_valid_def:
  cwm_valid (xs:num list) ys js <=>
    LENGTH js = LENGTH xs /\
    !i. i < LENGTH xs ==> EL i js < LENGTH ys /\ EL (EL i js) ys = EL i xs
End
Definition cwm_id_def:
  cwm_id (xs:num list) = COUNT_LIST (LENGTH xs)
End
Definition cwm_comp_def:
  cwm_comp (f:num list) (g:num list) = MAP (λi. EL i g) f
End
Theorem cwm_step:
  cwm_valid xs ys js /\ i < LENGTH xs /\ EL i xs = w ==>
    EL i js < LENGTH ys /\ EL (EL i js) ys = w
Proof simp[cwm_valid_def]
QED
Theorem cwm_member:
  cwm_valid xs ys js ==> !x. MEM x xs ==> MEM x ys
Proof simp[cwm_valid_def,MEM_EL] >> metis_tac[]
QED
Theorem cwm_identity:
  cwm_valid xs xs (cwm_id xs)
Proof simp[cwm_valid_def,cwm_id_def,EL_COUNT_LIST,LENGTH_COUNT_LIST]
QED
Theorem cwm_composes:
  cwm_valid xs ys f /\ cwm_valid ys zs g ==> cwm_valid xs zs (cwm_comp f g)
Proof simp[cwm_valid_def,cwm_comp_def] >> rpt strip_tac >> simp[EL_MAP] >> metis_tac[]
QED
Theorem cwm_id_left:
  cwm_valid xs ys f ==> cwm_comp (cwm_id xs) f = f
Proof strip_tac >> rewrite_tac[Once LIST_EQ_REWRITE] >>
  fs[cwm_valid_def,cwm_comp_def,cwm_id_def,EL_MAP,EL_COUNT_LIST,LENGTH_COUNT_LIST]
QED
Theorem cwm_id_right:
  cwm_valid xs ys f ==> cwm_comp f (cwm_id ys) = f
Proof strip_tac >> rewrite_tac[Once LIST_EQ_REWRITE] >>
  fs[cwm_valid_def,cwm_comp_def,cwm_id_def,EL_MAP,EL_COUNT_LIST,LENGTH_COUNT_LIST]
QED
Theorem cwm_comp_assoc:
  cwm_valid xs ys f /\ cwm_valid ys zs g /\ cwm_valid zs ws h ==>
    cwm_comp (cwm_comp f g) h = cwm_comp f (cwm_comp g h)
Proof strip_tac >> rewrite_tac[Once LIST_EQ_REWRITE] >>
  fs[cwm_valid_def,cwm_comp_def,EL_MAP] >> rpt strip_tac >> simp[EL_MAP]
QED

(* The canonical map chooses the first occurrence of each value. An authored
   vector can choose other occurrences. Membership decides map existence. *)
Definition cwm_first_def:
  cwm_first xs ys = MAP (λx:num. THE (INDEX_OF x ys)) xs
End
Triviality cwm_index:
  MEM x ys ==> THE (INDEX_OF x ys) < LENGTH ys /\ EL (THE (INDEX_OF x ys)) ys = x
Proof Cases_on `INDEX_OF x ys` >> gvs[INDEX_OF_eq_NONE,INDEX_OF_eq_SOME]
QED
Theorem cwm_first_exact:
  cwm_valid xs ys (cwm_first xs ys) <=> !x. MEM x xs ==> MEM x ys
Proof
  eq_tac >- metis_tac[cwm_member] >>
  simp[cwm_valid_def,cwm_first_def,EL_MAP] >> metis_tac[cwm_index,MEM_EL]
QED
Theorem cwm_exists:
  (?js. cwm_valid xs ys js) <=> !x. MEM x xs ==> MEM x ys
Proof metis_tac[cwm_first_exact,cwm_member]
QED

(* Candle closes its rule over a ternary predicate of scope, event, and
   candidate. Reindex at the receiving scope AND the receiving event. *)
Definition cwm_rule_def:
  cwm_rule (P:num list -> num -> num -> bool) scope event offers w <=>
    (EVERY (P scope event) offers ==> P scope event w)
End
Theorem cwm_premises_exact:
  (?js. cwm_valid xs ys js) <=>
    !P:num list -> num -> num -> bool.
       EVERY (P (scope:num list) (event:num)) ys ==> EVERY (P scope event) xs
Proof
  simp[cwm_exists,EVERY_MEM] >> eq_tac >> rpt strip_tac
  >- metis_tac[] >>
  first_x_assum (qspec_then `λs e x. MEM x ys` mp_tac) >> simp[]
QED
Theorem cwm_specializes:
  cwm_valid xs ys js /\ (!Q. cwm_rule Q old_scope old_event xs w) ==>
    cwm_rule P scope event ys w
Proof
  simp[cwm_rule_def,EVERY_MEM] >> rpt strip_tac >>
  qpat_x_assum `!Q. _`
    (qspec_then `λ(_ : num list) (_ : num) v. P scope event v` mp_tac) >>
  simp[] >> metis_tac[cwm_member]
QED
Theorem cwm_row_conclusion:
  MEM w xs /\ (!P. cwm_rule P scope event xs w) <=> MEM w xs
Proof simp[cwm_rule_def,EVERY_MEM] >> metis_tac[]
QED
Theorem cwm_witness_local:
  MEM w xs ==>
  ((MEM w ys /\ !P. cwm_rule P dest id ys w) <=>
    !i. i < LENGTH xs /\ EL i xs = w ==> ?j. j < LENGTH ys /\ EL j ys = w)
Proof simp[cwm_row_conclusion,MEM_EL] >> metis_tac[]
QED
