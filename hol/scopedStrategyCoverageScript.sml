Theory scopedStrategyCoverage
Ancestors list rich_list pair option

(* A receiving strategy supplies the enabled receipts in priority order.
   One receipt can cover several active cases. After accepting it, the scan
   considers only the cases that still need a source. *)
Definition ssc_keep_def:
  ssc_keep (offers:num -> (num # num list) -> bool) [] rows = [] /\
  ssc_keep offers (k::ks) rows =
    if EXISTS (offers k) rows then
      k::ssc_keep offers ks (FILTER (λr. ~offers k r) rows)
    else ssc_keep offers ks rows
End

Theorem ssc_order:
  !keys rows. sublist (ssc_keep offers keys rows) keys
Proof
  Induct >> simp[ssc_keep_def,sublist_nil] >>
  rpt gen_tac >> IF_CASES_TAC >> simp[] >> metis_tac[sublist_cons,sublist_cons_include]
QED

(* The compact list preserves the identity of the first paying receipt
   for each active case, even when several receipts could fund it. *)
Theorem ssc_first:
  !keys rows row. MEM row rows ==>
    FIND (λk. offers k row) (ssc_keep offers keys rows) =
    FIND (λk. offers k row) keys
Proof
  Induct >- simp[ssc_keep_def] >>
  rpt gen_tac >> strip_tac >> simp[ssc_keep_def] >>
  Cases_on `EXISTS (offers h) rows` >> simp[FIND_thm] >>
  Cases_on `offers h row` >> simp[FIND_thm] >> fs[EXISTS_MEM,EVERY_MEM,combinTheory.o_DEF] >>
  TRY (first_x_assum irule >> simp[MEM_FILTER]) >> metis_tac[]
QED

Triviality ssc_find_present:
  !ks. IS_SOME (FIND test ks) <=> EXISTS test ks
Proof Induct >> simp[FIND_thm] >> rw[]
QED

Theorem ssc_coverage:
  MEM row rows ==>
    ((?k. MEM k (ssc_keep offers keys rows) /\ offers k row) <=>
     ?k. MEM k keys /\ offers k row)
Proof
  strip_tac >>
  mp_tac (Q.SPECL [`keys`,`rows`,`row`] ssc_first) >> simp[] >>
  disch_then (mp_tac o AP_TERM ``IS_SOME :num option -> bool``) >>
  simp[ssc_find_present,EXISTS_MEM]
QED

(* The selected keys are exactly the winners of at least one row. A later
   key can also offer that row, but its position cannot displace the winner. *)
Theorem ssc_winners:
  !keys rows. MEM k (ssc_keep offers keys rows) <=>
    ?row. MEM row rows /\ FIND (λi. offers i row) keys = SOME k
Proof
  Induct >- simp[ssc_keep_def,FIND_thm] >>
  rpt gen_tac >> simp[ssc_keep_def] >> Cases_on `EXISTS (offers h) rows` >>
  simp[FIND_thm,MEM_FILTER] >> fs[EXISTS_MEM,EVERY_MEM,combinTheory.o_DEF] >>
  `!b v. ((if b then SOME h else v) = SOME k) <=>
    (b /\ h = k) \/ (~b /\ v = SOME k)` by (Cases >> simp[]) >>
  simp[] >> metis_tac[]
QED

Definition ssc_debts_def:
  ssc_debts offers keys rows =
    FILTER (λrow. ~EXISTS (λk. offers k row) keys) rows
End

Theorem ssc_debts_exact:
  ssc_debts offers (ssc_keep offers keys rows) rows = ssc_debts offers keys rows
Proof
  pure_rewrite_tac[ssc_debts_def,FILTER_EQ,EXISTS_MEM] >>
  rpt strip_tac >> BETA_TAC >> metis_tac[ssc_coverage]
QED

Definition ssc_bank_def:
  ssc_bank offers fresh keys rows =
    let kept = ssc_keep offers keys rows;
        debts = ssc_debts offers kept rows
    in if EVERY fresh debts then SOME (kept,debts) else NONE
End

Theorem ssc_bank_exists:
  IS_SOME (ssc_bank offers fresh keys rows) <=>
  !row. MEM row rows ==> (?k. MEM k keys /\ offers k row) \/ fresh row
Proof
  simp[ssc_bank_def,LET_THM,ssc_debts_exact] >>
  IF_CASES_TAC >> fs[ssc_debts_def,EVERY_MEM,MEM_FILTER,EXISTS_MEM] >> metis_tac[]
QED

Theorem ssc_bank_exact:
  ssc_bank offers fresh keys rows = SOME (kept,debts) <=>
  kept = ssc_keep offers keys rows /\ debts = ssc_debts offers keys rows /\ EVERY fresh debts
Proof
  simp[ssc_bank_def,ssc_debts_exact,LET_THM] >> metis_tac[]
QED
