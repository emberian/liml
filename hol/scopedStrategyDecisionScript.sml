Theory scopedStrategyDecision
Ancestors scopedStrategyMenu scopedStrategyQueries scopedStrategyRank
          scopedStrategyProjection scopedStrategyCoverage receiptRepairPlan
          commonWitness list rich_list pair option arithmetic

(* Ordinals are assigned once on the complete menu, including the fresh
   tokens. Both the body and its queries may read this choice of cut. *)
Definition ssd_entries_def:
  ssd_entries menu = GENLIST (λi. (i, EL i menu)) (LENGTH menu)
End

Theorem ssd_entry_ordinal:
  MEM (i,token) (ssd_entries menu) <=> i < LENGTH menu /\ EL i menu = token
Proof simp[ssd_entries_def,MEM_GENLIST] >> metis_tac[]
QED

Definition ssd_grade_def:
  ssd_grade aliases program view cells (i,token) =
    ssq_score aliases (view token) i (cells i token) program
End

Definition ssd_enabled_def:
  ssd_enabled aliases program view cells i token <=>
    ?p history. ssq_inspect aliases (view token) i (cells i token) program history =
                SOME (SSQGrade T p)
End

Theorem ssd_enabled_grade:
  ssd_enabled aliases program view cells i token <=>
    ?p. ssd_grade aliases program view cells (i,token) = SOME (T,p)
Proof simp[ssd_enabled_def,ssd_grade_def,ssq_score_exact]
QED

Definition ssd_origins_def:
  ssd_origins [] = [] /\
  ssd_origins ((i,SSMOrigin k)::rest) = k::ssd_origins rest /\
  ssd_origins ((i,SSMFresh row)::rest) = ssd_origins rest
End

Theorem ssd_origins_member:
  !ranked. MEM k (ssd_origins ranked) <=> ?i. MEM (i,SSMOrigin k) ranked
Proof
  Induct >> simp[ssd_origins_def] >> Cases >> Cases_on `r` >>
  simp[ssd_origins_def] >> metis_tac[]
QED

Definition ssd_pay_def:
  ssd_pay options ranked row <=>
    (?i. MEM (i,SSMFresh row) ranked) /\ MEM RRFDonor (options row)
End

Definition ssd_result_def:
  ssd_result options rows ranked =
    ssc_bank (ssp_offers options)
      (ssd_pay options ranked)
      (ssd_origins ranked) rows
End

(* Even a blocked strategy can report the prospective payments it did allow,
   and the still-open cases. Both lists retain target order. *)
Definition ssd_partial_def:
  ssd_partial options rows ranked =
    let keys = ssd_origins ranked;
        due = ssc_debts (ssp_offers options) keys rows;
        pay = ssd_pay options ranked
    in (ssc_keep (ssp_offers options) keys rows, FILTER pay due, FILTER (λr. ~pay r) due)
End

Triviality ssd_filtered:
  (FILTER (λr. ~pay r) due = [] <=> EVERY pay due) /\
  (EVERY pay due ==> FILTER pay due = due)
Proof Induct_on `due` >> simp[] >> rw[] >> gvs[]
QED

Theorem ssd_partial_verdict:
  ssd_partial options rows ranked = (kept,fresh,openRows) ==>
  ssd_result options rows ranked = (if openRows = [] then SOME (kept,fresh) else NONE)
Proof
  simp_tac bool_ss [ssd_partial_def,ssd_result_def,ssc_bank_def,LET_THM,
                    ssc_debts_exact,pairTheory.PAIR_EQ] >>
  strip_tac >> rpt (qpat_x_assum `_ = _` (SUBST_ALL_TAC o SYM)) >>
  simp[ssd_filtered] >> rw[] >> metis_tac[ssd_filtered]
QED

Definition ssd_decide_def:
  ssd_decide desc aliases program view cells options rows menu =
    OPTION_MAP (ssd_result options rows)
      (ssr_rank desc (ssd_grade aliases program view cells) (ssd_entries menu))
End

(* Outer failure contains no verdict. Inner failure is the decision that
   enabled tokens, after successful policy execution everywhere, leave a debt. *)
Theorem ssd_reduced_everywhere:
  IS_SOME (ssd_decide desc aliases program view cells options rows menu) <=>
  !i token. i < LENGTH menu /\ EL i menu = token ==>
    ?history b p. ssq_inspect aliases (view token) i (cells i token) program history =
                  SOME (SSQGrade b p)
Proof
  pure_rewrite_tac[ssd_decide_def,IS_SOME_MAP,ssr_rank_defined] >>
  simp[EVERY_MEM,FORALL_PROD,
       ssd_entry_ordinal,IS_SOME_EXISTS,EXISTS_PROD,ssd_grade_def,ssq_score_exact] >>
  metis_tac[]
QED

Theorem ssd_choice_exact:
  ssd_decide desc aliases program view cells options rows menu = SOME verdict ==>
  (IS_SOME verdict <=>
    !row. MEM row rows ==>
       (?i k. MEM (i,SSMOrigin k) (ssd_entries menu) /\ ssp_offers options k row /\
              ssd_enabled aliases program view cells i (SSMOrigin k)) \/
       (MEM RRFDonor (options row) /\ ?i. MEM (i,SSMFresh row) (ssd_entries menu) /\
              ssd_enabled aliases program view cells i (SSMFresh row)))
Proof
  simp[ssd_decide_def,OPTION_MAP_EQ_SOME] >> strip_tac >> gvs[] >>
  simp[ssd_result_def,ssd_pay_def,ssc_bank_exists,ssd_origins_member] >>
  imp_res_tac ssr_rank_member >> asm_simp_tac bool_ss [ssd_enabled_grade] >>
  metis_tac[]
QED

Theorem ssd_choice_executes:
  ssd_decide desc aliases program view cells options rows menu = SOME (SOME (kept,owed)) ==>
  ?routes. ssp_project options kept (MAP FST owed) rows = SOME routes /\
           rrf_selected options (ssp_bank kept (MAP FST owed)) rows routes /\
           rrf_debts routes rows = owed
Proof
  simp[ssd_decide_def,ssd_result_def,OPTION_MAP_EQ_SOME] >> strip_tac >>
  rename1 `SOME _ = ssc_bank _ (ssd_pay options scored) _ _` >>
  mp_tac (Q.INST [`enabled` |-> `λrow. ?i:num. MEM (i,SSMFresh row) scored`,
                  `keys` |-> `ssd_origins (scored:(num # ssm_token) list)`,
                  `debts` |-> `owed`] ssp_bank_executes) >>
  simp[GSYM ssd_pay_def,ETA_THM] >> metis_tac[ETA_THM]
QED

(* The fully applied resident uses its declared lexical bindings and the
   same ordered rows for its pure queries and its funding decision. *)
Definition ssd_witness_def:
  ssd_witness (SSMContext owner pw pr root question witness) = witness
End

Definition ssd_resident_def:
  ssd_resident desc aliases names p ctx tickets proofWords originWords
    catalog eligible declared keys rows =
    let w = ssd_witness ctx; options = rrf_menu catalog eligible declared w in
    ssd_decide desc aliases p (ssm_view options rows proofWords originWords)
      (ssm_cells names ctx tickets options rows) options rows (ssm_menu options keys w rows)
End

Theorem ssd_typed_decides:
  ssq_wf (ssq_signatures aliases) (MAP ssm_type names) p ==>
  IS_SOME (ssd_resident desc aliases names p ctx tickets proofWords originWords
    catalog eligible declared keys rows)
Proof
  simp[ssd_resident_def,LET_THM,ssd_decide_def,IS_SOME_MAP,ssr_rank_defined,
       EVERY_MEM,FORALL_PROD,ssd_grade_def] >>
  strip_tac >> rpt gen_tac >> strip_tac >>
  metis_tac[ssq_score_total,ssm_cells_typed,IS_SOME_EQ_NOT_NONE]
QED

Theorem ssd_resident_witness:
  ssd_resident desc aliases names p ctx tickets proofWords originWords
    catalog eligible declared keys rows = SOME (SOME (kept,owed)) /\ w = ssd_witness ctx ==>
  ?routes. ssp_project (rrf_menu catalog eligible declared w) kept (MAP FST owed) rows = SOME routes /\
    rrf_debts routes rows = owed /\
    !picks received. rrf_source_picks catalog w picks routes ==>
      ((?out. rrf_merge picks routes received = SOME out /\ valid_picks w out rows) <=>
       valid_picks w received owed)
Proof
  simp[ssd_resident_def,LET_THM] >> strip_tac >>
  drule ssd_choice_executes >> strip_tac >> qexists_tac `routes` >>
  asm_rewrite_tac[] >> metis_tac[ssp_target_witness_exact]
QED
