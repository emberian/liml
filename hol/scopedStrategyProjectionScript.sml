Theory scopedStrategyProjection
Ancestors scopedStrategyCoverage receiptRepairPlan receiptRepairAntichain list rich_list arithmetic option

(* The owner takes sources in the order supplied by its resident. Two
   different receipts may cover the same case with different occurrences. *)
Definition ssp_local_def:
  ssp_local menu [] = NONE /\
  ssp_local menu (k::ks) =
    case FIND (λr. case r of RRFDonor => F | RRFOrigin j i slots => j = k) menu of
      NONE => ssp_local menu ks | SOME r => SOME r
End

Definition ssp_route_def:
  ssp_route options origins fresh (row:num # num list) =
    case ssp_local (options row) origins of
      SOME r => SOME r
    | NONE => if MEM (FST row) fresh /\ MEM RRFDonor (options row)
              then SOME RRFDonor else NONE
End

Theorem ssp_find_origin:
  !menu. IS_SOME (FIND (λr. case r of RRFDonor => F | RRFOrigin j i slots => j = k) menu)
    <=> ?i slots. MEM (RRFOrigin k i slots) menu
Proof
  Induct >> simp[FIND_thm] >> Cases >> simp[] >> rw[] >> metis_tac[]
QED

Theorem ssp_local_exists:
  !ks. IS_SOME (ssp_local menu ks) <=>
        ?k i slots. MEM k ks /\ MEM (RRFOrigin k i slots) menu
Proof
  Induct >> simp[ssp_local_def] >> gen_tac >>
  Cases_on `FIND (λr. case r of RRFDonor => F | RRFOrigin j i slots => j = h) menu` >>
  gvs[ssp_local_def] >> metis_tac[ssp_find_origin,IS_SOME_DEF]
QED

Triviality ssp_found:
  !menu r. FIND (λr. case r of RRFDonor => F | RRFOrigin j i slots => j = k) menu = SOME r ==>
    MEM r menu /\ ?i slots. r = RRFOrigin k i slots
Proof
  Induct >> simp[FIND_thm] >> Cases >> simp[] >> rw[] >> gvs[] >> metis_tac[]
QED

Theorem ssp_local_first:
  !ks r. ssp_local menu ks = SOME r ==>
    ?left k right i slots. ks = left ++ [k] ++ right /\ r = RRFOrigin k i slots /\
      MEM r menu /\ (!j n ps. MEM j left ==> ~MEM (RRFOrigin j n ps) menu)
Proof
  Induct >> simp[ssp_local_def] >> rpt gen_tac >>
  Cases_on `FIND (λr. case r of RRFDonor => F | RRFOrigin j i slots => j = h) menu` >>
  simp[] >> strip_tac
  >- (first_x_assum drule >> strip_tac >>
      map_every qexists_tac [`h::left`,`k`,`right`,`i`,`slots`] >>
      simp[] >> metis_tac[ssp_find_origin,IS_SOME_DEF]) >>
  imp_res_tac ssp_found >> gvs[] >>
  map_every qexists_tac [`[]`,`ks`] >> simp[]
QED

Definition ssp_bank_def:
  ssp_bank origins fresh = MAP (λk:num. 2*k) origins ++ MAP (λl:num. 2*l+1) fresh
End

Triviality ssp_parity:
  (!k l:num. 2*k <> 2*l+1) /\ (!k l:num. 2*k+1 <> 2*l)
Proof
  `!l. ~EVEN (2*l+1)` by simp[EVEN_ADD,EVEN_DOUBLE] >> metis_tac[EVEN_DOUBLE]
QED

Theorem ssp_bank_origin[simp]:
  MEM (rrf_token row (RRFOrigin k i slots)) (ssp_bank origins fresh) <=> MEM k origins
Proof simp[rrf_token_def,ssp_bank_def,MEM_MAP,ssp_parity]
QED

Theorem ssp_bank_donor[simp]:
  MEM (rrf_token row RRFDonor) (ssp_bank origins fresh) <=> MEM (FST row) fresh
Proof simp[rrf_token_def,ssp_bank_def,MEM_MAP,ssp_parity]
QED

Theorem ssp_donor_exact:
  ssp_route options origins fresh row = SOME RRFDonor <=>
    MEM (FST row) fresh /\ MEM RRFDonor (options row) /\
    ~(?k i slots. MEM k origins /\ MEM (RRFOrigin k i slots) (options row))
Proof
  Cases_on `ssp_local (options row) origins` >> simp[ssp_route_def] >>
  imp_res_tac ssp_local_first >> gvs[] >> rw[] >>
  metis_tac[ssp_local_exists,IS_SOME_DEF]
QED

Theorem ssp_route_member:
  ssp_route options origins fresh row = SOME r ==>
    MEM r (options row) /\ MEM (rrf_token row r) (ssp_bank origins fresh)
Proof
  Cases_on `ssp_local (options row) origins` >> simp[ssp_route_def] >>
  rw[] >> gvs[] >> imp_res_tac ssp_local_first >> gvs[]
QED

Theorem ssp_route_covers:
  IS_SOME (ssp_route options origins fresh row) <=>
    ?r. MEM r (options row) /\ MEM (rrf_token row r) (ssp_bank origins fresh)
Proof
  eq_tac
  >- metis_tac[ssp_route_member,IS_SOME_EXISTS] >>
  strip_tac >> Cases_on `ssp_local (options row) origins` >>
  simp[ssp_route_def] >> Cases_on `r` >> gvs[] >>
  metis_tac[ssp_local_exists,IS_SOME_DEF]
QED

Definition ssp_project_def:
  ssp_project options origins fresh rows =
    OPT_MMAP (ssp_route options origins fresh) rows
End

Theorem ssp_project_coverage:
  IS_SOME (ssp_project options origins fresh rows) <=>
  rrp_authorizes (rrf_plan options rows) (ssp_bank origins fresh)
Proof
  pure_rewrite_tac[ssp_project_def,IS_SOME_OPT_MMAP,rrp_authorizes_def,rrf_plan_def,EVERY_MAP] >>
  simp[EVERY_MEM,EXISTS_MEM,MEM_MAP,ssp_route_covers] >> metis_tac[]
QED

Theorem ssp_project_selected:
  !rows routes. ssp_project options origins fresh rows = SOME routes ==>
    rrf_selected options (ssp_bank origins fresh) rows routes
Proof
  Induct >> simp[ssp_project_def,rrf_selected_def,OPTION_BIND_SOME,OPTION_MAP_EQ_SOME] >>
  rpt strip_tac >> gvs[ssp_project_def,rrf_selected_def] >> metis_tac[ssp_route_member]
QED

Definition ssp_offers_def:
  ssp_offers options k row <=> ?i slots. MEM (RRFOrigin k i slots) (options row)
End

Triviality ssp_paid_donor:
  ssp_route options origins fresh row = SOME r ==>
    (r = RRFDonor <=> !k. MEM k origins ==> ~ssp_offers options k row)
Proof
  Cases_on `ssp_local (options row) origins` >>
  simp[ssp_route_def,ssp_offers_def] >> rw[] >>
  imp_res_tac ssp_local_first >> gvs[] >> metis_tac[ssp_local_exists,IS_SOME_DEF]
QED

Theorem ssp_project_debts:
  !rows routes. ssp_project options origins fresh rows = SOME routes ==>
    rrf_debts routes rows =
    FILTER (λrow. ~EXISTS (λk. ssp_offers options k row) origins) rows
Proof
  Induct >> simp[ssp_project_def,OPTION_BIND_SOME,OPTION_MAP_EQ_SOME,rrf_debts_def] >>
  rpt strip_tac >> gvs[ssp_project_def] >>
  drule ssp_paid_donor >> simp[rrf_debts_def,EVERY_MEM,combinTheory.o_DEF] >>
  rw[] >> gvs[EVERY_MEM,combinTheory.o_DEF]
QED

Theorem ssp_target_witness_exact:
  ssp_project (rrf_menu catalog eligible declared w) origins fresh rows = SOME routes /\
  rrf_source_picks catalog w picks routes ==>
   ((?out. rrf_merge picks routes received = SOME out /\ valid_picks w out rows) <=>
    valid_picks w received (rrf_debts routes rows))
Proof metis_tac[ssp_project_selected,rrf_merge_exact]
QED

Triviality ssp_one_funded:
  IS_SOME (ssp_route options origins fresh row) <=>
    (?k. MEM k origins /\ ssp_offers options k row) \/
    (MEM (FST row) fresh /\ MEM RRFDonor (options row))
Proof
  rewrite_tac[ssp_route_covers,ssp_offers_def] >> eq_tac >> strip_tac
  >- (Cases_on `r` >> gvs[] >> metis_tac[]) >>
  metis_tac[ssp_bank_origin,ssp_bank_donor]
QED

Triviality ssp_pay_residual:
  EVERY (λrow. enabled row /\ MEM RRFDonor (options row))
    (ssc_debts (ssp_offers options) kept rows) ==>
  IS_SOME (ssp_project options kept
    (MAP FST (ssc_debts (ssp_offers options) kept rows)) rows)
Proof
  pure_rewrite_tac[ssp_project_def,IS_SOME_OPT_MMAP,EVERY_MAP] >>
  simp[EVERY_MEM,combinTheory.o_DEF,ssp_one_funded] >>
  rpt strip_tac >>
  rename1 `MEM row rows` >> Cases_on `?k. MEM k kept /\ ssp_offers options k row` >> simp[] >>
  `MEM row (ssc_debts (ssp_offers options) kept rows)` by
    (asm_simp_tac bool_ss [ssc_debts_def,MEM_FILTER,EXISTS_MEM] >>
     BETA_TAC >> metis_tac[]) >>
  simp[MEM_MAP] >> metis_tac[]
QED

Theorem ssp_bank_executes:
  ssc_bank (ssp_offers options)
    (λrow. enabled row /\ MEM RRFDonor (options row)) keys rows = SOME (kept,debts) ==>
  ?routes. ssp_project options kept (MAP FST debts) rows = SOME routes /\
    rrf_debts routes rows = debts /\
    rrf_selected options (ssp_bank kept (MAP FST debts)) rows routes
Proof
  strip_tac >> drule (iffLR ssc_bank_exact) >> strip_tac >>
  `ssc_debts (ssp_offers options) kept rows = debts` by simp[ssc_debts_exact] >>
  `IS_SOME (ssp_project options kept (MAP FST debts) rows)` by metis_tac[ssp_pay_residual] >>
  qpat_x_assum `IS_SOME _` (strip_assume_tac o REWRITE_RULE [IS_SOME_EXISTS]) >>
  qexists_tac `x` >> asm_rewrite_tac[] >>
  metis_tac[ssp_project_debts,ssc_debts_def,ssp_project_selected]
QED

(* Every successful alternative bank using those same prior receipts must pay
   for every member of the residual. An earlier certificate can cover many
   rows. Choosing direct evidence for one of them cannot shrink this debt. *)
Theorem ssp_least_donor_labels:
  ssp_project options keys fresh rows = SOME routes ==>
  !row. MEM row (ssc_debts (ssp_offers options) keys rows) ==> MEM (FST row) fresh
Proof
  strip_tac >>
  `IS_SOME (ssp_project options keys fresh rows)` by simp[] >>
  fs[ssp_project_def,IS_SOME_OPT_MMAP,EVERY_MAP,EVERY_MEM,ssp_one_funded,
     ssc_debts_def,MEM_FILTER,EXISTS_MEM,combinTheory.o_DEF] >> metis_tac[]
QED
