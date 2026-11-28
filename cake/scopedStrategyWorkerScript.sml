Theory scopedStrategyWorker
Ancestors scopedStrategyDecision scopedStrategyProjection scopedStrategyCoverage receiptRepairPlan
          receiptRepairExecution vatTranslation requestMoveExecution ml_translator list option

(* The released scalar worker checks the receiving bank, after the resident
   has selected its origins and fresh labels. A 1 certifies that a route is
   available per target case. The donor still has to prove the fresh cases. *)
Theorem ssw_worker_projects:
  AppReturns (LIST_TYPE NUM
    (rrx_packet (rrf_plan options rows) (ssp_bank origins fresh)))
    vat_wire_v (LIST_TYPE NUM out) <=>
  out = [1; if IS_SOME (ssp_project options origins fresh rows) then 1 else 0]
Proof simp[rrx_worker_exact,ssp_project_coverage]
QED

Theorem ssw_resident_worker:
  ssd_resident desc aliases names p ctx tickets proofWords originWords
    catalog eligible declared keys rows = SOME (SOME (kept,owed)) /\ w = ssd_witness ctx ==>
  (AppReturns (LIST_TYPE NUM
    (rrx_packet (rrf_plan (rrf_menu catalog eligible declared w) rows)
                (ssp_bank kept (MAP FST owed))))
    vat_wire_v (LIST_TYPE NUM out) <=> out = [1;1])
Proof
  strip_tac >> drule_all ssd_resident_witness >> strip_tac >>
  asm_rewrite_tac[ssw_worker_projects,IS_SOME_DEF]
QED

(* Changing the selected bank by withholding even one genuinely uncovered
   case is observable in the worker, for arbitrary numbers of rows and tokens. *)
Theorem ssw_withheld_label:
  MEM row (ssc_debts (ssp_offers options) keys rows) /\ ~MEM (FST row) fresh ==>
  (AppReturns (LIST_TYPE NUM
    (rrx_packet (rrf_plan options rows) (ssp_bank keys fresh)))
    vat_wire_v (LIST_TYPE NUM out) <=> out = [1;0])
Proof
  strip_tac >> simp[ssw_worker_projects] >>
  Cases_on `ssp_project options keys fresh rows` >> simp[] >>
  metis_tac[ssp_least_donor_labels]
QED
