Theory dynamicCharts
Ancestors
  clockClass observerCalibration foliationClock observerRepair witnessTransport commonWitness list option relation arithmetic

(* A name resolves to a leaf/cut flag, a level, and a complete event grading.
   Every name in one chart uses the same DAG, catalog, and immutable offers. *)
Type chart_schedule = ``:num -> (bool # num # (num # num) list) option``

Definition chart_rows_def:
  chart_rows (offers:num -> num list) members =
    MAP (\r. (catalog_id r, offers (catalog_id r))) members
End

Definition vat_chart_def:
  vat_chart anchor grp edges catalog offers (schedule:chart_schedule) key =
    case schedule key of
      NONE => NONE
    | SOME (leaf,level,ranks) =>
      OPTION_MAP (chart_rows offers)
        (clock_class anchor leaf level grp ranks edges catalog)
End

Theorem chart_registered_admission:
  schedule key = SOME (leaf,level,ranks) ==>
  (IS_SOME (vat_chart anchor grp edges catalog offers schedule key) <=>
   valid_clock ranks edges /\ catalog_ok ranks catalog)
Proof
  simp[vat_chart_def,clock_class_admission,IS_SOME_MAP]
QED

Definition in_chart_fiber_def:
  in_chart_fiber anchor grp catalog leaf level ranks id <=>
    (?r. MEM r catalog /\ catalog_group r = grp /\ catalog_id r = id) /\
    (?a. MEM a catalog /\ catalog_group a = grp /\ catalog_id a = anchor) /\
    ?t. rank_of anchor ranks = SOME t /\ rank_of id ranks = SOME t /\
        (if leaf then t = level else t <= level)
End

Theorem chart_row_exact:
  schedule key = SOME (leaf,level,ranks) /\
  vat_chart anchor grp edges catalog offers schedule key = SOME cases ==>
  (MEM (id,alternatives) cases <=>
    in_chart_fiber anchor grp catalog leaf level ranks id /\ alternatives = offers id)
Proof
  strip_tac >>
  Cases_on `clock_class anchor leaf level grp ranks edges catalog` >>
  gvs[vat_chart_def,chart_rows_def,MEM_MAP,in_chart_fiber_def] >>
  drule clock_class_exact >> metis_tac[]
QED

Theorem chart_cases_concurrent:
  schedule key = SOME (leaf,level,ranks) /\
  vat_chart anchor grp edges catalog offers schedule key = SOME cases /\
  MEM (i,x) cases /\ MEM (j,y) cases ==>
  ~TC (\u v. MEM (u,v) edges) i j
Proof
  strip_tac >>
  `in_chart_fiber anchor grp catalog leaf level ranks i /\
   in_chart_fiber anchor grp catalog leaf level ranks j`
     by metis_tac[chart_row_exact] >>
  `valid_clock ranks edges` by metis_tac[chart_registered_admission,IS_SOME_DEF] >>
  fs[in_chart_fiber_def] >> metis_tac[same_leaf_concurrent,SOME_11]
QED

Theorem chart_common_exact:
  schedule key = SOME (leaf,level,ranks) /\
  vat_chart anchor grp edges catalog offers schedule key = SOME cases ==>
  (common_value cases witness <=>
    !id. in_chart_fiber anchor grp catalog leaf level ranks id ==>
         MEM witness (offers id))
Proof
  simp[common_value_exact] >> metis_tac[chart_row_exact]
QED

(* One custodian, one sealed catalog: an ID retains its entire contract across
   these chart transitions. The transport debt is precisely the geometric
   difference of the observation fibers, with the local contract attached. *)
Theorem chart_reclock_debt:
  schedule old = SOME (l,k,rs) /\ schedule new = SOME (l',k',rs') /\
  vat_chart a g es rows offers schedule old = SOME before_rows /\
  vat_chart a g es rows offers schedule new = SOME after_rows ==>
  (MEM (id,alts) (transport_debt before_rows after_rows) <=>
   alts = offers id /\ in_chart_fiber a g rows l' k' rs' id /\
   ~in_chart_fiber a g rows l k rs id)
Proof
  strip_tac >> simp[debt_exact] >> metis_tac[chart_row_exact]
QED

Theorem same_rank_after_recalibration:
  (!m n. m < n ==> f m < f n) ==>
  (rank_of x (recalibrate f rs) = rank_of y (recalibrate f rs) <=>
   rank_of x rs = rank_of y rs)
Proof
  strip_tac >>
  `!a b. (f a = f b <=> a = b)` by
    metis_tac[strict_calibration_order,LESS_EQUAL_ANTISYM,LESS_EQ_REFL] >>
  Cases_on `rank_of x rs` >> Cases_on `rank_of y rs` >>
  simp[calibration_ranks]
QED

Theorem chart_recalibration:
  (!m n. m < n ==> f m < f n) /\ valid_clock rs es /\
  schedule old = SOME (leaf,k,rs) /\
  schedule new = SOME (leaf,f k,recalibrate f rs) ==>
  vat_chart a g es rows offers schedule new =
  vat_chart a g es rows offers schedule old
Proof
  strip_tac >>
  `!members. anchor_class a (recalibrate f rs) members = anchor_class a rs members` by
    (gen_tac >>
     `(\r. rank_of (catalog_id r) (recalibrate f rs) = rank_of a (recalibrate f rs)) =
      (\r. rank_of (catalog_id r) rs = rank_of a rs)` by
       (simp[FUN_EQ_THM] >> metis_tac[same_rank_after_recalibration]) >>
     simp[anchor_class_def]) >>
  simp[vat_chart_def,clock_class_def,recalibrated_view_exact] >>
  Cases_on `view_members leaf k g rs es rows` >> simp[]
QED

Definition dock_clock_def:
  dock_clock (slot:num) =
    if slot = 0 \/ slot = 2 then SOME (F,2,[(0n,0n);(11,1);(13,2)])
    else if slot = 1 then SOME (F,2,[(0,0);(11,1);(13,1)])
    else NONE
End

Definition dock_edges_def:
  dock_edges = [(0n,11n);(0,13)]
End

Definition dock_catalog_def:
  dock_catalog = [[0n;0;20;80;6;41;1];[11;7;20;80;6;41;1];[13;7;20;80;6;41;1]]
End

Definition dock_offers_def:
  dock_offers (id:num) = if id = 11 then [23n] else if id = 13 then [19;23] else []
End

Definition dock_chart_def:
  dock_chart = vat_chart 11 7 dock_edges dock_catalog dock_offers dock_clock
End

Theorem dock_chart_cases[simp]:
  dock_chart 0 = SOME [(11,[23n])] /\
  dock_chart 1 = SOME [(11,[23]);(13,[19;23])] /\
  dock_chart 2 = SOME [(11,[23])]
Proof
  EVAL_TAC
QED

Theorem dock_reclock_new_fiber:
  let old = [(0n,0n);(11,1);(13,2)] in
  let merged = [(0,0);(11,1);(13,1)] in
    valid_clock old dock_edges /\ valid_clock merged dock_edges /\
    clock_cut 2 old = clock_cut 2 merged /\
    view_members F 2 7 old dock_edges dock_catalog =
      view_members F 2 7 merged dock_edges dock_catalog /\
    transport_debt (THE (dock_chart 0)) (THE (dock_chart 1)) = [(13,[19;23])] /\
    common_value (THE (dock_chart 1)) 23
Proof
  EVAL_TAC
QED

val _ = List.app (fn (name,th) => if null (hyp th) then () else raise Fail name)
  (DB.thms "dynamicCharts");
