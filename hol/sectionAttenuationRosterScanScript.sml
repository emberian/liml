Theory sectionAttenuationRosterScan
Ancestors sectionAttenuationRoster sectionDisclosure sectionDisclosureInterface list rich_list option arithmetic

(* This implementation receives only a public reader. Neither a parent
   cardinality nor the parent list is an input. The budget makes an
   incomplete scan explicit. A missing slot certifies absence. *)
Definition sar_scan_def:
  sar_scan 0 read pos names = (if names = [] then SOME T else NONE) /\
  sar_scan (SUC n) read pos names =
    if names = [] then SOME T
    else case read (SDSlot pos) of
      SDLocal exists name =>
        if exists then sar_scan n read (SUC pos) (FILTER (λa. a <> name) names) else SOME F
    | _ => NONE
End

Triviality sar_scan_remove:
  EVERY (λa. MEM a (x::xs)) names <=>
  EVERY (λa. MEM a xs) (FILTER (λa. a <> x) names)
Proof simp[EVERY_MEM,MEM_FILTER] >> metis_tac[]
QED

Theorem sar_scan_exact:
  !xs names fuel read pos.
    (!i. i < sar_depth names xs ==>
       read (SDSlot (pos + i)) = sd_local (oEL i xs)) ==>
    sar_scan fuel read pos names =
      if sar_depth names xs <= fuel then SOME (EVERY (λa. MEM a xs) names) else NONE
Proof
  Induct
  >- (rpt gen_tac >> Cases_on `names = []` >> Cases_on `fuel` >>
      simp[sar_depth_def,sar_scan_def] >> strip_tac >>
      Cases_on `names` >> gvs[oEL_def,sd_local_def]) >>
  rpt gen_tac >> Cases_on `names = []` >> Cases_on `fuel` >>
  pure_rewrite_tac[sar_scan_remove] >> simp[sar_depth_def,sar_scan_def] >> strip_tac >>
  `read (SDSlot pos) = SDLocal T h` by
    (qpat_x_assum `!i. i < _ ==> _` (qspec_then `0` mp_tac) >> simp[oEL_def,sd_local_def]) >>
  simp[sar_scan_remove] >> first_x_assum irule >> gen_tac >> strip_tac >>
  qpat_x_assum `!i. i < _ ==> _` (qspec_then `SUC i` mp_tac) >> simp[oEL_def,ADD_CLAUSES]
QED

Theorem sar_public_decision:
  sar_scan fuel (sd_read parent) 0 names =
    if LENGTH (sar_slots names (sd_labels parent)) <= fuel
    then SOME (EVERY (λa. MEM a (sd_labels parent)) names) else NONE
Proof
  simp[sar_slots_def,LENGTH_COUNT_LIST] >>
  irule sar_scan_exact >> simp[sd_read_def]
QED

Theorem sar_slots_installed:
  EVERY (sdi_installed methods) (sar_slots names roster) <=>
  names = [] \/ MEM 0 methods
Proof
  Cases_on `roster` >> Cases_on `names = []` >>
  simp[sar_slots_def,sar_depth_def,EVERY_MAP,EVERY_MEM,sdi_installed_def,
       sdi_method_def,MEM_COUNT_LIST,MEM_MAP,PULL_EXISTS,combinTheory.o_DEF] >> metis_tac[prim_recTheory.LESS_0]
QED
