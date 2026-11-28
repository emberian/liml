Theory sectionAttenuationRoster
Ancestors sectionDisclosure sectionDisclosureInterface arithmetic list rich_list option pair

(* Remove every request for this name at once. An empty request needs no
   parent call, even when the parent has no public roster entries. *)
Definition sar_depth_def:
  sar_depth (names:num list) [] = (if names = [] then 0 else 1) /\
  sar_depth names (x::xs) =
    (if names = [] then 0 else SUC (sar_depth (FILTER (λa. a <> x) names) xs))
End

Definition sar_slots_def:
  sar_slots names roster = MAP SDSlot (COUNT_LIST (sar_depth names roster))
End

Triviality sar_remove:
  EVERY (λa. MEM a (x::xs)) names <=>
  EVERY (λa. MEM a xs) (FILTER (λa. a <> x) names)
Proof simp[EVERY_MEM,MEM_FILTER] >> metis_tac[]
QED

Theorem sar_depth_bound:
  !xs names. sar_depth names xs <= SUC (LENGTH xs)
Proof Induct >> simp[sar_depth_def] >> rw[] >> simp[]
QED

Theorem sar_missing_depth:
  !xs names. ~EVERY (λa. MEM a xs) names ==>
             sar_depth names xs = SUC (LENGTH xs)
Proof
  Induct >- (Cases >> simp[sar_depth_def]) >>
  rpt gen_tac >> pure_rewrite_tac[sar_remove] >> strip_tac >>
  `names <> []` by (strip_tac >> gvs[]) >> simp[sar_depth_def] >> metis_tac[]
QED

Theorem sar_slots_empty[simp]:
  sar_slots [] xs = []
Proof Cases_on `xs` >> simp[sar_slots_def,sar_depth_def,COUNT_LIST_def]
QED

Triviality sar_depth_agree:
  !xs names ys.
    (!i. i < sar_depth names xs ==> oEL i xs = oEL i ys) ==>
    (EVERY (λa. MEM a xs) names <=> EVERY (λa. MEM a ys) names) /\
    sar_depth names xs = sar_depth names ys
Proof
  Induct >- (rpt gen_tac >> Cases_on `names = []` >> Cases_on `ys` >>
    simp[sar_depth_def,oEL_def]) >>
  rpt gen_tac >> Cases_on `names = []` >> Cases_on `ys` >>
  pure_rewrite_tac[sar_remove] >> simp[sar_depth_def] >> strip_tac >>
  qpat_assum `!i. i < _ ==> _` (qspec_then `0` (mp_tac o SIMP_RULE (srw_ss()) [oEL_def])) >>
  simp[] >> strip_tac >> gvs[] >> first_x_assum irule >> gen_tac >> strip_tac >>
  qpat_x_assum `!i. i < _ ==> _` (qspec_then `SUC i` (mp_tac o SIMP_RULE (srw_ss()) [oEL_def])) >>
  simp[]
QED

(* A receiver that sees these same slot replies on another parent stops
   at precisely the same slot, with precisely the same group decision. *)
Theorem sar_slots_agree:
  EVERY (λq. sd_read left q = sd_read right q) (sar_slots names (sd_labels left)) ==>
    (EVERY (λa. MEM a (sd_labels left)) names <=>
     EVERY (λa. MEM a (sd_labels right)) names) /\
    sar_slots names (sd_labels left) = sar_slots names (sd_labels right)
Proof
  strip_tac >>
  mp_tac (Q.SPECL [`sd_labels left`,`names`,`sd_labels right`] sar_depth_agree) >>
  impl_tac >- (rpt strip_tac >> fs[sar_slots_def,EVERY_MEM] >>
    first_x_assum (qspec_then `SDSlot i` mp_tac) >> simp[MEM_MAP,MEM_COUNT_LIST,sd_read_def]) >>
  strip_tac >> simp[sar_slots_def]
QED

