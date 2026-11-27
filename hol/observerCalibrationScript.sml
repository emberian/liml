Theory observerCalibration
Ancestors
  observerRepair foliationClock list arithmetic
(* A new clock program may only change the numerical calibration. The
   comparison is at the correspondingly relabeled level. Both inclusive
   cuts and simultaneous leaves retain the very same ordered catalog rows. *)
Theorem rank_selected_recalibration:
  (!m n. m < n ==> f m < f n) ==>
  (rank_selected leaf (f level) (recalibrate f ranks) id =
   rank_selected leaf level ranks id)
Proof
  strip_tac >>
  `!a b. (f a = f b <=> a = b)` by
    metis_tac[strict_calibration_order,LESS_EQUAL_ANTISYM,LESS_EQ_REFL] >>
  Cases_on `rank_of id ranks` >> Cases_on `leaf` >>
  simp[rank_selected_def,calibration_ranks] >> metis_tac[strict_calibration_order]
QED

Theorem recalibrated_view_exact:
  (!m n. m < n ==> f m < f n) /\ valid_clock ranks edges ==>
  view_members leaf (f level) group (recalibrate f ranks) edges rows =
  view_members leaf level group ranks edges rows
Proof
  strip_tac >>
  `valid_clock (recalibrate f ranks) edges` by metis_tac[calibrated_clock_valid] >>
  `catalog_ok (recalibrate f ranks) rows = catalog_ok ranks rows` by
    simp[catalog_ok_exact,calibration_vertices] >>
  `selected_row leaf (f level) group (recalibrate f ranks) =
   selected_row leaf level group ranks` by
    (simp[FUN_EQ_THM,selected_row_def] >> metis_tac[rank_selected_recalibration]) >>
  simp[view_members_def]
QED
