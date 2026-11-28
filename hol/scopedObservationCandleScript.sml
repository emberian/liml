Theory scopedObservationCandle
Ancestors scopedObservationImage scopedObservationTable finiteObservationOrder
          observerRefoliation list option pred_set

(* The observed-fiber certificate enumerates shared classes in the
   receiver's first-use order, just as it enumerates every added class. *)
Definition soi_shared_def:
  soi_shared left right =
    foo_first (FILTER (λv. MEM v (MAP SND left)) (MAP SND right))
End

Triviality soi_shared_mem:
  MEM v (soi_shared left right) <=>
    MEM v (MAP SND left) /\ MEM v (MAP SND right)
Proof simp[soi_shared_def,MEM_FILTER]
QED

Triviality soi_unseen_mem:
  MEM v (soi_unseen left right) <=>
    MEM v (MAP SND right) /\ ~MEM v (MAP SND left)
Proof simp[soi_unseen_def,MEM_FILTER] >> metis_tac[]
QED

Triviality soi_all_rows:
  soi_table read xs = SOME rows /\ soi_agrees read xs f ==>
  ((!i. i < LENGTH xs ==> P (f (i,EL i xs))) <=> EVERY P (MAP SND rows))
Proof
  strip_tac >> drule soi_table_mem >> fs[soi_agrees_def,EVERY_MEM] >>
  metis_tac[SOME_11]
QED

Triviality soi_some_rows:
  soi_table read xs = SOME rows /\ soi_agrees read xs f ==>
  ((?i. i < LENGTH xs /\ P (f (i,EL i xs))) <=> EXISTS P (MAP SND rows))
Proof
  strip_tac >> drule soi_table_mem >> fs[soi_agrees_def,EXISTS_MEM] >>
  metis_tac[SOME_11]
QED

(* Statement-level bridge to of_instance in candle/observed_fiber.py.
   Candle instantiates these finite tables using word encodings at a common
   width. Its local kernel independently checks that instance. *)
Theorem soi_observed_fiber_laws:
  soi_compare oldRead xs newRead ys = SOME (left,right,added,lost) /\
  soi_agrees oldRead xs f /\ soi_agrees newRead ys g ==>
  !P.
   ((!i. i < LENGTH xs ==> P (f (i,EL i xs))) ==>
      ((!j. j < LENGTH ys ==> P (g (j,EL j ys))) <=> EVERY P added)) /\
   ((!j. j < LENGTH ys ==> P (g (j,EL j ys))) ==>
      ((!i. i < LENGTH xs ==> P (f (i,EL i xs))) <=> EVERY P lost)) /\
   ((?j. j < LENGTH ys /\ P (g (j,EL j ys))) <=>
     EXISTS P (soi_shared left right ++ added)) /\
   ((?i. i < LENGTH xs /\ P (f (i,EL i xs))) <=>
     EXISTS P (soi_shared left right ++ lost))
Proof
  simp[soi_compare_exact] >> strip_tac >> gen_tac >>
  qpat_x_assum `added = _` SUBST_ALL_TAC >>
  qpat_x_assum `lost = _` SUBST_ALL_TAC >>
  imp_res_tac soi_all_rows >> imp_res_tac soi_some_rows >>
  asm_rewrite_tac[] >>
  simp[EVERY_MEM,EXISTS_MEM,soi_shared_mem,soi_unseen_mem] >>
  metis_tac[]
QED
