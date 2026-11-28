Theory scopedObservationImage
Ancestors scopedObservationTable finiteObservationOrder observerRefoliation
          list option pair arithmetic pred_set

(* A candidate is identified by its occurrence in the ordered menu. Two
   indistinguishable readings can arise from different candidate values,
   and a repeated candidate can be distinguished by its position. *)
Definition soi_reached_def:
  soi_reached xs = {(i,c) | i < LENGTH xs /\ c = EL i xs}
End

Definition soi_agrees_def:
  soi_agrees read xs observation <=>
    !i. i < LENGTH xs ==> read i (EL i xs) = SOME (observation (i,EL i xs))
End

Theorem soi_table_support:
  soi_table read xs = SOME rows /\ soi_agrees read xs f ==>
  set (MAP SND rows) = oro_support f (soi_reached xs)
Proof
  strip_tac >> rw[EXTENSION,oro_support_def,IN_IMAGE,soi_reached_def,EXISTS_PROD] >>
  drule soi_table_mem >> fs[soi_agrees_def] >> metis_tac[SOME_11]
QED

(* The receiving order determines the first enquiry for each new reading.
   Lost readings use the source order. Keep tables with multiplicity for
   auditing the ordinal and candidate used to establish each side. *)
Definition soi_unseen_def:
  soi_unseen held target =
    foo_first (FILTER (λv. ~MEM v (MAP SND held)) (MAP SND target))
End

Definition soi_compare_def:
  soi_compare oldRead xs newRead ys =
    OPTION_BIND (soi_table oldRead xs) (λleft.
      OPTION_MAP (λright. (left,right,soi_unseen left right,soi_unseen right left))
        (soi_table newRead ys))
End

Theorem soi_compare_exact:
  soi_compare f xs g ys = SOME (left,right,gained,lost) <=>
    soi_table f xs = SOME left /\ soi_table g ys = SOME right /\
    gained = soi_unseen left right /\ lost = soi_unseen right left
Proof simp[soi_compare_def,OPTION_BIND_SOME,OPTION_MAP_EQ_SOME] >> metis_tac[]
QED

Theorem soi_compare_fault:
  soi_compare f xs g ys = NONE <=>
    (?i. i < LENGTH xs /\ f i (EL i xs) = NONE) \/
    (?i. i < LENGTH ys /\ g i (EL i ys) = NONE)
Proof
  simp[GSYM soi_table_fault,soi_compare_def] >>
  Cases_on `soi_table f xs` >> Cases_on `soi_table g ys` >> simp[]
QED

Theorem soi_unseen_set:
  set (soi_unseen left right) = oro_new (set (MAP SND left)) (set (MAP SND right))
Proof simp[soi_unseen_def,oro_new_def,EXTENSION,MEM_FILTER] >> metis_tac[]
QED

Theorem soi_unseen_first:
  soi_unseen left right =
    FILTER (λv. ~MEM v (MAP SND left)) (foo_first (MAP SND right))
Proof simp[soi_unseen_def,foo_first_filter]
QED

Theorem soi_unseen_minimum:
  (!P. set (MAP SND left) SUBSET P ==>
     (set (MAP SND right) SUBSET P <=> set schedule SUBSET P)) ==>
  LENGTH (soi_unseen left right) <= LENGTH schedule
Proof
  rewrite_tac[oro_all_schedules] >> strip_tac >>
  simp[soi_unseen_def] >> irule foo_first_minimum >>
  fs[oro_new_def,EXTENSION,SUBSET_DEF,MEM_FILTER] >> metis_tac[]
QED

(* Applies to every pair of total mathematical readers agreeing with the
   two finite runs. The two programs may use different evidence journals. *)
Theorem soi_dual_residual:
  soi_compare f xs g ys = SOME (left,right,gained,lost) /\
  soi_agrees f xs beforeRead /\ soi_agrees g ys afterRead ==>
  set gained = oro_new (oro_support beforeRead (soi_reached xs))
                       (oro_support afterRead (soi_reached ys)) /\
  set lost = oro_new (oro_support afterRead (soi_reached ys))
                     (oro_support beforeRead (soi_reached xs)) /\
  ALL_DISTINCT gained /\ ALL_DISTINCT lost
Proof
  rw[soi_compare_exact] >> simp[soi_unseen_set,soi_unseen_def] >>
  metis_tac[soi_unseen_def,soi_unseen_set,soi_table_support,foo_first_set]
QED
