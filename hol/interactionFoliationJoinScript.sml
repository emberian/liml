Theory interactionFoliationJoin
Ancestors interactionFoliationProjection interactionFoliationProbe list pair

(* A pair tested by one observer but displayed only by the other.
   Overlap of either input or display scopes is fully supported. *)
Definition ifj_gap_def:
  ifj_gap ai av bi bv a v <=>
    (ai a \/ bi a) /\ (av v \/ bv v) /\ ~(ai a /\ av v) /\ ~(bi a /\ bv v)
End

Definition ifj_seam_def:
  ifj_seam ai av bi bv g l a v <=>
    ifj_gap ai av bi bv a v /\ l v /\ l a /\ g a = g v
End

Definition ifj_glue_def:
  ifj_glue (left,ls) (right,rs) seam =
    ((λv. left v \/ right v), (λa v. ls a v \/ rs a v \/ seam a v))
End

Theorem ifj_project_union:
  ifq_capture (λa. ai a \/ bi a) (λv. av v \/ bv v) g l =
    ifj_glue (ifq_capture ai av g l) (ifq_capture bi bv g l)
             (ifj_seam ai av bi bv g l)
Proof
  simp[ifq_capture_def,ifj_glue_def,ifj_seam_def,ifj_gap_def,
       ifp_footprint_def,FUN_EQ_THM] >> metis_tac[]
QED

Theorem ifj_recover_seam:
  ifj_seam ai av bi bv g l =
    (λa v. ifj_gap ai av bi bv a v /\
       SND (ifq_capture (λa. ai a \/ bi a) (λv. av v \/ bv v) g l) a v)
Proof
  simp[ifq_capture_def,ifj_seam_def,ifj_gap_def,ifp_footprint_def,FUN_EQ_THM] >>
  metis_tac[]
QED

(* Once both original captures are fixed, this is the exact extra observation
   required for the enlarged lens, up to recoding or deduction of seam cells. *)
Theorem ifj_relative_complete:
  ifq_capture ai av g l = ifq_capture ai av h m /\
  ifq_capture bi bv g l = ifq_capture bi bv h m ==>
  (ifp_agree (λa. ai a \/ bi a) (λv. av v \/ bv v) g l h m <=>
   ifj_seam ai av bi bv g l = ifj_seam ai av bi bv h m)
Proof
  strip_tac >> PURE_REWRITE_TAC[GSYM ifq_complete] >> eq_tac
  >- (strip_tac >> simp[Once ifj_recover_seam] >>
      CONV_TAC (RAND_CONV (ONCE_REWRITE_CONV [ifj_recover_seam])) >> simp[]) >>
  strip_tac >> simp[ifj_project_union]
QED

Theorem ifj_two_screens:
  let left = (λx:num. x = 11); right = (λx:num. x = 22);
      live = (λx:num. x = 11 \/ x = 22); split = (λx:num. x);
      merge = (λx:num. 0n) in
    ifq_capture left left split live = ifq_capture left left merge live /\
    ifq_capture right right split live = ifq_capture right right merge live /\
    ifp_run split live [22] 11 /\ ~ifp_run merge live [22] 11
Proof
  simp[LET_THM,ifq_capture_def,ifp_footprint_def,FUN_EQ_THM,ifp_run_def,ifp_fire_def] >>
  metis_tac[]
QED
