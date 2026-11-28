Theory endpointCustodySchedule
Ancestors endpointCustody list option pred_set arithmetic

(* The scheduler takes the next turn from either trace. It cannot skip
   or duplicate a turn, including when two records have equal values. *)
Inductive ec_shuffle:
  ec_shuffle [] [] [] /\
  (!xs ys zs x. ec_shuffle xs ys zs ==> ec_shuffle (x::xs) ys (x::zs)) /\
  (!xs ys zs y. ec_shuffle xs ys zs ==> ec_shuffle xs (y::ys) (y::zs))
End

Triviality ec_overlay_complement:
  ec_overlay (COMPL P) b c = ec_overlay P c b
Proof rw[ec_overlay_def,FUN_EQ_THM] >> Cases_on `x IN P` >> simp[]
QED

Triviality ec_overlay_step_left:
  ec_step live delta t b = SOME after /\ t.ec_endpoint IN P ==>
  ec_step live delta t (ec_overlay P b frame) = SOME (ec_overlay P after frame)
Proof
  strip_tac >>
  `ec_run live delta [t] b = SOME after` by simp[ec_run_def] >>
  `ec_footprint [t] SUBSET P` by simp[] >>
  drule_all ec_trace_frame >> disch_then (qspec_then `frame` mp_tac) >>
  simp[ec_run_cons,ec_run_def]
QED

Triviality ec_overlay_step_right:
  ec_step live delta t b = SOME after /\ t.ec_endpoint NOTIN P ==>
  ec_step live delta t (ec_overlay P frame b) = SOME (ec_overlay P frame after)
Proof
  strip_tac >> `t.ec_endpoint IN COMPL P` by simp[] >>
  metis_tac[ec_overlay_step_left,ec_overlay_complement]
QED

(* Even the two initial boards may differ. Projecting each board onto
   its own endpoints suffices to reconstruct all intermediate heads. *)
Theorem ec_shuffle_overlay:
  !xs ys zs. ec_shuffle xs ys zs ==> !x y left right.
    ec_run live delta xs x = SOME left /\ ec_run live delta ys y = SOME right /\
    ec_footprint xs SUBSET P /\ DISJOINT (ec_footprint ys) P ==>
    ec_run live delta zs (ec_overlay P x y) = SOME (ec_overlay P left right)
Proof
  ho_match_mp_tac ec_shuffle_ind >> rpt conj_tac
  >- simp[ec_run_def]
  >- (simp[ec_run_cons] >> metis_tac[ec_overlay_step_left])
  >> simp[ec_run_cons] >> metis_tac[ec_overlay_step_right]
QED

Theorem ec_disjoint_shuffle:
  ec_run live delta xs b = SOME left /\ ec_run live delta ys b = SOME right /\
  ec_shuffle xs ys zs /\ DISJOINT (ec_footprint xs) (ec_footprint ys) ==>
  ec_run live delta zs b = SOME (ec_overlay (ec_footprint ys) right left)
Proof
  strip_tac >>
  `ec_footprint xs SUBSET COMPL (ec_footprint ys)` by
    (fs[IN_DISJOINT,SUBSET_DEF] >> metis_tac[]) >>
  `DISJOINT (ec_footprint ys) (COMPL (ec_footprint ys))` by simp[IN_DISJOINT] >>
  `ec_overlay (ec_footprint ys) b b = b` by rw[ec_overlay_def,FUN_EQ_THM] >>
  `ec_run live delta zs (ec_overlay (COMPL (ec_footprint ys)) b b) =
   SOME (ec_overlay (COMPL (ec_footprint ys)) left right)` by
    (irule ec_shuffle_overlay >> metis_tac[]) >>
  gvs[ec_overlay_complement]
QED

(* A successful turn spends its endpoint's advertised epoch exactly once. *)
Definition ec_ticket_def:
  ec_ticket t = (t.ec_endpoint,t.ec_expect)
End

Triviality ec_step_nondec:
  ec_step live delta t b = SOME after ==> ec_stamp b k <= ec_stamp after k
Proof
  strip_tac >>
  `ec_stamp after k = ec_stamp b k + (if k = t.ec_endpoint then 1 else 0)`
    by metis_tac[ec_step_epoch] >> simp[]
QED

Triviality ec_run_ticket_lower:
  !ts b after. ec_run live delta ts b = SOME after ==>
    !t. MEM t ts ==> ec_stamp b t.ec_endpoint <= t.ec_expect
Proof
  Induct >> simp[ec_run_cons] >> rpt gen_tac >> strip_tac >>
  rw[] >> metis_tac[ec_step_epoch,ec_step_nondec,LESS_EQ_TRANS,LESS_EQ_REFL]
QED

Theorem ec_run_distinct_tickets:
  !ts b after. ec_run live delta ts b = SOME after ==> ALL_DISTINCT (MAP ec_ticket ts)
Proof
  Induct >> simp[ec_run_cons] >> rpt gen_tac >> strip_tac >>
  conj_tac >- (
    simp[MEM_MAP] >> CCONTR_TAC >> gvs[ec_ticket_def] >>
    `ec_stamp mid h.ec_endpoint = h.ec_expect + 1` by metis_tac[ec_step_epoch] >>
    imp_res_tac ec_run_ticket_lower >> gvs[] >> decide_tac) >>
  metis_tac[]
QED

Triviality ec_run_first_ticket:
  !ts b after. ec_run live delta ts b = SOME after /\ k IN ec_footprint ts ==>
    MEM (k,ec_stamp b k) (MAP ec_ticket ts)
Proof
  Induct >> simp[ec_run_cons,ec_ticket_def] >> rpt gen_tac >> strip_tac >>
  Cases_on `k = h.ec_endpoint` >> gvs[] >>
  metis_tac[ec_step_epoch,ADD_0]
QED

Triviality ec_shuffle_mem:
  !xs ys zs. ec_shuffle xs ys zs ==> !e. (MEM e zs <=> MEM e xs \/ MEM e ys)
Proof ho_match_mp_tac ec_shuffle_ind >> simp[] >> metis_tac[]
QED

Triviality ec_shuffle_distinct:
  !xs ys zs. ec_shuffle xs ys zs ==> ALL_DISTINCT (MAP f zs) ==>
    DISJOINT (set (MAP f xs)) (set (MAP f ys))
Proof
  ho_match_mp_tac ec_shuffle_strongind >> simp[IN_DISJOINT,MEM_MAP] >>
  metis_tac[ec_shuffle_mem]
QED

Theorem ec_shuffle_requires_disjoint:
  ec_run live delta xs b = SOME left /\ ec_run live delta ys b = SOME right /\
  ec_shuffle xs ys zs /\ ec_run live delta zs b = SOME final ==>
  DISJOINT (ec_footprint xs) (ec_footprint ys)
Proof
  rw[IN_DISJOINT] >> CCONTR_TAC >> fs[] >>
  `DISJOINT (set (MAP ec_ticket xs)) (set (MAP ec_ticket ys))`
    by metis_tac[ec_shuffle_distinct,ec_run_distinct_tickets] >>
  fs[IN_DISJOINT] >> metis_tac[ec_run_first_ticket]
QED

(* Every full schedule gives the same answer. When the footprints overlap,
   even a scheduler that alternates after each turn cannot spend both traces. *)
Theorem ec_shuffle_exact:
  ec_run live delta xs b = SOME left /\ ec_run live delta ys b = SOME right /\
  ec_shuffle xs ys zs ==>
  ec_run live delta zs b =
    if DISJOINT (ec_footprint xs) (ec_footprint ys)
    then SOME (ec_overlay (ec_footprint ys) right left) else NONE
Proof
  strip_tac >> rw[] >- metis_tac[ec_disjoint_shuffle] >>
  Cases_on `ec_run live delta zs b` >> simp[] >> metis_tac[ec_shuffle_requires_disjoint]
QED

Theorem ec_shuffle_append:
  !xs ys. ec_shuffle xs ys (xs ++ ys)
Proof
  `!ys. ec_shuffle [] ys ys` by (Induct >> metis_tac[ec_shuffle_rules]) >>
  Induct >> simp[] >> metis_tac[ec_shuffle_rules]
QED

Theorem ec_schedulable_iff:
  ec_run live delta xs b = SOME left /\ ec_run live delta ys b = SOME right ==>
  ((?zs final. ec_shuffle xs ys zs /\ ec_run live delta zs b = SOME final) <=>
   DISJOINT (ec_footprint xs) (ec_footprint ys))
Proof metis_tac[ec_shuffle_append,ec_disjoint_shuffle,ec_shuffle_requires_disjoint]
QED
