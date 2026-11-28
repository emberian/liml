Theory dependentRepairItinerary
Ancestors
  dependentRepairWorker dependentRepairAtlas dependentRepairSupport dependentRepairComposition
  rich_list list pair arithmetic option pred_set

(* Different receiving vats may supply different local facts and reject
   different incoming ones. A stage number is a deadline for the actual
   worker calls in its guard. Its absolute world number tags the endpoints
   so an address reused by a later vat is not silently identified. *)
Definition dri_at_def:
  dri_at locals keep i fs 0 = fs /\
  dri_at locals keep i fs (SUC n) =
    dri_at locals keep (SUC i) (drw_handoff locals keep i fs) n
End

Theorem dri_at_add:
  !n i fs. dri_at locals keep i fs (n+m) =
    dri_at locals keep (i+n) (dri_at locals keep i fs n) m
Proof Induct >> simp[dri_at_def,ADD_CLAUSES] >> metis_tac[ADD_COMM,ADD_CLAUSES]
QED

Theorem dri_wait:
  !n i fs. drw_route locals keep i fs (REPLICATE n [] ++ [facts]) <=>
    set facts SUBSET set (dri_at locals keep i fs n)
Proof Induct >> simp[REPLICATE,drw_route_def,dri_at_def]
QED

Definition dri_need_def:
  dri_need locals keep i n b = drw_origin locals keep i (REPLICATE n [] ++ [dra_ground b])
End

Definition dri_worker_def:
  dri_worker locals keep i fs (n,b) <=> dra_replay (dri_at locals keep i fs n) b
End

Definition dri_grant_def:
  dri_grant locals keep i A (n,b) <=>
    ?needs. dri_need locals keep i n b = SOME needs /\ set needs SUBSET A
End

Theorem dri_deadline:
  EVERY drw_attested b ==>
  (dri_worker locals keep i fs (n,b) <=> dri_grant locals keep i (set fs) (n,b))
Proof
  simp[dri_worker_def,dri_grant_def,dri_need_def,GSYM drw_origin_exact,dri_wait] >>
  metis_tac[dra_replay_exact]
QED

Definition dri_views_def:
  dri_views read n [] = [] /\
  dri_views read n (es::stages) =
    dra_edges (λb. read (n,b)) es :: dri_views read (SUC n) stages
End

Theorem dri_time_shift:
  !es n m. dri_views read (n+m) es =
    dri_views (λ(t,b). read (n+t,b)) m es
Proof Induct >> simp[dri_views_def,ADD_CLAUSES,FUN_EQ_THM] >> metis_tac[ADD_COMM,ADD_CLAUSES]
QED

Theorem dri_views_append:
  !xs n. dri_views read n (xs ++ ys) =
    dri_views read n xs ++ dri_views read (n + LENGTH xs) ys
Proof Induct >> simp[dri_views_def,ADD_CLAUSES]
QED

Theorem dri_length[simp]:
  !xs n. LENGTH (dri_views read n xs) = LENGTH xs
Proof Induct >> simp[dri_views_def]
QED

Definition dri_chart_def:
  dri_chart read clock stages = drp_chain clock (dri_views read 0 stages)
End

Theorem dri_chart_append:
  dri_chart read clock (xs ++ ys) =
    dri_chart read clock xs ++
    drp_chain (clock + LENGTH xs) (dri_views read (LENGTH xs) ys)
Proof simp[dri_chart_def,dri_views_append,drp_chain_append]
QED

(* Resume after an arbitrary number of edits. The original donor's cached
   evidence has crossed exactly those handoffs. A locally supplied warrant
   can replace it. The downstream demand gets checked against that cut. *)
Theorem dri_worker_shift:
  dri_worker locals keep i fs (n+m,b) <=>
    dri_worker locals keep (i+n) (dri_at locals keep i fs n) (m,b)
Proof simp[dri_worker_def,dri_at_add]
QED

Theorem dri_worker_views:
  !xs n. dri_views (dri_worker locals keep i fs) n xs =
    dri_views (dri_worker locals keep (i+n) (dri_at locals keep i fs n)) 0 xs
Proof
  rpt gen_tac >>
  `!m. dri_views (dri_worker locals keep i fs) (n+m) xs =
      dri_views (dri_worker locals keep (i+n) (dri_at locals keep i fs n)) m xs`
  suffices_by metis_tac[ADD_0] >>
  `!m. dri_views (dri_worker locals keep i fs) (n+m) xs =
      dri_views (λ(t,b). dri_worker locals keep i fs (n+t,b)) m xs` by metis_tac[dri_time_shift] >>
  `((λ(t,b). dri_worker locals keep i fs (n+t,b)) =
      dri_worker locals keep (i+n) (dri_at locals keep i fs n))`
    by simp[FUN_EQ_THM,FORALL_PROD,dri_worker_shift] >> simp[]
QED

Theorem dri_incremental_classes:
  drp_rep (dri_chart (dri_worker locals keep i fs) clock (xs ++ ys)) x =
  let rep = drp_rep (dri_chart (dri_worker locals keep i fs) clock xs);
      target = dri_at locals keep i fs (LENGTH xs);
      suffix = dri_chart (dri_worker locals keep (i + LENGTH xs) target)
                         (clock + LENGTH xs) ys
  in drp_rep (drp_map rep suffix) (rep x)
Proof
  simp_tac pure_ss [LET_THM,dri_chart_append,drp_rep_append] >>
  `dri_views (dri_worker locals keep i fs) (LENGTH xs) ys =
   dri_views (dri_worker locals keep (i + LENGTH xs) (dri_at locals keep i fs (LENGTH xs))) 0 ys`
    by metis_tac[dri_worker_views] >> simp[dri_chart_def]
QED

Definition dri_well_def:
  dri_well stages <=> EVERY (EVERY (λr. EVERY drw_attested (SND r))) stages
End

Theorem dri_materialize:
  !xs n. dri_well xs ==>
  dri_views (dri_worker locals keep i fs) n xs = dri_views (dri_grant locals keep i (set fs)) n xs
Proof
  Induct >> simp[dri_views_def,dri_well_def] >> rpt strip_tac >>
  irule dra_edges_cong >> simp[] >> rpt strip_tac >>
  irule dri_deadline >> fs[EVERY_MEM,FORALL_PROD] >> metis_tac[]
QED

Theorem dri_more_edges:
  !stages clock n. A SUBSET B ==>
  !edge. MEM edge (drp_chain clock (dri_views (dri_grant locals keep i A) n stages)) ==>
         MEM edge (drp_chain clock (dri_views (dri_grant locals keep i B) n stages))
Proof
  Induct >> simp[dri_views_def,drp_chain_def] >> rpt gen_tac >> strip_tac >>
  gen_tac >> simp[drp_layer_def,MEM_MAP,EXISTS_PROD,dra_edges_mem,dri_grant_def] >>
  metis_tac[SUBSET_TRANS]
QED

(* A causal report at the final vat may omit all the incidences of a case
   born between snapshots. The receiver can decide whether that view is
   complete for every archived Boolean predicate at the named roots. *)
Theorem dri_cull_exact:
  let views = dri_views (dri_worker locals keep i fs) 0 stages;
      full = drp_chain clock views;
      boundary = drp_boundary clock views roots;
      pins = MAP (λx. (clock,x)) roots in
  drp_enough boundary full pins <=>
    !p:(num # 'a) -> bool.
      (?f. drp_holds boundary (drp_labels pins p) f) ==>
      ?f. drp_holds full (drp_labels pins p) f
Proof simp[LET_THM,drp_realize,drp_view_complete]
QED

Definition dri_denied_def:
  dri_denied read clock stages pins <=> drp_check (dri_chart read clock stages) pins <> NONE
End

Theorem dri_mixed_gate:
  dri_well stages /\
  EVERY (EVERY (λob. EVERY drw_attested (SND ob))) req ==>
  drs_rep U (λfs. dra_obligations (dri_worker locals keep i fs) req)
            (λA. dra_obligations (dri_grant locals keep i A) req) /\
  drs_rep U (λfs. dri_denied (dri_worker locals keep i fs) clock stages pins)
            (λA. dri_denied (dri_grant locals keep i A) clock stages pins) /\
  drs_up U (λA. dra_obligations (dri_grant locals keep i A) req) /\
  drs_up U (λA. dri_denied (dri_grant locals keep i A) clock stages pins)
Proof
  strip_tac >> rpt conj_tac
  >- (rw[drs_rep_def] >> irule dra_obligations_cong >> rpt gen_tac >> PairCases_on `b` >>
      rpt strip_tac >> irule dri_deadline >> fs[EVERY_MEM,FORALL_PROD] >> metis_tac[])
  >- (rw[drs_rep_def,dri_denied_def,dri_chart_def] >> metis_tac[dri_materialize])
  >- (simp[drs_up_def,dra_obligations_def,EVERY_MEM,EXISTS_MEM,EXISTS_PROD,dri_grant_def] >>
      metis_tac[SUBSET_TRANS]) >>
  simp[drs_up_def,dri_denied_def,dri_chart_def,GSYM drp_realize] >>
  metis_tac[dri_more_edges,dra_restrict_graph]
QED

(* Withdrawals and local injections may differ at every stop. All cuts are
   evaluated as they stand when a particular guard is due. A minimal origin
   support can enable every deadline while a disjoint donation can make a
   formerly hidden chain of identifications live. *)
Triviality dri_basis:
  drs_rep (set inventory) test P /\ drs_up (set inventory) P /\ set fs SUBSET set inventory ==>
  (test fs <=> ?s. s IN drs_bundles (drs_supports test inventory) /\ s SUBSET set fs)
Proof metis_tac[drs_rep_def,drs_add_exact]
QED

Triviality dri_noclash:
  (?f. drp_holds (dri_chart read clock stages) pins f) <=>
    ~dri_denied read clock stages pins
Proof simp[dri_denied_def,drp_realize]
QED

Theorem dri_interval:
  dri_well stages /\ EVERY (EVERY (λob. EVERY drw_attested (SND ob))) req /\
  set fs SUBSET set inventory ==>
  let run = dri_worker locals keep i;
      serves = λcut. dra_obligations (run cut) req;
      clash = λcut. dri_denied (run cut) clock stages pins in
  ((serves fs /\ ?f. drp_holds (dri_chart (run fs) clock stages) pins f) <=>
   (?s. s IN drs_bundles (drs_supports serves inventory) /\ s SUBSET set fs) /\
   (!b. b IN drs_bundles (drs_supports clash inventory) ==> ~(b SUBSET set fs)))
Proof
  simp_tac bool_ss [LET_THM,dri_noclash] >> strip_tac >>
  mp_tac (dri_mixed_gate |> Q.INST [`U` |-> `set inventory`,`locals` |-> `locals`,
    `keep` |-> `keep`,`i` |-> `i`,`req` |-> `req`,`stages` |-> `stages`,
    `pins` |-> `pins`,`clock` |-> `clock`]) >>
  asm_rewrite_tac[] >> strip_tac >>
  qpat_x_assum `drs_rep _ (λfs. dra_obligations _ _) _` (mp_tac o MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] dri_basis)) >>
  qpat_x_assum `drs_rep _ (λfs. dri_denied _ _ _ _) _` (mp_tac o MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] dri_basis)) >>
  simp[] >> metis_tac[]
QED
