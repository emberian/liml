Theory requestGrowthQuotient
Ancestors
  requestGrowth requestGrowthLaws requestGrowthSeam requestGrowthCover
  requestTransport residentCalculus relation list pred_set sum pair alist option

(* The presentation has two shores. Numbers on opposite shores are distinct
   unless the listed identifications, or a zigzag of them, identify them. *)
Definition rg_edge_def:
  rg_edge seams (x : num + num) y <=>
    ?i j. MEM (i,j) seams /\ x = INL i /\ y = INR j
End

Definition rg_class_def:
  rg_class seams x = EQC (rg_edge seams) x
End

Theorem rg_class_eq:
  rg_class seams x = rg_class seams y <=> EQC (rg_edge seams) x y
Proof
  simp[rg_class_def,FUN_EQ_THM] >> metis_tac[EQC_REFL,EQC_SYM,EQC_TRANS]
QED

Theorem rg_seam_class:
  MEM (i,j) seams ==> rg_class seams (INL i) = rg_class seams (INR j)
Proof
  rw[rg_class_eq] >> irule EQC_R >> simp[rg_edge_def]
QED

Definition rg_uniform_def:
  rg_uniform seams obs <=>
    !i j. MEM (i,j) seams ==> obs (INL i) = obs (INR j)
End

Theorem rg_zigzag_agreement:
  rg_uniform seams obs ==>
  !x y. EQC (rg_edge seams) x y ==> obs x = obs y
Proof
  rewrite_tac[rg_uniform_def] >> strip_tac >>
  ho_match_mp_tac EQC_INDUCTION >> simp[rg_edge_def] >> metis_tac[]
QED

(* Class membership itself separates any two components. Thus the
   equivalence closure identifies exactly the pairs that no descended
   Boolean predicate can distinguish. *)
Theorem rg_predicates_separate:
  EQC (rg_edge seams) x y <=>
    !p : (num + num) -> bool. rg_uniform seams p ==> (p x <=> p y)
Proof
  eq_tac >- metis_tac[rg_zigzag_agreement] >>
  strip_tac >>
  `rg_uniform seams (rg_class seams x)` by
    (simp[rg_uniform_def,rg_class_def] >>
     metis_tac[rg_seam_class,rg_class_eq,EQC_TRANS,EQC_SYM]) >>
  first_x_assum (qspec_then `rg_class seams x` mp_tac) >>
  simp[rg_class_def]
QED

(* This is a specification of descent. Choice selects a representative of a
   nonempty class in HOL. It is not an instruction to the native worker. *)
Definition rg_descend_def:
  rg_descend seams obs c = obs (@x. rg_class seams x = c)
End

Theorem rg_descend_beta:
  rg_uniform seams obs ==> rg_descend seams obs (rg_class seams x) = obs x
Proof
  strip_tac >> rw[rg_descend_def] >>
  `rg_class seams (@y. rg_class seams y = rg_class seams x) = rg_class seams x`
    by metis_tac[SELECT_AX] >>
  metis_tac[rg_zigzag_agreement,rg_class_eq]
QED

(* Restrict the image to the names in the actual finite request. A map on
   classes is unique on this carrier; outside it HOL functions are total. *)
Definition rg_names_def:
  rg_names olds fresh = set (MAP INL olds ++ MAP INR fresh : (num + num) list)
End

Definition rg_carrier_def:
  rg_carrier seams olds fresh = IMAGE (rg_class seams) (rg_names olds fresh)
End

Theorem rg_names_members[simp]:
  (INL i IN rg_names olds fresh <=> MEM i olds) /\
  (INR j IN rg_names olds fresh <=> MEM j fresh)
Proof
  simp[rg_names_def,MEM_MAP]
QED

Theorem rg_carrier_finite[simp]:
  FINITE (rg_carrier seams olds fresh)
Proof
  simp[rg_carrier_def,rg_names_def]
QED

Theorem rg_descent_unique:
  (!x. x IN rg_names olds fresh ==> f (rg_class seams x) = obs x) /\
  (!x. x IN rg_names olds fresh ==> g (rg_class seams x) = obs x) ==>
  !c. c IN rg_carrier seams olds fresh ==> f c = g c
Proof
  simp[rg_carrier_def,IN_IMAGE] >> metis_tac[]
QED

Theorem rg_finite_descent_iff:
  (!i j. MEM (i,j) seams ==> MEM i olds /\ MEM j fresh) ==>
  (rg_uniform seams obs <=>
   ?f. (!x. x IN rg_names olds fresh ==> f (rg_class seams x) = obs x) /\
       !g. (!x. x IN rg_names olds fresh ==> g (rg_class seams x) = obs x) ==>
           !c. c IN rg_carrier seams olds fresh ==> g c = f c)
Proof
  strip_tac >> eq_tac >> strip_tac
  >- (qexists_tac `rg_descend seams obs` >>
      metis_tac[rg_descend_beta,rg_descent_unique]) >>
  rw[rg_uniform_def] >> metis_tac[rg_names_members,rg_seam_class]
QED

(* Adding seams coarsens the partition. Map a class to the class of the
   same name in the coarser presentation. Different choices of the name
   give the same class, even when merging requires several zigzag steps. *)
Theorem rg_class_coarsens:
  (!s. MEM s before_seams ==> MEM s after_seams) ==>
  rg_uniform before_seams (rg_class after_seams)
Proof
  simp[rg_uniform_def] >> metis_tac[rg_seam_class]
QED

Definition rg_coarsen_def:
  rg_coarsen a b = rg_descend a (rg_class b)
End

Theorem rg_coarsen_beta:
  (!s. MEM s a ==> MEM s b) ==>
  rg_coarsen a b (rg_class a x) = rg_class b x
Proof
  simp[rg_coarsen_def] >> metis_tac[rg_class_coarsens,rg_descend_beta]
QED

Theorem rg_coarsen_id:
  c IN rg_carrier seams olds fresh ==> rg_coarsen seams seams c = c
Proof
  simp[rg_carrier_def,IN_IMAGE] >> metis_tac[rg_coarsen_beta]
QED

Theorem rg_coarsen_comp:
  (!s. MEM s a ==> MEM s b) /\ (!s. MEM s b ==> MEM s d) /\
  c IN rg_carrier a olds fresh ==>
  rg_coarsen b d (rg_coarsen a b c) = rg_coarsen a d c
Proof
  simp[rg_carrier_def,IN_IMAGE] >> metis_tac[rg_coarsen_beta]
QED

(* A formerly valid observable survives additional identifications exactly
   when it agrees on the new seams, including seams joining old components. *)
Theorem rg_added_obligations:
  rg_uniform base obs ==>
  (rg_uniform (base ++ added) obs <=> rg_uniform added obs)
Proof
  simp[rg_uniform_def] >> metis_tac[]
QED

Theorem rg_observation_pullback:
  (!s. MEM s a ==> MEM s b) /\ rg_uniform b obs /\
  c IN rg_carrier a olds fresh ==>
  rg_descend b obs (rg_coarsen a b c) = rg_descend a obs c
Proof
  strip_tac >>
  `rg_uniform a obs` by (fs[rg_uniform_def] >> metis_tac[]) >>
  fs[rg_carrier_def,IN_IMAGE] >> metis_tac[rg_coarsen_beta,rg_descend_beta]
QED

(* If only the old predicate or observation has been supplied, old names
   connected through any number of fresh cases must already agree. Each
   class disjoint from the old shore is an independent new argument. *)
Definition rg_anchored_def:
  rg_anchored seams olds c <=> ?i. MEM i olds /\ rg_class seams (INL i) = c
End

Definition rg_old_consistent_def:
  rg_old_consistent seams olds obs <=>
    !i j. MEM i olds /\ MEM j olds /\ EQC (rg_edge seams) (INL i) (INL j) ==>
          obs i = obs j
End

Definition rg_fill_def:
  rg_fill seams olds obs supply c =
    if rg_anchored seams olds c
    then obs (@i. MEM i olds /\ rg_class seams (INL i) = c)
    else supply c
End

Theorem rg_fill_old:
  rg_old_consistent seams olds obs /\ MEM i olds ==>
  rg_fill seams olds obs supply (rg_class seams (INL i)) = obs i
Proof
  strip_tac >>
  `rg_anchored seams olds (rg_class seams (INL i))` by metis_tac[rg_anchored_def] >>
  simp[rg_fill_def] >>
  qabbrev_tac `c = rg_class seams (INL i)` >>
  `?j. MEM j olds /\ rg_class seams (INL j) = c` by metis_tac[] >>
  dxrule SELECT_AX >> fs[rg_old_consistent_def] >>
  metis_tac[rg_class_eq]
QED

Theorem rg_old_extension_iff:
  rg_old_consistent seams olds obs <=>
  ?f. !i. MEM i olds ==> f (rg_class seams (INL i)) = obs i
Proof
  eq_tac >> strip_tac
  >- (qexists_tac `rg_fill seams olds obs (K ARB)` >>
      metis_tac[rg_fill_old]) >>
  simp[rg_old_consistent_def] >> metis_tac[rg_class_eq]
QED

Theorem rg_growth_free_classes:
  rg_old_consistent seams olds obs ==>
  ?f. (!i. MEM i olds ==> f (rg_class seams (INL i)) = obs i) /\
      (!c. c IN rg_carrier seams olds fresh /\ ~rg_anchored seams olds c ==>
           f c = supply c) /\
      !g. (!i. MEM i olds ==> g (rg_class seams (INL i)) = obs i) /\
          (!c. c IN rg_carrier seams olds fresh /\ ~rg_anchored seams olds c ==>
               g c = supply c) ==>
          !c. c IN rg_carrier seams olds fresh ==> g c = f c
Proof
  strip_tac >> qexists_tac `rg_fill seams olds obs supply` >>
  conj_tac >- metis_tac[rg_fill_old] >>
  conj_tac >- simp[rg_fill_def] >>
  rpt strip_tac >> Cases_on `rg_anchored seams olds c`
  >- (fs[rg_anchored_def] >> metis_tac[rg_fill_old]) >>
  simp[rg_fill_def]
QED

(* The planning decision depends on the values' telescope width. Branch
   execution still consumes the actual values, cut evidence and clock. *)
Theorem rg_plan_same_width:
  LENGTH values = LENGTH vs ==>
  rg_run 0 q' old fresh donors seams fs values start' pre' post' l r w' a' B =
  rg_run 0 q old fresh donors seams fs vs start pre post l r w a B
Proof
  strip_tac >>
  `MAP (K RNat) values = MAP (K RNat) vs` by simp[LIST_EQ_REWRITE,EL_MAP] >>
  `rq_context l values = rq_context l vs` by simp[rq_context_def] >>
  `rg_body_ok fs values l B = rg_body_ok fs vs l B`
    by simp[FUN_EQ_THM,rg_body_ok_def] >>
  `rg_seam_ok fs values l B = rg_seam_ok fs vs l B`
    by simp[FUN_EQ_THM,rg_seam_ok_def] >>
  simp[rg_run_def,LET_THM,rg_keys_def]
QED

Definition rg_service_def:
  rg_service old fresh donors seams fs vs start pre post l r w a B shore =
    case shore of
      INL i => rg_run 1 i old fresh donors seams fs vs start pre post l r w a B
    | INR j => rg_run 2 j old fresh donors seams fs vs start pre post l r w a B
End

Theorem rg_ready_uniform:
  rg_run 0 q old fresh donors seams fs vs start pre post l r w a B = [1] ==>
  rg_uniform seams (rg_service old fresh donors seams fs vs start pre post l r w a B)
Proof
  simp[rg_uniform_def,rg_service_def] >> metis_tac[rg_ready_seam_service]
QED

Theorem rg_ready_zigzags:
  rg_run 0 q old fresh donors seams fs vs start pre post l r w a B = [1] /\
  LENGTH values = LENGTH vs /\ EQC (rg_edge seams) x y ==>
  rg_service old fresh donors seams fs values start' pre' post' l r w' a' B x =
  rg_service old fresh donors seams fs values start' pre' post' l r w' a' B y
Proof
  metis_tac[rg_plan_same_width,rg_ready_uniform,rg_zigzag_agreement]
QED

Theorem rg_ready_service_descends:
  rg_run 0 q old fresh donors seams fs vs start pre post l r w a B = [1] ==>
  ?f. (!x. x IN rg_names (MAP FST old) fresh ==>
           f (rg_class seams x) =
           rg_service old fresh donors seams fs vs start pre post l r w a B x) /\
      !g. (!x. x IN rg_names (MAP FST old) fresh ==>
               g (rg_class seams x) =
               rg_service old fresh donors seams fs vs start pre post l r w a B x) ==>
          !c. c IN rg_carrier seams (MAP FST old) fresh ==> g c = f c
Proof
  strip_tac >> imp_res_tac rg_ready_uniform >>
  qabbrev_tac `obs = rg_service old fresh donors seams fs vs start pre post l r w a B` >>
  qexists_tac `rg_descend seams obs` >>
  metis_tac[rg_descend_beta,rg_descent_unique]
QED

(* At an anchored hole the old shore can supply a concrete clock word and
   open callback. Filter the old rows by incidence once, in their declared
   order. Duplicating a seam leaves the witness unchanged. *)
Definition rg_incident_def:
  rg_incident old seams k =
    MAP SND (FILTER (\row. MEM (FST row,k) seams) old)
End

Theorem rg_incident_mem:
  MEM row (rg_incident old seams k) <=>
  ?i. MEM (i,row) old /\ MEM (i,k) seams
Proof
  simp[rg_incident_def,MEM_MAP,MEM_FILTER,EXISTS_PROD] >> metis_tac[]
QED

Theorem rg_incident_head:
  (?donor. EVERY (\row. rg_seam_ok fs vs l B row donor) (head::rows)) <=>
  EVERY (\row. rg_seam_ok fs vs l B row head) (head::rows)
Proof
  simp[EVERY_MEM] >>
  metis_tac[rg_seam_sym,rg_seam_trans]
QED

Theorem rg_selected_incidence:
  rg_shape old fresh donors seams /\ ALOOKUP donors k = SOME candidate ==>
  (EVERY (\s. SND s <> k \/ rg_agrees check old donors s) seams <=>
   EVERY (\row. check row candidate) (rg_incident old seams k))
Proof
  strip_tac >>
  `!i. MEM (i,k) seams ==> ?row. ALOOKUP old i = SOME row` by
    (fs[rg_shape_def,EVERY_MEM,FORALL_PROD] >>
     metis_tac[ALOOKUP_NONE,option_CASES,NOT_SOME_NONE]) >>
  `!i row. ALOOKUP old i = SOME row ==>
       (rg_agrees check old donors (i,k) <=> check row candidate)`
    by simp[rg_agrees_def] >>
  simp[EVERY_MEM,FORALL_PROD,rg_incident_mem] >>
  metis_tac[rg_old_lookup,ALOOKUP_MEM]
QED
