Theory interactionResidentCertificateGaps
Ancestors interactionResidentProtocol interactionResident list option pair pred_set

(* NONE records a structural disagreement even when every shared arm has
   an already certified target. A successful row keeps targets in arm order. *)
Definition rrg_zip_def:
  (rrg_zip ([]:(num # num # num) list) (ws:num list) =
     if ws = [] then SOME [] else NONE) /\
  (rrg_zip ((k,a,p)::es) [] = NONE) /\
  (rrg_zip ((k,a,p)::es) (w::ws) = OPTION_MAP (CONS (p,w)) (rrg_zip es ws))
End

Definition rrg_node_def:
  rrg_node (RRNode name event es) ws = rrg_zip es ws
End

Definition rrg_needs_def:
  rrg_needs code pub (pc,w) =
    OPTION_BIND (oEL pc code) (λn.
      OPTION_BIND (rrp_select pub w (rr_signature n)) (rrg_node n))
End

Theorem rrg_zip_length:
  !es ws. rrg_zip es ws = NONE <=> LENGTH es <> LENGTH ws
Proof
  Induct >- (Cases >> simp[rrg_zip_def]) >>
  gen_tac >> PairCases_on `h` >> Cases >> simp[rrg_zip_def]
QED

Triviality rrg_zip_edges:
  !es ws. rrp_edges rel es ws <=>
    ?ds. rrg_zip es ws = SOME ds /\ EVERY (λy. MEM y rel) ds
Proof
  Induct >- (Cases >> simp[rrp_edges_def,rrg_zip_def]) >>
  gen_tac >> PairCases_on `h` >> Cases >> simp[rrp_edges_def,rrg_zip_def] >>
  Cases_on `rrg_zip es t` >> simp[]
QED

Theorem rrg_check_needs:
  rrp_check code pub rel x <=>
  ?ds. rrg_needs code pub x = SOME ds /\ EVERY (λy. MEM y rel) ds
Proof
  PairCases_on `x` >> simp[rrp_check_def,rrg_needs_def] >>
  Cases_on `oEL x0 code` >> simp[] >>
  rename1 `rr_signature n` >> Cases_on `rrp_select pub x1 (rr_signature n)` >> simp[] >>
  Cases_on `n` >> simp[rrp_row_def,rrg_node_def,rrg_zip_edges]
QED

Definition rrg_direct_def:
  rrg_direct code pub rel =
    FLAT (MAP (λx. case rrg_needs code pub x of NONE => [] | SOME ds => ds) rel)
End

Definition rrg_conflicts_def:
  rrg_conflicts code pub rel = nub (FILTER (λx. rrg_needs code pub x = NONE) rel)
End

Definition rrg_gaps_def:
  rrg_gaps code pub rel root =
    nub (FILTER (λx. ~MEM x rel) (root::rrg_direct code pub rel))
End

Theorem rrg_direct_mem:
  MEM y (rrg_direct code pub rel) <=>
  ?x ds. MEM x rel /\ rrg_needs code pub x = SOME ds /\ MEM y ds
Proof
  simp[rrg_direct_def,MEM_FLAT,MEM_MAP,PULL_EXISTS] >>
  eq_tac >> rpt strip_tac
  >- (Cases_on `rrg_needs code pub x` >> gvs[] >> metis_tac[]) >>
  qexists_tac `x` >> simp[]
QED

Theorem rrg_conflicts_mem:
  MEM x (rrg_conflicts code pub rel) <=> MEM x rel /\ rrg_needs code pub x = NONE
Proof simp[rrg_conflicts_def,MEM_FILTER] >> metis_tac[]
QED

Theorem rrg_gaps_mem:
  MEM x (rrg_gaps code pub rel root) <=>
  ~MEM x rel /\ (x = root \/ MEM x (rrg_direct code pub rel))
Proof Cases_on `MEM root rel` >> simp[rrg_gaps_def,MEM_FILTER] >> metis_tac[]
QED

Triviality rrg_nil:
  l = [] <=> !x. ~MEM x l
Proof Cases_on `l` >> simp[] >> metis_tac[]
QED

Theorem rrg_cert_iff_closed:
  rrp_cert code pub rel pc w <=>
  MEM (pc,w) rel /\ rrg_conflicts code pub rel = [] /\
  (!x. MEM x (rrg_direct code pub rel) ==> MEM x rel)
Proof
  simp[rrp_cert_def,EVERY_MEM,rrg_nil,rrg_conflicts_mem,rrg_direct_mem,rrg_check_needs] >>
  metis_tac[option_CASES,NOT_SOME_NONE,SOME_11]
QED

Theorem rrg_cert_iff_no_gaps:
  rrp_cert code pub rel pc w <=>
  rrg_gaps code pub rel (pc,w) = [] /\ rrg_conflicts code pub rel = []
Proof
  pure_rewrite_tac [rrg_cert_iff_closed,rrg_nil,rrg_gaps_mem] >> metis_tac[]
QED

(* Any extension preserves each old row's shape; all previously absent
   required pairs have to be supplied, independent of list order. *)
Theorem rrg_extension_obligations:
  (!x. MEM x rel ==> MEM x bigger) /\ rrp_cert code pub bigger pc w ==>
  rrg_conflicts code pub rel = [] /\
  (!x. MEM x (rrg_gaps code pub rel (pc,w)) ==> MEM x bigger)
Proof
  pure_rewrite_tac [rrg_cert_iff_closed,rrg_nil,rrg_conflicts_mem,rrg_gaps_mem,rrg_direct_mem] >>
  metis_tac[]
QED

Theorem rrg_conflict_obstructs:
  MEM x (rrg_conflicts code pub rel) ==>
  !bigger pc w. (!y. MEM y rel ==> MEM y bigger) ==> ~rrp_cert code pub bigger pc w
Proof metis_tac[rrg_extension_obligations,rrg_nil]
QED

(* The donor can pay each old gap and still introduce a bad row or an
   unlisted successor. Check obligations of the offered rows in the union. *)
Theorem rrg_union_iff:
  rrp_cert code pub (rel ++ more) pc w <=>
  rrg_conflicts code pub rel = [] /\
  (!x. MEM x (rrg_gaps code pub rel (pc,w)) ==> MEM x more) /\
  rrg_conflicts code pub more = [] /\
  (!x. MEM x (rrg_direct code pub more) ==> MEM x rel \/ MEM x more)
Proof
  pure_rewrite_tac [rrg_cert_iff_closed,rrg_nil,rrg_conflicts_mem,rrg_gaps_mem,rrg_direct_mem,MEM_APPEND] >>
  metis_tac[]
QED

(* Closing the held rows and the root under requested successor pairs
   characterizes every later round of requests. *)
Definition rrg_reached_def:
  rrg_reached code pub rel root x <=>
    !s. s root /\ (!y. MEM y rel ==> s y) /\
        (!p ds q. s p /\ rrg_needs code pub p = SOME ds /\ MEM q ds ==> s q) ==> s x
End

Theorem rrg_reached_root:
  rrg_reached code pub rel root root
Proof simp[rrg_reached_def]
QED

Theorem rrg_reached_held:
  MEM x rel ==> rrg_reached code pub rel root x
Proof simp[rrg_reached_def] >> metis_tac[]
QED

Theorem rrg_reached_step:
  rrg_reached code pub rel root p /\ rrg_needs code pub p = SOME ds /\ MEM q ds ==>
  rrg_reached code pub rel root q
Proof
  pure_rewrite_tac [rrg_reached_def] >> rpt strip_tac >>
  qpat_x_assum `!s. _ ==> s p` (qspec_then `s` assume_tac) >> metis_tac[]
QED

Theorem rrg_reached_minimal:
  (!y. MEM y rel ==> MEM y bigger) /\ rrp_cert code pub bigger pc w /\
  rrg_reached code pub rel (pc,w) x ==> MEM x bigger
Proof
  pure_rewrite_tac [rrg_reached_def,rrg_cert_iff_closed,rrg_direct_mem] >>
  strip_tac >> qpat_x_assum `!s. _ ==> s x` (qspec_then `λy. MEM y bigger` mp_tac) >>
  simp[] >> metis_tac[]
QED

Theorem rrg_needs_bounded:
  rrg_needs code pub (pc,w) <> NONE ==> pc < LENGTH code /\ w < LENGTH pub
Proof
  Cases_on `oEL pc code` >> simp[rrg_needs_def,rrp_select_def] >>
  Cases_on `oEL w pub` >> simp[] >> metis_tac[oEL_EQ_EL]
QED

Theorem rrg_reached_finite:
  (!x. rrg_reached code pub rel root x ==> rrg_needs code pub x <> NONE) ==>
  FINITE {x | rrg_reached code pub rel root x}
Proof
  strip_tac >>
  `{x | rrg_reached code pub rel root x} SUBSET
      (count (LENGTH code) CROSS count (LENGTH pub))` by
    (simp[SUBSET_DEF,FORALL_PROD] >> metis_tac[rrg_needs_bounded]) >>
  metis_tac[SUBSET_FINITE,FINITE_CROSS,FINITE_COUNT]
QED

Definition rrg_least_def:
  rrg_least code pub rel root = SET_TO_LIST {x | rrg_reached code pub rel root x}
End

Theorem rrg_least_mem:
  (!x. rrg_reached code pub rel root x ==> rrg_needs code pub x <> NONE) ==>
  (!x. MEM x (rrg_least code pub rel root) <=> rrg_reached code pub rel root x)
Proof
  strip_tac >> drule rrg_reached_finite >> simp[rrg_least_def]
QED

Theorem rrg_least_cert:
  (!x. rrg_reached code pub rel (pc,w) x ==> rrg_needs code pub x <> NONE) ==>
  rrp_cert code pub (rrg_least code pub rel (pc,w)) pc w
Proof
  strip_tac >> drule rrg_least_mem >>
  simp[rrg_cert_iff_closed,rrg_nil,rrg_conflicts_mem,rrg_direct_mem] >>
  metis_tac[rrg_reached_root,rrg_reached_step]
QED

Theorem rrg_extension_exists_iff:
  (?bigger. (!x. MEM x rel ==> MEM x bigger) /\ rrp_cert code pub bigger pc w) <=>
  (!x. rrg_reached code pub rel (pc,w) x ==> rrg_needs code pub x <> NONE)
Proof
  eq_tac
  >- (rpt strip_tac >>
      `MEM x bigger` by metis_tac[rrg_reached_minimal] >>
      metis_tac[rrg_cert_iff_closed,rrg_conflicts_mem,rrg_nil]) >>
  strip_tac >> qexists_tac `rrg_least code pub rel (pc,w)` >>
  metis_tac[rrg_least_cert,rrg_least_mem,rrg_reached_held]
QED
