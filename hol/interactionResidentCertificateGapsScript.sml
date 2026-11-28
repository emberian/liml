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
