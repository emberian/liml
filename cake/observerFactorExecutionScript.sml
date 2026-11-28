Theory observerFactorExecution
Ancestors observerFactorRepair observerRepresentativeRepair observerFactor
          dependentRepairSupport observerRefoliation
          scopedObservationExecution scopedObservationReader scopedObservationTable
          scopedObservationImage scopedFamilyExecution scopedOperationExecution scopedOperationProgram
          residentSource list alist pair option pred_set arithmetic

(* The receiver keeps separate roots for each of the three relations.
   Coordinates are original occurrence positions, even when readings coincide. *)
Definition ofe_grant_def:
  ofe_grant fs root i j <=> sfe_ground fs (root,i,j)
End

Theorem ofe_grant_exact:
  ofe_grant fs root = (λi j. MEM (root,i,j) fs)
Proof simp[FUN_EQ_THM,ofe_grant_def,sfe_ground_exact]
QED

Theorem ofe_grant_other_root:
  root <> other ==> ofe_grant ((other,u,v)::fs) root = ofe_grant fs root
Proof simp[ofe_grant_exact,FUN_EQ_THM]
QED

(* A batch supplies complete opcode-17 Ground triples. Repeating a grant
   or changing the order of the batch has the same effect on each query. *)
Definition ofe_supply_def:
  ofe_supply fs root supplied = MAP (λ(j,k). (root,j,k)) supplied ++ fs
End

Theorem ofe_supply_grant:
  ofe_grant (ofe_supply fs bc supplied) root =
  if root = bc then ofr_extend (ofe_grant fs root) (set supplied) else ofe_grant fs root
Proof
  Cases_on `root = bc` >>
  simp[ofe_supply_def,ofe_grant_exact,ofr_extend_def,FUN_EQ_THM,MEM_MAP,EXISTS_PROD] >>
  metis_tac[]
QED

(* Each missing occurrence edge must be supplied for a client that can
   inspect position. A client that reads through see may use any newly
   supplied representative of the same missing reading. *)
Theorem ofe_ground_repairs:
  ALL_DISTINCT [ac;ab;bc] ==>
  let old = ofe_grant fs;
      fresh = ofe_grant (ofe_supply fs bc supplied);
      direct = ofc_direct a c (old ac) i;
      held = ofc_cover a b c (old ab) (old bc) (old ac) i j in
  fresh ac = old ac /\ fresh ab = old ab /\
  (j IN ofc_early a b c (fresh ab) (fresh bc) (fresh ac) i <=>
   j IN ofc_middle a b (old ab) i /\ ofr_edges j (direct DIFF held) SUBSET set supplied) /\
  (j IN ofc_observers see a b c (fresh ab) (fresh bc) (fresh ac) i <=>
   j IN ofc_middle a b (old ab) i /\
   IMAGE see direct DIFF IMAGE see held SUBSET IMAGE see (ofr_additions direct (set supplied) j))
Proof simp[LET_THM,ofe_supply_grant,ofr_early_repair,ofr_readout_repair]
QED

(* An open consumer may fund a list of destination positions at its
   committed middle. This real grant judgment represents the same
   acceptance predicate whose minimal inputs are the representatives. *)
Theorem ofe_representative_contract:
  ALL_DISTINCT [ac;ab;bc] /\ j IN ofc_middle a b (ofe_grant fs ab) i ==>
  let old = ofe_grant fs;
      direct = ofc_direct a c (old ac) i;
      held = ofc_cover a b c (old ab) (old bc) (old ac) i j in
  drs_rep direct
      (λks. let fresh = ofe_grant (ofe_supply fs bc (MAP (λk. (j,k)) ks)) in
            j IN ofc_observers see a b c (fresh ab) (fresh bc) (fresh ac) i)
      (orr_covers see direct held) /\
  (drs_min direct (orr_covers see direct held) chosen <=>
   chosen SUBSET direct /\ BIJ see chosen (IMAGE see direct DIFF IMAGE see held))
Proof
  strip_tac >> fs[] >>
  simp[LET_THM,drs_rep_def,orr_representatives,oro_new_def,oro_support_def,
       ofe_supply_grant,ofr_readout_repair,LIST_TO_SET_MAP,GSYM ofr_edges_def,
       orr_covers_debt] >> rw[] >> simp[ofr_exact_edge_representatives]
QED

(* Retain the actual direct endpoints and both choice orders. A per-middle
   residual identifies precisely which direct occurrence that choice misses. *)
Definition ofe_factor_def:
  ofe_factor A B C ab bc ac i =
    let direct = ofc_direct A C ac i;
        late = ofc_late A B C ab bc ac i in
    (direct,late,ofc_early A B C ab bc ac i,direct DIFF late,
     λj. direct DIFF ofc_cover A B C ab bc ac i j)
End

(* Reversing the use of an immutable publication exchanges the two
   complete tables together with their gained and lost readings. *)
Definition ofe_orient_def:
  ofe_orient rev pub = OPTION_MAP
    (λ(a,b,added,lost). if rev then (b,a,lost,added) else (a,b,added,lost)) pub
End

(* The host verifies each oriented publication, compares its complete middle
   descriptor (ticket, label, fact and reader), and takes fs from one checked
   owner cut. At this boundary the candidate/readout tables are still ordered. *)
Definition ofe_join_def:
  ofe_join grant fs ab bc ac fromPin toPin i
    (SOME (A,B,added1:num list,lost1:num list)) (SOME (B',C,added2:num list,lost2:num list)) =
      (if ALL_DISTINCT [ac;ab;bc] /\ fromPin = toPin /\ B = B' /\ i < LENGTH A
       then SOME (ofe_factor A B C (grant fs ab) (grant fs bc) (grant fs ac) i) else NONE) /\
  ofe_join grant fs ab bc ac fromPin toPin i _ _ = NONE
End

Theorem ofe_join_exact:
  ofe_join grant fs ab bc ac fromPin toPin i leftPub rightPub = SOME result <=>
  ALL_DISTINCT [ac;ab;bc] /\ fromPin = toPin /\
  ?A B C gained lost gained' lost'.
    leftPub = SOME (A,B,gained,lost) /\ rightPub = SOME (B,C,gained',lost') /\ i < LENGTH A /\
    result = ofe_factor A B C (grant fs ab) (grant fs bc) (grant fs ac) i
Proof
  Cases_on `leftPub` >> Cases_on `rightPub` >> simp[ofe_join_def] >>
  PairCases_on `x` >> PairCases_on `x'` >> simp[ofe_join_def] >> rw[] >> metis_tac[]
QED

Triviality ofe_cut_width:
  EVERY (EVERY (λr. LENGTH r = 8)) journals /\ soi_cut journals context cases = SOME (rows,xs) ==>
  EVERY (λr. LENGTH r = 8) rows
Proof Cases_on `context` >> simp[soi_cut_exact,EVERY_EL] >> metis_tac[]
QED

Theorem ofe_replay_native:
  EVERY (EVERY (λr. LENGTH r = 8)) bank ==>
  soi_replay soe_terms bank l lc lp r rc rp = soi_replay so_terms bank l lc lp r rc rp
Proof
  strip_tac >> Cases_on `soi_cut bank l lc` >> simp[soi_replay_def] >>
  Cases_on `x` >> simp[] >> Cases_on `soi_cut bank r rc` >> simp[] >>
  Cases_on `x` >> simp[] >> metis_tac[ofe_cut_width,soi_audit_native]
QED

Theorem ofe_native_factor:
  EVERY (EVERY (λr. LENGTH r = 8)) bank1 /\ EVERY (EVERY (λr. LENGTH r = 8)) bank2 ==>
  ofe_join ofe_grant fs ab bc ac fromPin toPin i
      (ofe_orient rev1 (soi_replay soe_terms bank1 a lc lp b rc rp))
      (ofe_orient rev2 (soi_replay soe_terms bank2 b' lc' lp' c rc' rp')) =
  ofe_join (λfacts root x y. MEM (root,x,y) facts) fs ab bc ac fromPin toPin i
      (ofe_orient rev1 (soi_replay so_terms bank1 a lc lp b rc rp))
      (ofe_orient rev2 (soi_replay so_terms bank2 b' lc' lp' c rc' rp'))
Proof
  `ofe_grant = (λfacts root x y. MEM (root,x,y) facts)` by simp[FUN_EQ_THM,ofe_grant_def,sfe_ground_exact] >>
  simp[ofe_replay_native]
QED

(* Constant readers can merge different candidates. Their table still retains
   each occurrence and is computed against the selected journal. *)
Theorem ofe_const_table:
  EVERY (λr. LENGTH r = 8) journal /\ v < 2 ** 64 ==>
  soi_table (soi_read soe_terms ctx journal (SOReturn SONat (SOExpr 0 [SOLit v]))) xs =
  SOME (MAP (λn. (n,v)) xs)
Proof
  strip_tac >> drule soi_read_native >> disch_then (fn th => rewrite_tac [th]) >>
  fs[soi_table_at,soi_read_exact,EL_MAP,
     so_run_with_def,so_read_def,so_terms_def,so_lower_def,interpret_def,
     so_one_def,so_take_def]
QED

(* Both revisions resolve their own labelled alternatives and journal; a
   shared constant reading retains every original occurrence in each table. *)
Theorem ofe_parked_pair:
  soi_cut journals left lc = SOME (lj,xs) /\ soi_cut journals right rc = SOME (rj,ys) /\
  EVERY (λr. LENGTH r = 8) lj /\ EVERY (λr. LENGTH r = 8) rj /\ v < 2 ** 64 ==>
  let p = SOReturn SONat (SOExpr 0 [SOLit v]);
      lt = MAP (λn. (n,v)) xs; rt = MAP (λn. (n,v)) ys in
  soi_replay soe_terms journals left lc p right rc p =
    SOME (lt,rt,soi_unseen lt rt,soi_unseen rt lt)
Proof simp[LET_THM,soi_replay_def,soi_audit_def,soi_compare_exact,ofe_const_table]
QED

Definition ofe_demo_facts_def:
  ofe_demo_facts = [(401n,0n,0n);(401,0,1);(402,0,0);(402,0,1);(403,0,0);(403,1,1)]
End

Definition ofe_demo_table_def:
  ofe_demo_table n = [(n:num,96n);(88n,96n)]
End

Triviality ofe_demo_edges:
  ofc_direct (ofe_demo_table 7) (ofe_demo_table 4) (ofe_grant ofe_demo_facts 401) 0 = {0;1} /\
  ofc_middle (ofe_demo_table 7) (ofe_demo_table 1) (ofe_grant ofe_demo_facts 402) 0 = {0;1} /\
  (!j k. k IN ofc_direct (ofe_demo_table 1) (ofe_demo_table 4) (ofe_grant ofe_demo_facts 403) j <=>
    (j = 0 /\ k = 0) \/ (j = 1 /\ k = 1))
Proof
  simp[EXTENSION,ofc_direct_def,ofc_middle_def,ofe_demo_table_def,ofe_grant_exact,ofe_demo_facts_def] >>
  rw[] >> eq_tac >> strip_tac >> gvs[]
QED

Triviality ofe_demo_cover:
  ofc_cover (ofe_demo_table 7) (ofe_demo_table 1) (ofe_demo_table 4)
    (ofe_grant ofe_demo_facts 402) (ofe_grant ofe_demo_facts 403)
    (ofe_grant ofe_demo_facts 401) 0 j =
    (if j = 0 then {0} else if j = 1 then {1} else {})
Proof
  rw[EXTENSION,ofc_factor_witness,ofe_demo_edges] >> gvs[]
QED

Triviality ofe_demo_late:
  ofc_late (ofe_demo_table 7) (ofe_demo_table 1) (ofe_demo_table 4)
    (ofe_grant ofe_demo_facts 402) (ofe_grant ofe_demo_facts 403)
    (ofe_grant ofe_demo_facts 401) 0 = {0;1}
Proof simp[EXTENSION,ofc_late_def,ofc_factor_witness,ofe_demo_edges] >> metis_tac[]
QED

(* Both middle positions serve a client that only consumes the number 96.
   A client addressing the final occurrences sees the missing position. *)
Theorem ofe_native_separation:
  let a = ofe_demo_table 7; b = ofe_demo_table 1; c = ofe_demo_table 4;
      ab = ofe_grant ofe_demo_facts 402; bc = ofe_grant ofe_demo_facts 403;
      ac = ofe_grant ofe_demo_facts 401
  in ofe_factor a b c ab bc ac 0 =
       ({0;1},{0;1},{},{},λj. if j = 0 then {1} else if j = 1 then {0} else {0;1}) /\
     ofc_observers (K 96n) a b c ab bc ac 0 = {0;1}
Proof
  simp[LET_THM,ofe_factor_def,ofe_demo_edges,ofe_demo_cover,ofe_demo_late,
       ofc_early_def,ofc_observers_def] >>
  rpt conj_tac >| [rw[EXTENSION],irule EQ_EXT >> gen_tac,rw[EXTENSION]] >>
  Cases_on `x = 0` >> Cases_on `x = 1` >> gvs[EXTENSION]
QED

(* Both stored publications use the paid B occurrence at HOME as their
   source. The factor uses the first publication in reverse. *)
Definition ofe_demo_graph_def:
  ofe_demo_graph world branch targets =
    let journals = [[];[];[];[[22;0;0;33;0;93;7;8]]];
        p = SOReturn SONat (SOExpr 0 [SOLit 96]) in
    soi_replay soe_terms journals (SOIContext 71 1 4 0 41) [(41,[1;88])] p
      (SOIContext world branch 4 0 41) [(41,targets)] p
End

Theorem ofe_literal_graphs:
  ofe_demo_graph 72 3 [7;88] = SOME ([(1,96);(88,96)],[(7,96);(88,96)],[],[]) /\
  ofe_demo_graph 74 5 [4;88] = SOME ([(1,96);(88,96)],[(4,96);(88,96)],[],[])
Proof
  simp[ofe_demo_graph_def,LET_THM,soi_replay_def,soi_cut_def,
       soi_audit_def,soi_compare_def,ofe_const_table,ALOOKUP_def,
       oEL_THM,soi_unseen_def,finiteObservationOrderTheory.foo_first_def]
QED

Theorem ofe_literal_join:
  ofe_join ofe_grant ofe_demo_facts 402 403 401 pin pin 0
    (ofe_orient T (ofe_demo_graph 72 3 [7;88]))
    (ofe_orient F (ofe_demo_graph 74 5 [4;88])) =
  SOME ({0;1},{0;1},{},{},λj. if j = 0 then {1} else if j = 1 then {0} else {0;1})
Proof
  simp[ofe_literal_graphs,ofe_orient_def,ofe_join_def] >>
  mp_tac (SIMP_RULE (srw_ss()) [LET_THM,ofe_demo_table_def] ofe_native_separation) >> simp[]
QED

Theorem ofe_one_grant_enables_early_choice:
  let fs = (403n,0n,1n)::ofe_demo_facts in
  ofc_early (ofe_demo_table 7) (ofe_demo_table 1) (ofe_demo_table 4)
    (ofe_grant fs 402) (ofe_grant fs 403) (ofe_grant fs 401) 0 = {0}
Proof
  simp[LET_THM,EXTENSION,ofc_timing,ofc_middle_def,ofc_direct_def,
       ofe_grant_exact,ofe_demo_table_def,ofe_demo_facts_def] >>
  gen_tac >> Cases_on `x = 0` >> Cases_on `x = 1` >> gvs[] >>
  qexists_tac `0` >> simp[]
QED
