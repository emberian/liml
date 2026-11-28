Theory scopedTraceEliminationSiblings
Ancestors scopedTraceEliminationGraph scopedTraceElimination list rich_list
          arithmetic option pair

(* Reordering deliveries changes the pointers carried by a branch. The donor,
   occurrence and transport data remain in their original order. *)
Definition sts_cell_def:
  sts_cell f (STGCell i s j row) = STGCell (f i) s j row
End
Definition sts_branch_def:
  sts_branch f (STGSeed c k) = STGSeed (sts_cell f c) k /\
  sts_branch f (STGVia b d m) = STGVia (sts_branch f b) (sts_cell f d) m
End
Definition sts_view_def:
  sts_view f (STGValue c k) = STGValue (sts_cell f c) k /\
  sts_view f (STGParent d p r m) = STGParent (sts_cell f d) (f p) r m
End
Theorem sts_cell_fields[simp]:
  stg_scope (sts_cell f c) = stg_scope c /\
  stg_occ (sts_cell f c) = stg_occ c /\ stg_row (sts_cell f c) = stg_row c /\
  stg_index (sts_cell f c) = f (stg_index c)
Proof Cases_on `c` >> simp[sts_cell_def,stg_scope_def,stg_occ_def,stg_row_def,stg_index_def]
QED
Theorem sts_branch_fields[simp]:
  !b. stg_first (sts_branch f b) = sts_cell f (stg_first b) /\
      stg_tip (sts_branch f b) = sts_cell f (stg_tip b) /\
      stg_cells (sts_branch f b) = MAP (sts_cell f) (stg_cells b) /\
      stg_depth (sts_branch f b) = stg_depth b /\
      stg_pick (sts_branch f b) = stg_pick b /\
      stg_current (sts_branch f b) = stg_current b /\
      stg_contract (sts_branch f b) = stg_contract b
Proof
  Induct >> simp[sts_branch_def,stg_first_def,stg_tip_def,stg_cells_def,stg_depth_def,
                 stg_pick_def,stg_current_def,stg_contract_def]
QED
Theorem sts_observations[simp]:
  !b. stg_initial (sts_branch f b) = stg_initial b /\
      stg_hops (sts_branch f b) = stg_hops b /\
      stg_marks (sts_branch f b) = stg_marks b
Proof
  Induct >> simp[stg_initial_def,sts_branch_def,stg_hops_def,stg_marks_def,stg_hop_def,
                 stg_first_def,stg_pick_def,stg_current_def]
QED

Definition sts_edge_def:
  sts_edge f (e : num # num # num list option) = (f (FST e), SND e)
End
Definition sts_reason_def:
  sts_reason f (STGLeaf ks) = STGLeaf ks /\
  sts_reason f (STGFrom es) = STGFrom (MAP (sts_edge f) es)
End
Definition sts_node_def:
  sts_node f (s:num list, rows:(num # num list) list, r) = (s,rows,sts_reason f r)
End

(* The graph reader's backward-edge check is local to the delivered row.
   Independent nodes may cross even when f fails to preserve global order. *)
Definition sts_prior_def:
  sts_prior f i j (STGLeaf ks) = T /\
  sts_prior f i j (STGFrom es) =
    (j < LENGTH es ==> (f (FST (EL j es)) < f i <=> FST (EL j es) < i))
End

Theorem sts_read_reindex:
  oEL (f i) h = OPTION_MAP (sts_node f) (oEL i g) /\
  (!s rows r. oEL i g = SOME (s,rows,r) ==>
     (ap i (s,rows,r) <=> bp (f i) (sts_node f (s,rows,r))) /\ sts_prior f i j r)
  ==> stg_read w bp h (f i) j = OPTION_MAP (sts_view f) (stg_read w ap g i j)
Proof
  Cases_on `oEL i g` >> simp[stg_read_def] >> PairCases_on `x` >>
  Cases_on `x2` >> simp[sts_node_def,sts_reason_def,sts_prior_def] >>
  rpt strip_tac >> simp[] >>
  rpt (IF_CASES_TAC >> gvs[EL_MAP,sts_view_def,sts_cell_def,sts_edge_def])
QED

(* The support names only the row reads that can affect this answer. Nodes
   outside it may even have a different authority decision or donor. *)
Definition sts_support_def:
  sts_support w ap g bp h f live <=>
    !i j. live i j ==>
      oEL (f i) h = OPTION_MAP (sts_node f) (oEL i g) /\
      (!s rows r. oEL i g = SOME (s,rows,r) ==>
         (ap i (s,rows,r) <=> bp (f i) (sts_node f (s,rows,r))) /\ sts_prior f i j r) /\
      (!d p r m. stg_read w ap g i j = SOME (STGParent d p r m) ==> live p r)
End

(* If only the selected read is fixed, even other rows of the very same
   composite node can cite different publications. The reader still checks
   the receiving authority, the leaf's whole picks and the edge-table length. *)
Definition sts_reads_def:
  sts_reads w ap g bp h f live <=>
    !i j. live i j ==>
      stg_read w bp h (f i) j = OPTION_MAP (sts_view f) (stg_read w ap g i j) /\
      (!d p r m. stg_read w ap g i j = SOME (STGParent d p r m) ==> live p r)
End

Theorem sts_support_reads:
  sts_support w ap g bp h f live ==> sts_reads w ap g bp h f live
Proof
  rewrite_tac[sts_support_def,sts_reads_def] >> strip_tac >> rpt gen_tac >> strip_tac >>
  first_x_assum (qspecl_then [`i`,`j`] mp_tac) >> asm_rewrite_tac[] >> strip_tac >>
  conj_tac >- (irule sts_read_reindex >> simp[]) >> simp[]
QED

Theorem sts_extract_fuel:
  sts_reads w ap g bp h f live ==>
  !fuel i j. live i j ==> stg_extract w bp h fuel (f i) j =
    OPTION_MAP (sts_branch f) (stg_extract w ap g fuel i j)
Proof
  strip_tac >> Induct >- simp[stg_extract_def] >> rpt strip_tac >>
  qpat_x_assum `sts_reads _ _ _ _ _ _ _` (qspecl_then [`i`,`j`] mp_tac o
     REWRITE_RULE [sts_reads_def]) >> asm_rewrite_tac[] >> strip_tac >>
  Cases_on `stg_read w ap g i j` >> simp[stg_extract_def] >>
  Cases_on `x` >> simp[sts_view_def,sts_branch_def] >>
  `live n n0` by metis_tac[] >>
  qpat_x_assum `!i' j'. live i' j' ==> _` (qspecl_then [`n`,`n0`] mp_tac) >>
  simp[] >> disch_then SUBST1_TAC >>
  Cases_on `stg_extract w ap g fuel n n0` >> simp[] >>
  IF_CASES_TAC >> simp[sts_branch_def]
QED

Triviality sts_enough:
  SUC i <= k ==> stg_extract w ap g k i j = stg_extract w ap g (SUC i) i j
Proof
  strip_tac >>
  `!b. stg_extract w ap g k i j = SOME b <=> stg_extract w ap g (SUC i) i j = SOME b`
    by metis_tac[stg_extract_exact,stg_attested_sound,LESS_EQ_TRANS] >>
  Cases_on `stg_extract w ap g k i j` >> Cases_on `stg_extract w ap g (SUC i) i j` >>
  gvs[] >> metis_tac[optionTheory.SOME_11]
QED

Theorem sts_row_reindex:
  sts_reads w ap g bp h f live /\ live i j ==>
    stg_extract w bp h (SUC (f i)) (f i) j =
    OPTION_MAP (sts_branch f) (stg_extract w ap g (SUC i) i j)
Proof
  strip_tac >>
  drule sts_extract_fuel >> disch_then (qspecl_then [`SUC i + SUC (f i)`,`i`,`j`] mp_tac) >>
  simp[sts_enough]
QED

Theorem sts_extract_reindex:
  sts_support w ap g bp h f live /\ live i j ==>
    stg_extract w bp h (SUC (f i)) (f i) j =
    OPTION_MAP (sts_branch f) (stg_extract w ap g (SUC i) i j)
Proof strip_tac >> irule sts_row_reindex >> metis_tac[sts_support_reads]
QED
