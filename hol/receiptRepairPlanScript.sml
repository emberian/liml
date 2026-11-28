Theory receiptRepairPlan
Ancestors receiptRepairAntichain commonWitnessMapDebt commonWitnessOptionMap commonWitnessInterpretation
          receiptCells commonWitness list rich_list pair option arithmetic

(* Origin numbers name whole archived claims and their proofs. Donor debts
   are tagged separately by target case label. The receiving host identifies
   the pinned subject, provider, and credentials for this one cut. *)
Datatype:
  rrf_route = RRFOrigin num num (num list) | RRFDonor
End
Definition rrf_token_def:
  rrf_token (row:num # num list) (RRFOrigin k i js) = 2 * k /\
  rrf_token row RRFDonor = 2 * FST row + 1
End
Definition rrf_usable_def:
  (rrf_usable (catalog:num -> num list # (num # num list) list) eligible w row (RRFOrigin k i js) <=>
    eligible k row /\ common_value (SND (catalog k)) w /\ i < LENGTH (SND (catalog k)) /\
    cwm_valid (SND (EL i (SND (catalog k)))) (SND row) js) /\
  (rrf_usable catalog eligible w row RRFDonor <=> MEM w (SND row))
End
Definition rrf_menu_def:
  rrf_menu catalog eligible declared w row =
    FILTER (λr. r <> RRFDonor /\ rrf_usable catalog eligible w row r) (declared row) ++
    (if MEM w (SND row) then [RRFDonor] else [])
End
Theorem rrf_menu_exact:
  MEM r (rrf_menu catalog eligible declared w row) <=>
    rrf_usable catalog eligible w row r /\ (r = RRFDonor \/ MEM r (declared row))
Proof Cases_on `r` >> rw[rrf_menu_def,MEM_FILTER,rrf_usable_def] >> metis_tac[]
QED

Definition rrf_plan_def:
  rrf_plan options rows = MAP (λrow. MAP (rrf_token row) (options row)) rows
End
Definition rrf_selected_def:
  rrf_selected options bank rows routes <=>
    LIST_REL (λrow r. MEM r (options row) /\ MEM (rrf_token row r) bank) rows routes
End
Triviality rrf_list_selection:
  !rows. (?rs. LIST_REL R rows rs) <=> EVERY (λrow. ?r. R row r) rows
Proof Induct >> simp[LIST_REL_CONS1] >> metis_tac[]
QED
Theorem rrf_funds_exact:
  !rows. rrp_authorizes (rrf_plan options rows) bank <=>
    ?routes. rrf_selected options bank rows routes
Proof
  pure_rewrite_tac[rrp_authorizes_def,rrf_plan_def,rrf_selected_def,rrf_list_selection,EVERY_MAP] >>
  simp[EVERY_MEM,EXISTS_MEM,MEM_MAP] >> metis_tac[]
QED
Definition rrf_choose_def:
  rrf_choose options bank rows =
    OPT_MMAP (λrow. FIND (λr. MEM (rrf_token row r) bank) (options row)) rows
End
Triviality rrf_find:
  !xs. (IS_SOME (FIND P xs) <=> EXISTS P xs) /\
       (!r. FIND P xs = SOME r ==> MEM r xs /\ P r)
Proof Induct >> simp[FIND_thm] >> rw[] >> metis_tac[]
QED
Triviality rrf_find_hit:
  FIND P xs = SOME r ==> MEM r xs /\ P r
Proof metis_tac[rrf_find]
QED
Theorem rrf_choose_exists:
  IS_SOME (rrf_choose options bank rows) <=> rrp_authorizes (rrf_plan options rows) bank
Proof pure_rewrite_tac[rrf_choose_def,rrp_authorizes_def,rrf_plan_def,IS_SOME_OPT_MMAP,EVERY_MAP] >>
  simp[rrf_find,EVERY_MEM,EXISTS_MEM,MEM_MAP] >> metis_tac[]
QED
Theorem rrf_choose_selected:
  !rows rs. rrf_choose options bank rows = SOME rs ==> rrf_selected options bank rows rs
Proof
  Induct >> simp[rrf_choose_def,rrf_selected_def,OPTION_BIND_SOME,OPTION_MAP_EQ_SOME] >>
  rpt strip_tac >> gvs[rrf_choose_def,rrf_selected_def] >>
  drule rrf_find_hit >> simp[]
QED

(* A bank may pay for several routes. Selection returns one particular route
   per required case. Applying a source map uses the actual archived occurrence.
   The new positions are consumed in target order and must be exhausted. *)
Definition rrf_debts_def:
  rrf_debts [] rows = [] /\
  rrf_debts (r::rest) [] = [] /\
  rrf_debts (r::rest) (row::rows) =
    if r = RRFDonor then row::rrf_debts rest rows else rrf_debts rest rows
End
Definition rrf_merge_def:
  rrf_merge picks [] fresh = (if fresh = [] then SOME [] else NONE) /\
  rrf_merge picks (RRFOrigin k i js::rs) fresh =
    OPTION_MAP (CONS (EL (EL i (picks k)) js)) (rrf_merge picks rs fresh) /\
  rrf_merge picks (RRFDonor::rs) [] = NONE /\
  rrf_merge picks (RRFDonor::rs) (j::fresh) = OPTION_MAP (CONS j) (rrf_merge picks rs fresh)
End
Definition rrf_source_picks_def:
  rrf_source_picks catalog w picks routes <=>
    !k i js. MEM (RRFOrigin k i js) routes ==> valid_picks w (picks k) (SND (catalog k))
End
Triviality rrf_head:
  (?out. OPTION_MAP (CONS j) v = SOME out /\ valid_picks w out (row::rows)) <=>
    j < LENGTH (SND row) /\ EL j (SND row) = w /\ ?out. v = SOME out /\ valid_picks w out rows
Proof Cases_on `v` >> simp[valid_picks_def]
QED
Triviality rrf_source_tail:
  rrf_source_picks catalog w picks (r::rs) ==> rrf_source_picks catalog w picks rs
Proof simp[rrf_source_picks_def] >> metis_tac[]
QED
Triviality rrf_position:
  rrf_source_picks catalog w picks (RRFOrigin k i js::rs) /\
  MEM (RRFOrigin k i js) (rrf_menu catalog eligible declared w row) ==>
  EL (EL i (picks k)) js < LENGTH (SND row) /\ EL (EL (EL i (picks k)) js) (SND row) = w
Proof
  simp[rrf_source_picks_def,rrf_menu_exact,rrf_usable_def] >> rpt strip_tac >>
  qpat_x_assum `!k' i' js'. _` (qspecl_then [`k`,`i`,`js`] mp_tac) >>
  simp[] >> metis_tac[cwd_mapped_pick]
QED
Theorem rrf_merge_exact:
  !routes rows fresh.
    rrf_selected (rrf_menu catalog eligible declared w) bank rows routes /\
    rrf_source_picks catalog w picks routes ==>
    ((?out. rrf_merge picks routes fresh = SOME out /\ valid_picks w out rows) <=>
     valid_picks w fresh (rrf_debts routes rows))
Proof
  Induct >- (Cases >> Cases_on `fresh` >> simp[rrf_selected_def,rrf_merge_def,rrf_debts_def,valid_picks_def]) >>
  gen_tac >> Cases >- simp[rrf_selected_def] >>
  rename1 `rrf_selected _ _ (row::rows) (r::rs)` >>
  gen_tac >> strip_tac >>
  `rrf_selected (rrf_menu catalog eligible declared w) bank rows rs /\
   MEM r (rrf_menu catalog eligible declared w row)` by fs[rrf_selected_def] >>
  `rrf_source_picks catalog w picks rs` by metis_tac[rrf_source_tail] >>
  qpat_x_assum `!rows fresh. _` (qspec_then `rows` mp_tac) >> simp[] >> strip_tac >>
  Cases_on `r`
  >- (drule_all rrf_position >> pure_rewrite_tac[rrf_debts_def,rrf_merge_def,rrf_head] >> simp[]) >>
  Cases_on `fresh` >> pure_rewrite_tac[rrf_debts_def,rrf_merge_def,rrf_head] >> simp[valid_picks_def]
QED

(* Two independently eligible origins can both carry 88 into row 41.
   The second choice uses the other occurrence of 88. Row 53 has only
   the prospective donor route. Its actual response is not in the bank
   until the receiver checks a certificate for this outstanding case. *)
Definition rrf_demo_def:
  rrf_demo active = rrf_menu (λk. ([7n],[(12,[88])])) (λk row. active)
    (λrow. if FST row = 41 then [RRFOrigin 0 0 [0];RRFOrigin 1 0 [1]] else []) 88
End
Definition rrf_demo_rows_def:
  rrf_demo_rows = [(41n,[88n;88]);(53,[90;88])]
End
Triviality rrf_demo_active:
  rrf_demo T (41,[88;88]) = [RRFOrigin 0 0 [0];RRFOrigin 1 0 [1];RRFDonor] /\
  rrf_demo F (41,[88;88]) = [RRFDonor] /\ rrf_demo active (53,[90;88]) = [RRFDonor]
Proof
  simp[rrf_demo_def,rrf_menu_def,rrf_usable_def,common_value_def,cwi_vector_check]
QED
Triviality rrf_demo_clauses:
  rrf_plan (rrf_demo T) rrf_demo_rows = [[0;2;83];[107]] /\
  rrf_plan (rrf_demo F) rrf_demo_rows = [[83];[107]]
Proof simp[rrf_plan_def,rrf_demo_rows_def,rrf_demo_active,rrf_token_def]
QED
Theorem rrf_alternative_repairs:
  rrf_plan (rrf_demo T) rrf_demo_rows = [[0;2;83];[107]] /\
  rrp_minimal (rrf_plan (rrf_demo T) rrf_demo_rows) [0;107] /\
  rrp_minimal (rrf_plan (rrf_demo T) rrf_demo_rows) [2;107] /\
  rrp_minimal (rrf_plan (rrf_demo T) rrf_demo_rows) [83;107] /\
  ~rrp_authorizes (rrf_plan (rrf_demo T) rrf_demo_rows) [107] /\
  ~rrp_authorizes (rrf_plan (rrf_demo F) rrf_demo_rows) [0;107]
Proof pure_rewrite_tac[rrf_demo_clauses] >> EVAL_TAC
QED
Theorem rrf_observable_choice:
  rrf_choose (rrf_demo T) [2;107] rrf_demo_rows = SOME [RRFOrigin 1 0 [1];RRFDonor] /\
  rrf_choose (rrf_demo T) [0;2;107] rrf_demo_rows = SOME [RRFOrigin 0 0 [0];RRFDonor] /\
  rrf_merge (λk. [0]) [RRFOrigin 1 0 [1];RRFDonor] [1] = SOME [1;1] /\
  rrf_merge (λk. [0]) [RRFOrigin 0 0 [0];RRFDonor] [1] = SOME [0;1]
Proof simp[rrf_choose_def,rrf_demo_active,rrf_demo_rows_def,rrf_token_def,FIND_thm,rrf_merge_def]
QED
