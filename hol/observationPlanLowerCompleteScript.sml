Theory observationPlanLowerComplete
Ancestors observationPlanLower observationPlanCheck sectionRouteStrategy bit sorting relation list rich_list arithmetic option

(* Pack the branch to take for each coordinate into the same unsigned mask
   consumed by the independent verifier. *)
Definition opl_mask_def:
  opl_mask n choose = BIT_MODIFY n (λk old. choose k) 0
End

Theorem opl_mask_bound:
  ∀n. opl_mask n choose < 2 ** n
Proof
  Induct >> simp[opl_mask_def,BIT_MODIFY_def,SBIT_def,EXP] >>
  fs[opl_mask_def] >> Cases_on `choose n` >> simp[] >> decide_tac
QED

Theorem opl_mask_read:
  k < n ⇒ (op_bit k (opl_mask n choose) ⇔ choose k)
Proof
  `∀v. op_bit k v = BIT k v` by simp[op_bit_def,BIT_def,BITS_THM] >>
  simp[opl_mask_def,BIT_MODIFY_THM]
QED

Triviality opl_increasing_sorted:
  ∀xs. op_increasing xs ⇔ SORTED $< xs
Proof
  recInduct op_increasing_ind >> simp[op_increasing_def,SORTED_DEF]
QED

Theorem opl_allowed_part:
  opl_allowed n ws ⇒ opl_allowed n (srs_part read k b ws)
Proof
  simp[opl_allowed_def,opl_increasing_sorted,srs_part_def,EVERY_MEM,MEM_FILTER] >>
  metis_tac[SORTED_FILTER,transitive_LESS]
QED

Theorem opl_allowed_count:
  opl_allowed n (COUNT_LIST (2 ** n))
Proof simp[opl_allowed_def,opl_increasing_sorted,sorted_lt_count_list,EVERY_MEM,MEM_COUNT_LIST]
QED

Definition opl_answers_def:
  opl_answers rows = 0::MAP SUC (FLAT rows)
End

Triviality opl_row_support:
  MEM r (opl_row rows w) ⇒ MEM r (FLAT rows)
Proof
  Cases_on `oEL w rows` >> simp[opl_row_def,MEM_FLAT] >>
  fs[oEL_EQ_EL] >> metis_tac[MEM_EL]
QED

Theorem opl_terminal_solver:
  opl_terminal rows ws ⇔ srs_terminal (opl_legal rows) (opl_answers rows) ws <> NONE
Proof
  Cases_on `ws` >> simp[opl_terminal_exact,srs_terminal_iff,opl_answers_def] >>
  eq_tac >> strip_tac
  >- (Cases_on `a`
      >- (qexists_tac `0` >> simp[]) >>
      qexists_tac `SUC n` >> fs[opl_legal_def] >>
      metis_tac[opl_row_support,MEM_MAP]) >>
  metis_tac[]
QED

(* If the false branch can win, a counterstrategy must take the true branch.
   When both children fail, the resulting zero bit selects false. *)
Definition opl_branch_def:
  opl_branch d read rows keys ws k ⇔
    srs_solve d read (opl_legal rows) keys (opl_answers rows)
      (srs_part read k F ws) <> NONE
End

Theorem opl_branch_loses:
  srs_solve (SUC d) read (opl_legal rows) keys (opl_answers rows) ws = NONE ∧
  MEM k keys ∧ srs_split read k ws ⇒
  srs_solve d read (opl_legal rows) keys (opl_answers rows)
    (srs_part read k (opl_branch d read rows keys ws k) ws) = NONE
Proof
  Cases_on `opl_branch d read rows keys ws k` >> fs[opl_branch_def] >>
  metis_tac[srs_solve_step]
QED

(* Each internal row names one common mask for all permissible questions.
   Table concatenation permits the independent verifier to revisit a residual. *)
Definition opl_build_def:
  opl_build n 0 read rows keys ws = [] ∧
  opl_build n (SUC d) read rows keys ws =
    let live = FILTER (λk. srs_split read k ws) keys ;
        choice = opl_branch d read rows keys ws
    in if NULL live then [] else
      (SUC d::opl_mask n choice::ws)::
      FLAT (MAP (λk. opl_build n d read rows keys (srs_part read k (choice k) ws)) live)
End

Theorem opl_build_nodes:
  ∀d ws. opl_allowed n ws ⇒ EVERY (opl_node_ok n) (opl_build n d read rows keys ws)
Proof
  Induct >> simp[opl_build_def,LET_THM] >> rpt strip_tac >>
  IF_CASES_TAC >> simp[opl_node_ok_def,opl_mask_bound,EVERY_MEM,MEM_FLAT,MEM_MAP,PULL_EXISTS] >>
  fs[EVERY_MEM] >> metis_tac[opl_allowed_part]
QED

Theorem opl_refute_extend:
  ∀d ws cert more. opl_refute d read rows keys cert ws ∧
    (∀node. MEM node cert ⇒ MEM node more) ⇒
    opl_refute d read rows keys more ws
Proof
  Induct >- simp[opl_refute_def] >>
  gen_tac >> once_rewrite_tac[opl_refute_def] >> simp[opl_at_exists,EVERY_MEM] >>
  metis_tac[]
QED

Triviality opl_build_member:
  MEM k keys ∧ srs_split read k ws ∧
  MEM node (opl_build n d read rows keys
    (srs_part read k (opl_branch d read rows keys ws k) ws)) ⇒
  MEM node (opl_build n (SUC d) read rows keys ws)
Proof
  strip_tac >>
  `MEM k (FILTER (λk. srs_split read k ws) keys)` by simp[MEM_FILTER] >>
  `~NULL (FILTER (λk. srs_split read k ws) keys)` by metis_tac[NULL_EQ,MEM] >>
  simp[opl_build_def,LET_THM,MEM_FLAT,MEM_MAP,PULL_EXISTS,MEM_FILTER] >> metis_tac[]
QED

Theorem opl_build_complete:
  EVERY (λk. k < n) keys ⇒ ∀d ws.
  srs_solve d read (opl_legal rows) keys (opl_answers rows) ws = NONE ⇒
  opl_refute d read rows keys (opl_build n d read rows keys ws) ws
Proof
  simp_tac bool_ss [EVERY_MEM] >> strip_tac >> Induct
  >- simp[opl_refute_def,opl_terminal_solver,srs_solve_def] >>
  rpt strip_tac >>
  `~opl_terminal rows ws` by metis_tac[opl_terminal_solver,srs_solve_step] >>
  once_rewrite_tac[opl_refute_def] >> simp[opl_at_exists,EVERY_MEM] >>
  Cases_on `∃k. MEM k keys ∧ srs_split read k ws`
  >| [disj2_tac,metis_tac[]] >>
  qexists_tac `opl_mask n (opl_branch d read rows keys ws)` >> conj_tac
  >- (`~NULL (FILTER (λk. srs_split read k ws) keys)`
         by (fs[NULL_EQ,FILTER_EQ_NIL,EVERY_MEM] >> metis_tac[]) >>
      simp[opl_build_def,LET_THM]) >>
  rpt strip_tac >> Cases_on `srs_split read k ws` >> simp[] >>
  `k < n` by res_tac >>
  asm_simp_tac bool_ss [opl_mask_read] >>
  irule opl_refute_extend >>
  qexists_tac `opl_build n d read rows keys
    (srs_part read k (opl_branch d read rows keys ws k) ws)` >>
  metis_tac[opl_build_member,opl_branch_loses]
QED

Theorem opl_partial_complete:
  LENGTH rows = 2 ** n ∧ opl_allowed n present ⇒
  (srs_solve d op_bit (opl_legal rows) (COUNT_LIST n) (opl_answers rows) present = NONE ⇔
   ∃cert. opl_check_partial n rows present (SUC d) cert)
Proof
  strip_tac >> eq_tac >> strip_tac
  >- (qexists_tac `opl_build n d op_bit rows (COUNT_LIST n) present` >>
      simp[opl_check_partial_def,opl_build_nodes] >>
      `EVERY (λk. k < n) (COUNT_LIST n)` by simp[EVERY_MEM,MEM_COUNT_LIST] >>
      metis_tac[opl_build_complete]) >>
  fs[opl_check_partial_def] >> metis_tac[opl_refute_sound]
QED

(* Completeness uses the finite catalogue internally. Soundness quantifies over
   every competing answer catalogue, including answers absent from the file. *)
Theorem opl_partial_adversary_exact:
  LENGTH rows = 2 ** n ∧ opl_allowed n present ⇒
  ((∃cert. opl_check_partial n rows present (SUC d) cert) ⇔
   ∀answers tree. ~srs_wins d op_bit (opl_legal rows) (COUNT_LIST n) answers present tree)
Proof
  strip_tac >> eq_tac
  >- (simp[opl_check_partial_def] >> metis_tac[opl_refute_sound,srs_bounded_exact]) >>
  metis_tac[opl_partial_complete,srs_bounded_exact]
QED

Theorem opl_full_adversary_exact:
  LENGTH rows = 2 ** n ⇒
  ((∃cert. opl_check n rows (SUC d) cert) ⇔
   ∀answers tree. ~srs_wins d op_bit (opl_legal rows) (COUNT_LIST n)
                     answers (COUNT_LIST (LENGTH rows)) tree)
Proof
  strip_tac >> simp[opl_check_def] >>
  metis_tac[opl_partial_adversary_exact,opl_allowed_count]
QED
