Theory observerConsumerExecution
Ancestors observerFactorExecution observerFactorRepair observerRepresentativeRepair observerFactor
          dependentRepairSupport scopedOperationExecution scopedOperationProgram
          residentSource residentExpr list option pair alist pred_set arithmetic

(* The program is the compiled body of the closed Nat-valued consumer.
   Cells follow the lexical names candidate, position, reading. No rows or
   operation replies are available; a usable answer must fit a table word. *)
Definition oce_read_def:
  oce_read eval program c k =
    OPTION_BIND (oEL k c) (λ(candidate,reading).
      case so_run_with eval [candidate;k;reading] [] [] program of
        SOValue SONat v => if v < 2 ** 64 then SOME v else NONE
      | _ => NONE)
End

Theorem oce_read_exact:
  oce_read eval program c k = SOME v <=>
  k < LENGTH c /\ v < 2 ** 64 /\
  so_run_with eval [FST (EL k c);k;SND (EL k c)] [] [] program = SOValue SONat v
Proof
  Cases_on `k < LENGTH c` >> simp[oce_read_def,oEL_THM] >>
  Cases_on `EL k c` >> simp[] >>
  Cases_on `so_run_with eval [q;k;r] [] [] program` >> simp[] >>
  Cases_on `s` >> simp[] >> rw[] >> metis_tac[]
QED

Theorem oce_read_native:
  oce_read soe_terms program c k = oce_read so_terms program c k
Proof
  Cases_on `oEL k c` >> simp[oce_read_def] >>
  Cases_on `x` >> simp[soe_program_exact,GSYM so_run_def]
QED

Definition oce_positions_def:
  oce_positions c direct = FILTER (λk. k IN direct) (GENLIST I (LENGTH c))
End

Definition oce_table_def:
  oce_table eval program c direct =
    OPT_MMAP (λk. OPTION_MAP ($, k) (oce_read eval program c k)) (oce_positions c direct)
End

Theorem oce_positions_exact:
  MEM k (oce_positions c direct) <=> k < LENGTH c /\ k IN direct
Proof simp[oce_positions_def,MEM_FILTER,MEM_GENLIST] >> metis_tac[]
QED

Theorem oce_table_native:
  oce_table soe_terms program c direct = oce_table so_terms program c direct
Proof simp[oce_table_def,oce_read_native]
QED

Triviality oce_enumerate:
  !ks rows. OPT_MMAP (λk. OPTION_MAP ($,k) (read k)) ks = SOME rows <=>
    MAP FST rows = ks /\ !k v. MEM (k,v) rows ==> read k = SOME v
Proof
  Induct >> Cases_on `rows` >> simp[OPTION_BIND_SOME,OPTION_MAP_EQ_SOME] >>
  PairCases_on `h` >> simp[] >> metis_tac[]
QED

Theorem oce_table_exact:
  oce_table eval program c direct = SOME rows <=>
  MAP FST rows = oce_positions c direct /\
  !k v. MEM (k,v) rows ==> oce_read eval program c k = SOME v
Proof simp[oce_table_def,oce_enumerate]
QED

Theorem oce_table_failure:
  oce_table eval program c direct = NONE <=>
  ?k. k < LENGTH c /\ k IN direct /\ oce_read eval program c k = NONE
Proof
  once_rewrite_tac[GSYM NOT_IS_SOME_EQ_NONE] >>
  PURE_REWRITE_TAC[oce_table_def,IS_SOME_OPT_MMAP,EVERY_MAP,combinTheory.o_DEF] >>
  simp[EVERY_MEM,EXISTS_MEM,combinTheory.o_DEF,oce_positions_exact,IS_SOME_MAP] >> metis_tac[]
QED

(* The contract reads this function only on direct positions. Its value
   elsewhere can be chosen freely. *)
Definition oce_see_def:
  oce_see rows k = case ALOOKUP rows k of NONE => 0n | SOME v => v
End

Theorem oce_table_value:
  oce_table eval program c direct = SOME rows /\ k < LENGTH c /\ k IN direct ==>
  ?v. ALOOKUP rows k = SOME v /\ oce_see rows k = v /\ oce_read eval program c k = SOME v
Proof
  simp[oce_table_exact] >> strip_tac >>
  `MEM k (MAP FST rows)` by metis_tac[oce_positions_exact] >>
  Cases_on `ALOOKUP rows k` >> gvs[ALOOKUP_NONE,oce_see_def] >> metis_tac[ALOOKUP_MEM]
QED

Theorem oce_representative_contract:
  ALL_DISTINCT [ac;ab;bc] /\ j IN ofc_middle a b (ofe_grant fs ab) i /\
  oce_table soe_terms program c (ofc_direct a c (ofe_grant fs ac) i) = SOME rows ==>
  let old = ofe_grant fs; see = oce_see rows;
      direct = ofc_direct a c (old ac) i;
      held = ofc_cover a b c (old ab) (old bc) (old ac) i j in
  (!k. k IN direct ==>
     so_run [FST (EL k c);k;SND (EL k c)] [] [] program = SOValue SONat (see k) /\
     see k < 2 ** 64) /\
  drs_rep direct
      (λks. let fresh = ofe_grant (ofe_supply fs bc (MAP (λk. (j,k)) ks)) in
            j IN ofc_observers see a b c (fresh ab) (fresh bc) (fresh ac) i)
      (orr_covers see direct held) /\
  (drs_min direct (orr_covers see direct held) chosen <=>
   chosen SUBSET direct /\ BIJ see chosen (IMAGE see direct DIFF IMAGE see held))
Proof
  strip_tac >> simp[LET_THM] >> conj_tac
  >- (gen_tac >> strip_tac >>
      `k < LENGTH c` by fs[ofc_direct_def] >>
      `oce_read so_terms program c k = SOME (oce_see rows k)`
        by metis_tac[oce_table_native,oce_table_value] >>
      fs[oce_read_exact,so_run_def]) >>
  irule (SIMP_RULE (srw_ss()) [LET_THM] ofe_representative_contract) >> gvs[]
QED

(* Both endpoints carry reading 96. The consumer may instead inspect the
   candidate or position on the very same two authorized endpoints. *)
Theorem oce_native_clients:
  let c = [(4n,96n);(88,96)]; d = {0n;1n};
      project = λk. SOReturn SONat (SOExpr 0 [SOCell k]) in
  oce_table soe_terms (project 2) c d = SOME [(0,96);(1,96)] /\
  oce_table soe_terms (project 0) c d = SOME [(0,4);(1,88)] /\
  oce_table soe_terms (project 1) c d = SOME [(0,0);(1,1)]
Proof
  simp[LET_THM,oce_table_def,oce_positions_def,oce_read_def,soe_program_exact,
       rich_listTheory.GENLIST,so_run_def,so_run_with_def,so_read_def,so_terms_def,
       so_one_def,so_take_def,so_lower_def,so_env_def,so_cell_def,interpret_def,
       read_field_def,safe_index_def,oEL_THM]
QED

(* A program may fault on an endpoint without affecting a contract over
   other endpoints. Expanding the domain here makes the entire table fail. *)
Theorem oce_native_overflow:
  let c = [(4n,96n);(88,96)];
      p = SOReturn SONat (SOExpr 0 [SOIf (SOEq (SOCell 1) (SOLit 1))
                              (SOLit (2 ** 64)) (SOCell 2)]) in
  oce_table soe_terms p c {0} = SOME [(0,96)] /\ oce_table soe_terms p c {0;1} = NONE
Proof
  simp[LET_THM,oce_table_def,oce_positions_def,oce_read_def,soe_program_exact,
       rich_listTheory.GENLIST,so_run_def,so_run_with_def,so_read_def,so_terms_def,
       so_one_def,so_take_def,so_lower_def,so_env_def,so_cell_def,interpret_def,
       read_field_def,safe_index_def,oEL_THM]
QED

Triviality oce_same_partition:
  (!x y. x IN ofc_direct a c ac i /\ y IN ofc_direct a c ac i ==>
         (f x = f y <=> g x = g y)) ==>
  ofc_observers f a b c ab bc ac i = ofc_observers g a b c ab bc ac i
Proof strip_tac >> irule SUBSET_ANTISYM >> conj_tac >> irule ofc_refine_observation >> metis_tac[]
QED

Theorem oce_actual_client_contracts:
  let a = ofe_demo_table 7; b = ofe_demo_table 1; c = ofe_demo_table 4;
      grant = ofe_grant ofe_demo_facts;
      observers = (λrows. ofc_observers (oce_see rows) a b c (grant 402) (grant 403) (grant 401) 0);
      run = (λcell. OPTION_MAP observers (oce_table soe_terms
                (SOReturn SONat (SOExpr 0 [SOCell cell])) c {0;1})) in
  run 2 = SOME {0;1} /\ run 1 = SOME {}
Proof
  mp_tac (SIMP_RULE (srw_ss()) [LET_THM,ofe_factor_def] ofe_native_separation) >>
  strip_tac >>
  simp[LET_THM,SIMP_RULE (srw_ss()) [LET_THM,GSYM ofe_demo_table_def] oce_native_clients] >>
  conj_tac
  >- (irule EQ_TRANS >> qexists_tac `ofc_observers (K 96n) (ofe_demo_table 7)
                 (ofe_demo_table 1) (ofe_demo_table 4) (ofe_grant ofe_demo_facts 402)
                 (ofe_grant ofe_demo_facts 403) (ofe_grant ofe_demo_facts 401) 0` >>
      conj_tac >- (irule oce_same_partition >> rw[] >> gvs[oce_see_def,ALOOKUP_def]) >> simp[]) >>
  irule EQ_TRANS >> qexists_tac `ofc_observers I (ofe_demo_table 7)
                 (ofe_demo_table 1) (ofe_demo_table 4) (ofe_grant ofe_demo_facts 402)
                 (ofe_grant ofe_demo_facts 403) (ofe_grant ofe_demo_facts 401) 0` >>
  conj_tac >- (irule oce_same_partition >> rw[] >> gvs[oce_see_def,ALOOKUP_def]) >> simp[ofc_open_identity]
QED
