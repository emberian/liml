Theory interactionResidentLaws
Ancestors interactionResident list alist option pair arithmetic

(* Shape admission covers both fresh events and fresh state-signal updates;
   the envelope policy in interactionNet determines when an occurrence acts. *)
Definition rr_accepts_def:
  rr_accepts (RRPort name event schema) (RRMsg expected tag fields) <=>
    expected = RRPort name event schema /\ ALOOKUP schema tag = SOME (LENGTH fields)
End

Theorem rr_schema_lookup:
  !edges tag. ALOOKUP (MAP (λ(k,a,p). (k,a)) edges) tag = OPTION_MAP FST (ALOOKUP edges tag)
Proof
  Induct >> simp[] >> rpt gen_tac >> PairCases_on `h` >> simp[] >> rw[]
QED

Theorem rr_admission_exact:
  IS_SOME (rr_reply n msg) <=> rr_accepts (rr_signature n) msg
Proof
  Cases_on `n` >> Cases_on `msg` >>
  simp[rr_reply_def,rr_accepts_def,rr_signature_def,rr_schema_lookup] >>
  BasicProvers.every_case_tac >> gvs[] >> metis_tac[]
QED

Theorem rr_rank_bound:
  p < sizeBound /\ q < width ==> p * width + q < sizeBound * width
Proof
  strip_tac >>
  `p * width + q < SUC p * width` by simp[MULT_CLAUSES] >>
  `SUC p <= sizeBound` by decide_tac >>
  `SUC p * width <= sizeBound * width` by simp[] >> decide_tac
QED

Theorem rr_product_length:
  !xs. LENGTH (FLAT (MAP (λx. MAP (f x) ys) xs)) = LENGTH xs * LENGTH ys
Proof
  Induct >> simp[MULT_CLAUSES]
QED

Theorem rr_product_index:
  !xs p. p < LENGTH xs /\ q < LENGTH ys ==>
    EL (p * LENGTH ys + q) (FLAT (MAP (λx. MAP (f x) ys) xs)) = f (EL p xs) (EL q ys)
Proof
  Induct >> simp[] >> Cases_on `p` >> simp[MULT_CLAUSES,EL_APPEND_EQN,EL_MAP] >>
  rpt strip_tac >> simp[] >> metis_tac[ADD_COMM]
QED

Theorem rr_compile_at:
  p < LENGTH code /\ q < LENGTH wire ==>
  oEL (p * LENGTH wire + q) (rr_compile code wire) =
     SOME (rr_row (LENGTH wire) (EL p code) (EL q wire))
Proof
  strip_tac >> PURE_REWRITE_TAC[rr_compile_def,oEL_THM,rr_product_length] >>
  `p * LENGTH wire + q < LENGTH code * LENGTH wire` by metis_tac[rr_rank_bound] >>
  asm_rewrite_tac[] >> metis_tac[rr_product_index]
QED

Theorem rr_compile_length:
  LENGTH (rr_compile code wire) = LENGTH code * LENGTH wire
Proof
  simp[rr_compile_def,rr_product_length]
QED

Theorem rr_branch_bound:
  EVERY (λ(k,a,p). p < bound) edges /\ IS_SOME (ALOOKUP edges tag) ==>
  SND (rr_branch edges tag) < bound
Proof
  Cases_on `ALOOKUP edges tag` >> simp[rr_branch_def] >> Cases_on `x` >> simp[] >>
  simp[EVERY_MEM] >> strip_tac >> first_x_assum (qspec_then `(tag,q,r)` mp_tac) >>
  simp[] >> metis_tac[ALOOKUP_MEM]
QED

Theorem rr_advance_bound:
  rr_valid code /\ rr_advance code pc m = SOME u ==> u < LENGTH code
Proof
  Cases_on `oEL pc code` >> simp[rr_advance_def] >>
  Cases_on `x` >> Cases_on `m` >> simp[rr_reply_def] >>
  BasicProvers.every_case_tac >> gvs[rr_valid_def,EVERY_MEM] >>
  strip_tac >> gvs[] >>
  `MEM (RRNode n b l) code` by metis_tac[oEL_EQ_EL,MEM_EL] >>
  first_x_assum drule >> simp[rr_node_ok_def,EVERY_MEM,FORALL_PROD] >>
  metis_tac[ALOOKUP_MEM]
QED

Theorem rr_mapped_valid:
  rr_node_ok sizeBound n /\ rr_compatible width n v ==>
    rr_node_ok (sizeBound * width) (rr_mapped width n v)
Proof
  Cases_on `n` >> Cases_on `v` >>
  simp[rr_node_ok_def,rr_compatible_def,rr_mapped_def,EVERY_MAP,MAP_MAP_o,
       combinTheory.o_DEF,LAMBDA_PROD,rr_link_def] >>
  simp[EVERY_MEM,FORALL_PROD] >> rpt strip_tac
  >- (`MAP (λ(k,tag,p). k) l' = MAP FST l'` suffices_by simp[] >>
      irule MAP_CONG >> simp[FORALL_PROD]) >>
  `SND (rr_branch l p_1') < sizeBound` by
     (irule rr_branch_bound >> simp[EVERY_MEM,FORALL_PROD] >> metis_tac[]) >>
  metis_tac[rr_rank_bound,ADD_COMM,MULT_COMM]
QED

Theorem rr_row_valid:
  rr_node_ok nbound n /\ rr_pair_ok width n table ==>
  rr_node_ok (nbound * width) (rr_row width n table)
Proof
  Cases_on `ALOOKUP table (rr_name n)` >> simp[rr_pair_ok_def,rr_row_def] >>
  metis_tac[rr_mapped_valid]
QED

Theorem rr_compile_valid:
  rr_mountable code wire ==> rr_valid (rr_compile code wire)
Proof
  simp[rr_mountable_def,rr_valid_def,rr_compile_length,rr_compile_def,EVERY_MEM,
       MEM_FLAT,MEM_MAP,PULL_EXISTS] >> rpt strip_tac
  >- (Cases_on `code` >> Cases_on `wire` >> gvs[]) >>
  metis_tac[rr_row_valid,MULT_COMM]
QED
