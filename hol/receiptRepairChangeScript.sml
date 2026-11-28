Theory receiptRepairChange
Ancestors receiptRepairAntichain receiptRepairResidual dependentRepairSupport list pred_set

(* f reindexes positive tokens. A successful historical proof still needs
   the receiving cut's independent grant and replay. This comparison is
   only about the support commitment that can cross the change. *)
Definition rrc_preserves_def:
  rrc_preserves (f:num -> num) p q <=>
    EVERY (λdst. EXISTS (λsrc. EVERY (λt. MEM (f t) dst) src) p) q
End
Definition rrc_avoids_def:
  rrc_avoids f dst = FILTER (λt. ~MEM (f t) dst)
End
Triviality rrc_clause_test:
  rrc_preserves f p q <=>
    !d. MEM d q ==> ?c. MEM c p /\ IMAGE f (set c) SUBSET set d
Proof simp[rrc_preserves_def,EVERY_MEM,EXISTS_MEM,SUBSET_DEF,IN_IMAGE] >> metis_tac[]
QED
(* The upper bound on the candidate counterexample is the old inventory.
   If a target clause is missed, all old tokens avoiding it fund the old
   plan at once and fund none of that target clause. *)
Theorem rrc_changed_clause:
  MEM d q /\ ~EXISTS (λc. EVERY (λt. MEM (f t) d) c) p ==>
  rrp_authorizes p (rrc_avoids f d (FLAT p)) /\
  ~rrp_authorizes q (MAP f (rrc_avoids f d (FLAT p)))
Proof
  simp[rrp_funds_def,rrc_avoids_def,MEM_FILTER,MEM_FLAT,MEM_MAP,EXISTS_MEM,EVERY_MEM] >>
  metis_tac[]
QED
Theorem rrc_preserves_exact:
  rrc_preserves f p q <=>
    !s. rrp_funds p s ==> rrp_funds q (IMAGE f s)
Proof
  eq_tac
  >- (simp[rrc_clause_test,rrp_funds_def,SUBSET_DEF,IN_IMAGE] >> metis_tac[]) >>
  strip_tac >> rw[rrc_preserves_def,EVERY_MEM] >> CCONTR_TAC >>
  mp_tac (Q.INST [`d` |-> `dst`] rrc_changed_clause) >>
  fs[EXISTS_MEM,EVERY_MEM,LIST_TO_SET_MAP,combinTheory.o_DEF] >> metis_tac[]
QED
Theorem rrc_preserves_with_held:
  rrc_preserves f p (rrr_after held q) <=>
    !s. rrp_funds p s ==> rrp_funds q (set held UNION IMAGE f s)
Proof simp[rrc_preserves_exact,rrr_after_exact]
QED
Theorem rrc_composes:
  rrc_preserves f p q /\ rrc_preserves g q r ==> rrc_preserves (g o f) p r
Proof simp[rrc_preserves_exact,IMAGE_COMPOSE] >> metis_tac[]
QED
Theorem rrc_growth_counterexample:
  rrc_preserves (λn. n MOD 2) [[0;2];[1;3]] [[0];[1]] /\
  ~rrc_preserves I [[1;2];[2;3]] [[2]] /\
  rrc_avoids I [2] [1;2;2;3] = [1;3] /\
  rrp_minimal [[1;2];[2;3]] [1;3] /\ ~rrp_authorizes [[2]] [1;3]
Proof EVAL_TAC
QED

(* Minimal deletion blockers synthesize a positive clause code for every
   monotone finite-cut checker. It may be expensive to synthesize this
   code. After synthesis each proposed bank uses an ordinary clause scan. *)
Triviality rrc_as_hits:
  rrp_funds p s <=> drs_hits (drs_bundles p) s
Proof simp[rrp_funds_def,drs_hits_def,drs_bundles_def,IN_IMAGE,DISJOINT_DEF,EXTENSION] >> metis_tac[]
QED
Theorem rrc_synthesize:
  drs_rep (set inventory) check P /\ drs_up (set inventory) P /\ s SUBSET set inventory ==>
  (rrp_funds (drs_blockers check inventory) s <=> P s)
Proof
  strip_tac >> drule_all drs_semantic_bases >> strip_tac >> simp[rrc_as_hits] >>
  simp[GSYM drs_block_hits,drs_block_up,drs_block_twice]
QED
Theorem rrc_positive_exact:
  (?p. !s. s SUBSET set inventory ==> (rrp_funds p s <=> P s)) <=>
  drs_up (set inventory) P
Proof
  eq_tac
  >- (simp[drs_up_def] >> metis_tac[SUBSET_TRANS,rrp_up,drs_up_def]) >>
  strip_tac >> qexists_tac `drs_blockers (λxs. P (set xs)) inventory` >>
  `drs_rep (set inventory) (λxs. P (set xs)) P` by simp[drs_rep_def] >>
  metis_tac[rrc_synthesize]
QED
(* This authorization would require both supporting evidence and continued
   absence of an explicit veto. Its yes-to-no transition lies within the
   same inventory, so it cannot be compiled into any single positive plan. *)
Theorem rrc_veto_not_positive:
  ~?p. !s:num set. s SUBSET {1;2} ==> (rrp_funds p s <=> 1 IN s /\ 2 NOTIN s)
Proof
  strip_tac >>
  `rrp_funds p {1} /\ ~rrp_funds p {1;2}` by
    (conj_tac >- (qpat_x_assum `!s. _` (qspec_then `{1}` mp_tac) >> simp[]) >>
     qpat_x_assum `!s. _` (qspec_then `{1;2}` mp_tac) >> simp[]) >>
  `drs_up {1;2} (rrp_funds p)` by simp[rrp_up] >>
  fs[drs_up_def] >> qpat_x_assum `!x y. _` (qspecl_then [`{1}`,`{1;2}`] mp_tac) >> simp[]
QED
