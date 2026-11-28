Theory sectionRouteWorlds
Ancestors sectionRouteClaims sectionRouteLookup commonWitness list rich_list pair option arithmetic

(* All programs and offers consult one immutable valuation at a leaf.
   Updating a coordinate affects every read of that coordinate. The base
   fixes facts outside the finite support; it is never queried there by a
   support-respecting admission. *)
Definition srw_put_def:
  srw_put a v prior = λk. if k = a then v else prior k
End
Definition srw_worlds_def:
  srw_worlds [] prior = [prior] /\
  srw_worlds (a::coords) prior =
    srw_worlds coords (srw_put a F prior) ++ srw_worlds coords (srw_put a T prior)
End
Theorem srw_worlds_exact:
  !coords prior world. MEM world (srw_worlds coords prior) <=>
    !k. ~MEM k coords ==> world k = prior k
Proof
  Induct >- (simp[FUN_EQ_THM,srw_worlds_def] >> metis_tac[]) >>
  simp[srw_worlds_def,srw_put_def] >> rpt gen_tac >>
  Cases_on ‘world h’ >> eq_tac >> rpt strip_tac >> gvs[] >> metis_tac[]
QED

Definition srw_cut_def:
  srw_cut history worlds = FILTER (λw. EVERY (λ(a,b). w a = b) history) worlds
End

Theorem srw_cut_worlds:
  MEM w (srw_cut history (srw_worlds coords base)) <=>
  (!a. ~MEM a coords ==> w a = base a) /\ (!a b. MEM (a,b) history ==> w a = b)
Proof simp[srw_cut_def,MEM_FILTER,srw_worlds_exact,EVERY_MEM,FORALL_PROD] >> metis_tac[]
QED

Theorem srw_reveal_one:
  srw_cut (history ++ [(a,b)]) worlds = FILTER (λw. w a = b) (srw_cut history worlds)
Proof simp[srw_cut_def,FILTER_FILTER,FILTER_EQ,EVERY_APPEND] >> metis_tac[]
QED

(* A finite observation program can ask the same question twice, choose its
   next address from its answer, and share it with another program. *)
Datatype:
  srw_test = SRWValue bool | SRWInspect 'a srw_test srw_test
End
Definition srw_eval_def:
  srw_eval world (SRWValue b) = b /\
  srw_eval world (SRWInspect a yes no) =
    if world a then srw_eval world yes else srw_eval world no
End
Definition srw_reads_def:
  srw_reads (SRWValue b) = [] /\
  srw_reads (SRWInspect a yes no) = a::(srw_reads yes ++ srw_reads no)
End
Theorem srw_supported_eval:
  !p. (!a. MEM a (srw_reads p) ==> u a = v a) ==> srw_eval u p = srw_eval v p
Proof Induct >> simp[srw_reads_def,srw_eval_def] >> metis_tac[]
QED

Definition srw_answers_def:
  srw_answers cohort offers accept world =
    FILTER (λw. EVERY (λold. accept world old (EL w offers)) cohort) (GENLIST I (LENGTH offers))
End
Definition srw_legal_def:
  srw_legal answers world NONE = (answers world = []) /\
  srw_legal answers world (SOME w) = MEM w (answers world)
End
Theorem srw_rank_exact:
  MEM w (srw_answers cohort offers accept world) <=>
  w < LENGTH offers /\ EVERY (λold. accept world old (EL w offers)) cohort
Proof simp[srw_answers_def,MEM_FILTER,MEM_GENLIST] >> metis_tac[]
QED
Theorem srw_rank_is_scoped_witness:
  cohort <> [] ==>
  (srw_legal (srw_answers cohort offers accept) world (SOME w) <=>
   common_decision scope scope (src_rows name (accept world) cohort offers) w = 0)
Proof simp[srw_legal_def,srw_rank_exact,src_decision,oEL_EQ_EL]
QED
Theorem srw_world_has_response:
  !world. ?move. srw_legal answers world move
Proof gen_tac >> Cases_on ‘answers world’ >>
  metis_tac[srw_legal_def,MEM]
QED

Theorem srw_same_support_same_ranks:
  (!a. MEM a coords ==> u a = v a) /\
  (!old r a. MEM old cohort /\ MEM r offers /\ MEM a (srw_reads (policy old r)) ==> MEM a coords) ==>
  srw_answers cohort offers (λw old r. srw_eval w (policy old r)) u =
  srw_answers cohort offers (λw old r. srw_eval w (policy old r)) v
Proof
  simp[srw_answers_def,FILTER_EQ,EVERY_MEM,MEM_GENLIST] >>
  metis_tac[MEM_EL,srw_supported_eval]
QED

(* An answer is fixed at a partial cut iff a single move works in every
   compatible world. Worldwise success and a common successful rank are
   different predicates on this relation. *)
Definition srw_uniform_def:
  srw_uniform answers worlds w = EVERY (λworld. MEM w (answers world)) worlds
End
Definition srw_worldwise_def:
  srw_worldwise answers worlds = EVERY (λworld. answers world <> []) worlds
End
Definition srw_impossible_def:
  srw_impossible answers worlds = EVERY (λworld. answers world = []) worlds
End
Theorem srw_leaf_exact:
  (?move. EVERY (λworld. srw_legal answers world move) worlds) <=>
  (?w. srw_uniform answers worlds w) \/ srw_impossible answers worlds
Proof simp[EXISTS_OPTION,srw_legal_def,srw_uniform_def,srw_impossible_def] >> metis_tac[]
QED

Theorem srw_four_cases:
  worlds <> [] ==>
  ((?w. srw_uniform answers worlds w) /\ srw_worldwise answers worlds) \/
  (srw_worldwise answers worlds /\ ~(?w. srw_uniform answers worlds w)) \/
  srw_impossible answers worlds \/
  ((?u. MEM u worlds /\ answers u = []) /\ (?v. MEM v worlds /\ answers v <> []))
Proof simp[srw_uniform_def,srw_worldwise_def,srw_impossible_def,EVERY_MEM] >> metis_tac[MEM]
QED

(* Some sufficient finite fact actually separates feasible worlds whenever
   no sound leaf exists. Pairwise disjoint answer sets are not required. *)
Theorem srw_distinguishing_read:
  worlds <> [] /\
  (!u v. MEM u worlds /\ MEM v worlds /\ (!a. MEM a coords ==> u a = v a) ==> answers u = answers v) /\
  ~(?move. EVERY (λworld. srw_legal answers world move) worlds) ==>
  ?a u v move. MEM a coords /\ MEM u worlds /\ MEM v worlds /\ u a <> v a /\
                srw_legal answers u move /\ ~srw_legal answers v move
Proof
  strip_tac >> Cases_on ‘worlds’ >> fs[EVERY_MEM] >>
  ‘?move. srw_legal answers h move’ by metis_tac[srw_world_has_response] >>
  ‘?v. MEM v (h::t) /\ ~srw_legal answers v move’ by (fs[EXISTS_MEM,combinTheory.o_DEF] >> metis_tac[]) >>
  ‘answers h <> answers v’ by (Cases_on ‘move’ >> gvs[srw_legal_def] >> metis_tac[]) >>
  metis_tac[MEM]
QED

(* One fixed fact q is read across the whole matrix. Each cell by itself
   has a possible positive completion. The conjunction q and not-q cannot
   admit their sole joint candidate in any consistent world. *)
Theorem srw_complementary_cases:
  let worlds = srw_worlds [7n] (K F);
      q = SRWInspect 7 (SRWValue T) (SRWValue F);
      nq = SRWInspect 7 (SRWValue F) (SRWValue T);
      answer = srw_answers [q;nq] [0n] (λw old r. srw_eval w old)
  in srw_impossible answer worlds /\
     EVERY (λold. EXISTS (λw. srw_eval w old) worlds) [q;nq]
Proof EVAL_TAC
QED

(* Both worlds admit a rank. The requested fact decides which one. *)
Theorem srw_worldwise_without_uniform:
  let worlds = srw_worlds [7n] (K F);
      q = SRWInspect 7 (SRWValue T) (SRWValue F);
      nq = SRWInspect 7 (SRWValue F) (SRWValue T);
      answer = srw_answers [()] [q;nq] (λw old r. srw_eval w r)
  in srw_worldwise answer worlds /\ ~(?w. srw_uniform answer worlds w) /\
     EVERY (λworld. srw_legal answer world (SOME (if world 7 then 0 else 1))) worlds
Proof EVAL_TAC >> metis_tac[DECIDE “0n <> 1”]
QED

val _ = List.app (fn (name,th) => if null (hyp th) then () else raise Fail name)
  (DB.thms "sectionRouteWorlds");
