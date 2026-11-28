Theory sectionObservationReindex
Ancestors sectionRouteSourceFacts sectionRouteWorlds sectionRouteClaims sectionRouteLookup
          list rich_list pair option pred_set arithmetic

(* A morphism assigns each source atom a finite test in the receiving
   environment. Graft the two source continuations onto its Bool leaves. *)
Definition sor_atom_def:
  sor_atom a = SRWInspect a (SRWValue T) (SRWValue F)
End
Definition sor_case_def:
  sor_case (SRWValue b) yes no = (if b then yes else no) /\
  sor_case (SRWInspect a y n) yes no =
    SRWInspect a (sor_case y yes no) (sor_case n yes no)
End
Definition sor_sub_def:
  sor_sub k (SRWValue b) = SRWValue b /\
  sor_sub k (SRWInspect a yes no) = sor_case (k a) (sor_sub k yes) (sor_sub k no)
End
Definition sor_world_def:
  sor_world k receiver = λa. srw_eval receiver (k a)
End

Theorem sor_case_eval:
  !t. srw_eval w (sor_case t yes no) =
      if srw_eval w t then srw_eval w yes else srw_eval w no
Proof Induct >> simp[sor_case_def,srw_eval_def] >> rw[]
QED

Theorem sor_naturality:
  !t. srw_eval v (sor_sub k t) = srw_eval (sor_world k v) t
Proof Induct >> simp[sor_sub_def,sor_world_def,sor_case_eval,srw_eval_def]
QED

Triviality sor_case_units:
  !t. sor_case t (SRWValue T) (SRWValue F) = t
Proof Induct >> simp[sor_case_def] >> rw[]
QED

Triviality sor_case_assoc:
  !t. sor_case (sor_case t p q) y n = sor_case t (sor_case p y n) (sor_case q y n)
Proof Induct >> simp[sor_case_def] >> rw[]
QED

Triviality sor_sub_case:
  !t. sor_sub k (sor_case t yes no) = sor_case (sor_sub k t) (sor_sub k yes) (sor_sub k no)
Proof Induct >> simp[sor_sub_def,sor_case_def,sor_case_assoc] >> rw[]
QED

Theorem sor_identity:
  (!p. sor_sub sor_atom p = p) /\ (!a. sor_sub k (sor_atom a) = k a) /\
  (!v. sor_world sor_atom v = v)
Proof
  conj_tac >- (Induct >> simp[sor_sub_def,sor_case_def,sor_atom_def]) >>
  simp[sor_sub_def,sor_atom_def,sor_case_units,sor_world_def,srw_eval_def,FUN_EQ_THM]
QED

Theorem sor_composition:
  (!p. sor_sub h (sor_sub k p) = sor_sub (λa. sor_sub h (k a)) p) /\
  (!u. sor_world k (sor_world h u) = sor_world (λa. sor_sub h (k a)) u)
Proof
  conj_tac >- (Induct >> simp[sor_sub_def,sor_sub_case]) >>
  simp[Once FUN_EQ_THM,sor_world_def,sor_naturality]
QED

(* Source reification interprets a resident operation and its captured
   continuations at one world; reindex before evaluating any of its reads. *)
Theorem sor_resident_continuation:
  srw_eval v (sor_sub k (srf_policy slot fixed fuel cells rows program)) =
  srf_member slot fixed fuel cells rows program (sor_world k v)
Proof simp[sor_naturality,srf_program_correct]
QED

(* Retain previously answered source questions. A transplanted answer
   constrains the complete interpretation of its source atom. *)
Definition sor_cut_def:
  sor_cut k history live =
    FILTER (λv. EVERY (λ(a,b). srw_eval v (k a) = b) history) live
End
Theorem sor_history_image:
  !live. MAP (sor_world k) (sor_cut k history live) =
         srw_cut history (MAP (sor_world k) live)
Proof simp[sor_cut_def,srw_cut_def,FILTER_MAP,combinTheory.o_DEF,sor_world_def]
QED

Definition sor_answers_def:
  sor_answers cohort offers policy =
    srw_answers cohort offers (λv old offer. srw_eval v (policy old offer))
End

Theorem sor_answers_naturality:
  sor_answers cohort offers (λold row. sor_sub k (policy old row)) =
    sor_answers cohort offers policy o sor_world k
Proof simp[FUN_EQ_THM,sor_answers_def,srw_answers_def,sor_naturality]
QED

Theorem sor_full_table:
  MAP (sor_answers cohort offers (λold row. sor_sub k (policy old row))) live =
    MAP (sor_answers cohort offers policy) (MAP (sor_world k) live)
Proof simp[sor_answers_naturality,MAP_MAP_o]
QED

(* MAP preserves row ordering and repetitions. Only the image matters to
   predicates quantified over the compatible worlds, which may form a
   strict subset of the old support. *)
Theorem sor_image_decisions:
  (!i. srw_uniform (ans o sor_world k) live i = srw_uniform ans (MAP (sor_world k) live) i) /\
  (srw_worldwise (ans o sor_world k) live = srw_worldwise ans (MAP (sor_world k) live)) /\
  (srw_impossible (ans o sor_world k) live = srw_impossible ans (MAP (sor_world k) live)) /\
  (!i. EXISTS (λv. MEM i ((ans o sor_world k) v)) live =
       EXISTS (λw. MEM i (ans w)) (MAP (sor_world k) live))
Proof simp[srw_uniform_def,srw_worldwise_def,srw_impossible_def,EVERY_MAP,EXISTS_MAP,combinTheory.o_DEF]
QED

(* A universal decision genuinely becomes true exactly when every old
   counterexample is outside the new image and at least one existed. *)
Theorem sor_new_decision:
  set (MAP (sor_world k) live) SUBSET set source ==>
  (EVERY (P o sor_world k) live /\ ~EVERY P source <=>
   (?u. MEM u source /\ ~P u) /\
   (!u. MEM u source /\ ~P u ==> ~MEM u (MAP (sor_world k) live)))
Proof simp[EVERY_MEM,EXISTS_MEM,MEM_MAP,SUBSET_DEF] >> metis_tac[]
QED

Theorem sor_surjective_decision:
  set (MAP (sor_world k) live) = set source ==>
  (EVERY (P o sor_world k) live = EVERY P source)
Proof
  strip_tac >>
  `EVERY (P o sor_world k) live = EVERY P (MAP (sor_world k) live)`
    by simp[EVERY_MAP,combinTheory.o_DEF] >>
  pop_assum SUBST1_TAC >> fs[EXTENSION,EVERY_MEM] >> metis_tac[]
QED

(* The rank is the ordinal in the ordered basis fiber, not the raw row
   ordinal. This equation applies to the roster actually opened by reroute. *)
Theorem sor_native_rank:
  srl_open dict recd = SOME tokens ==>
  (MEM i (sor_answers cohort (srl_choices basis key 0 tokens)
                  (λold row. sor_sub k (policy old row)) v) <=>
   ?offer. srl_reroute dict basis key i recd = SOME (SOME offer) /\
           EVERY (λold. srw_eval (sor_world k v) (policy old offer)) cohort)
Proof
  strip_tac >> simp[sor_answers_naturality,sor_answers_def,srl_reroute_def,srw_rank_exact,oEL_EQ_EL] >>
  metis_tac[]
QED

Theorem sor_rank_replay:
  srl_open dict oldReport = SOME tokens /\ srl_open dict newReport = SOME tokens /\
  srl_reroute dict basis key i oldReport = SOME (SOME offer) ==>
  srl_reroute dict basis key i newReport = SOME (SOME offer) /\
  (MEM i (sor_answers cohort (srl_choices basis key 0 tokens)
                    (λold row. sor_sub k (policy old row)) v) <=>
   EVERY (λold. srw_eval (sor_world k v) (policy old offer)) cohort)
Proof strip_tac >> gvs[srl_reroute_def,sor_answers_naturality,sor_answers_def,srw_rank_exact,oEL_EQ_EL]
QED

Definition sor_equal_guard_def:
  sor_equal_guard q r =
    SRWInspect q (sor_atom r) (SRWInspect r (SRWValue F) (SRWValue T))
End

(* The two old keys are independent. In the receiving environment both
   read key 17; complementing only the second selects the opposite image.
   Each table below uses the same singleton roster and cohort. *)
Theorem sor_alias_flip:
  let worlds = srw_worlds [2n;5] (K F); live = srw_worlds [17n] (K F);
      policy = (λold row. sor_equal_guard 2 5);
      alias = (λa:num. sor_atom 17n);
      flip = (λa:num. if a = 5 then SRWInspect 17n (SRWValue F) (SRWValue T)
                      else sor_atom 17n);
      base = sor_answers [()] [71n] policy;
      joined = sor_answers [()] [71n] (λold row. sor_sub alias (policy old row));
      opposed = sor_answers [()] [71n] (λold row. sor_sub flip (policy old row))
  in MAP base worlds = [[0];[];[];[0]] /\
     MAP joined live = [[0];[0]] /\ MAP opposed live = [[];[]] /\
     ~srw_uniform base worlds 0 /\ ~srw_worldwise base worlds /\ ~srw_impossible base worlds /\
     srw_uniform joined live 0 /\ srw_worldwise joined live /\ srw_impossible opposed live
Proof EVAL_TAC
QED

Theorem sor_changed_roster:
  oEL 0 (srl_choices (K 0n) 0 0 [11n;23]) = SOME (0,11) /\
  oEL 0 (srl_choices (K 0n) 0 0 [23n;11]) = SOME (0,23) /\ 11n <> 23
Proof EVAL_TAC
QED

(* A saved Candle receipt has already been verified at its issuing scope.
   Its extracted (atom,bit) is replayed against the receiving world. An
   incompatible observation invalidates the cut even if a candidate guard
   in isolation would have returned true. *)
Definition sor_holds_def:
  sor_holds checks v <=> EVERY (λ(g,b). srw_eval v g = b) checks
End
Definition sor_records_def:
  sor_records k history = MAP (λ(a,b). (k a,b)) history
End
Definition sor_pull_def:
  sor_pull k checks lookup v =
    if sor_holds checks v then lookup (sor_world k v) else NONE
End
Definition sor_saved_def:
  sor_saved k history ans = sor_pull k (sor_records k history) (SOME o ans)
End

Theorem sor_records_exact:
  sor_holds (sor_records k history) v <=>
    !a b. MEM (a,b) history ==> sor_world k v a = b
Proof simp[sor_holds_def,sor_records_def,EVERY_MEM,MEM_MAP,EXISTS_PROD,FORALL_PROD,sor_world_def] >> metis_tac[]
QED

Theorem sor_saved_some:
  sor_saved k history ans v = SOME ranks <=>
  (!a b. MEM (a,b) history ==> sor_world k v a = b) /\ ranks = ans (sor_world k v)
Proof simp[sor_saved_def,sor_pull_def,sor_records_exact] >> rw[] >> metis_tac[]
QED

Theorem sor_saved_outside:
  sor_saved k history ans v = NONE <=>
  ?a b. MEM (a,b) history /\ sor_world k v a <> b
Proof simp[sor_saved_def,sor_pull_def,sor_records_exact] >> rw[] >> metis_tac[]
QED

Theorem sor_saved_rank:
  MEM i (case sor_saved k history ans v of NONE => [] | SOME ranks => ranks) <=>
  (!a b. MEM (a,b) history ==> sor_world k v a = b) /\ MEM i (ans (sor_world k v))
Proof simp[sor_saved_def,sor_pull_def,sor_records_exact] >> rw[] >> metis_tac[]
QED

Theorem sor_saved_domain:
  (!v. MEM v live ==> sor_saved k history ans v = NONE) <=>
  sor_cut k history live = []
Proof simp[sor_cut_def,sor_saved_outside,FILTER_EQ_NIL,EVERY_MEM,FORALL_PROD,sor_world_def] >> metis_tac[]
QED

Theorem sor_inside_domain:
  MEM v (sor_cut k history live) <=>
  MEM v live /\ !a b. MEM (a,b) history ==> sor_world k v a = b
Proof simp[sor_cut_def,MEM_FILTER,EVERY_MEM,FORALL_PROD,sor_world_def] >> metis_tac[]
QED

(* Test the coherent domain before classifying a terminal. This gives the
   same selected rank, mixed feasibility, or refusal at every old valuation
   in the image of that domain. Parallel aliases do not create new rows. *)
Theorem sor_paid_decisions:
  let coherent = sor_cut k history live;
      image = MAP (sor_world k) coherent
  in
    (coherent = [] <=> !v. MEM v live ==> sor_saved k history ans v = NONE) /\
    (!i. srw_uniform ans image i <=>
         !v ranks. MEM v live /\ sor_saved k history ans v = SOME ranks ==> MEM i ranks) /\
    (srw_worldwise ans image <=> !v. MEM v live ==> sor_saved k history ans v <> SOME []) /\
    (srw_impossible ans image <=>
       !v ranks. MEM v live /\ sor_saved k history ans v = SOME ranks ==> ranks = [])
Proof
  simp_tac bool_ss [LET_THM] >> conj_tac >- metis_tac[sor_saved_domain] >>
  simp[srw_uniform_def,srw_worldwise_def,srw_impossible_def,EVERY_MEM,MEM_MAP,sor_saved_some,
       sor_inside_domain] >> metis_tac[]
QED

Theorem sor_paid_native_rank:
  srl_open dict recd = SOME tokens ==>
  ((?ranks. sor_saved k history (sor_answers cohort (srl_choices basis key 0 tokens) policy) v =
             SOME ranks /\ MEM i ranks) <=>
   (!a b. MEM (a,b) history ==> sor_world k v a = b) /\
   ?offer. srl_reroute dict basis key i recd = SOME (SOME offer) /\
           EVERY (λold. srw_eval (sor_world k v) (policy old offer)) cohort)
Proof
  strip_tac >> simp[sor_saved_some,sor_answers_def,srl_reroute_def,srw_rank_exact,oEL_EQ_EL] >>
  metis_tac[]
QED

Theorem sor_history_reindex:
  sor_holds (MAP (λ(g,b). (sor_sub h g,b)) oldChecks) v =
  sor_holds oldChecks (sor_world h v)
Proof pure_rewrite_tac[sor_holds_def,EVERY_MAP] >> simp[EVERY_MEM,FORALL_PROD,sor_naturality]
QED

Triviality sor_holds_append:
  sor_holds (priorTests ++ more) v <=> sor_holds priorTests v /\ sor_holds more v
Proof simp[sor_holds_def,EVERY_APPEND]
QED

(* Intervening paid facts live in two different namespaces. Transport
   the earlier checks before conjoining them with the later checks. *)
Theorem sor_paid_composition:
  sor_pull h recentChecks (sor_pull k oldChecks lookup) =
  sor_pull (λa. sor_sub h (k a))
           (recentChecks ++ MAP (λ(g,b). (sor_sub h g,b)) oldChecks) lookup
Proof
  simp[FUN_EQ_THM,sor_pull_def,sor_holds_append,sor_history_reindex,sor_composition] >> rw[] >> gvs[]
QED

Theorem sor_paid_alias_flip:
  let live = srw_worlds [17n] (K F); history = [(2n,T);(5,F)];
      alias = (λa:num. sor_atom 17n);
      flip = (λa:num. if a = 5 then SRWInspect 17n (SRWValue F) (SRWValue T)
                      else sor_atom 17n);
      ans = sor_answers [()] [71n] (λold row. sor_equal_guard 2 5)
  in sor_cut alias history live = [] /\
     MAP (sor_saved alias history ans) live = [NONE;NONE] /\
     LENGTH (sor_cut flip history live) = 1 /\
     MAP (sor_saved flip history ans) live = [NONE;SOME []]
Proof EVAL_TAC
QED

val _ = List.app (fn (name,th) =>
  let val (oracles,_) = Tag.dest_tag (Thm.tag th)
  in if null (hyp th) andalso List.all (fn x => x = "DISK_THM") oracles
     then () else raise Fail name end)
  (DB.thms "sectionObservationReindex");
