Theory sectionRouteGroundPlan
Ancestors sectionRouteSourceFacts sectionRouteWorlds sectionRouteStrategy sectionRouteClaims
          commonWitness list rich_list pair option arithmetic

(* Only facts appearing in this particular cohort's source executions are
   eligible. Distinct addresses can recur in different rows and branches. *)
Definition srg_keys_def:
  srg_keys cohort offers policy = nub
    (FLAT (MAP (λold. FLAT (MAP (λr. srw_reads (policy old r)) offers)) cohort))
End
Theorem srg_key_exact:
  MEM k (srg_keys cohort offers policy) <=>
    ?old r. MEM old cohort /\ MEM r offers /\ MEM k (srw_reads (policy old r))
Proof simp[srg_keys_def,MEM_nub,MEM_FLAT,MEM_MAP,PULL_EXISTS]
QED
Definition srg_patch_def:
  srg_patch keys prior w = λk. if MEM k keys then w k else prior k
End
Triviality srg_patch_step:
  srg_patch keys (srw_put k (w k) prior) w = srg_patch (k::keys) prior w
Proof simp[srg_patch_def,srw_put_def,FUN_EQ_THM] >> metis_tac[]
QED
Definition srg_pick_def:
  srg_pick [] = NONE /\ srg_pick (r::rs) = SOME r
End
Definition srg_actions_def:
  srg_actions offers = NONE :: MAP SOME (GENLIST I (LENGTH offers))
End

(* Reading every relevant coordinate and then picking is a fallback with
   certified finite cost. The least-cost solver can terminate earlier when
   the same legal answer works throughout a remaining subproblem. *)
Definition srg_scan_def:
  srg_scan [] prior answers = SRSStop (srg_pick (answers prior)) /\
  srg_scan (a::keys) prior answers =
    SRSAsk a (srg_scan keys (srw_put a F prior) answers)
             (srg_scan keys (srw_put a T prior) answers)
End
Theorem srg_scan_run:
  !keys prior. (!k. MEM k keys ==> MEM k allowed) ==>
    srs_run (LENGTH keys) (λa w. w a) allowed w (srg_scan keys prior answers) =
    SOME (srg_pick (answers (srg_patch keys prior w)))
Proof
  Induct >- simp[srg_scan_def,srs_run_def,srg_patch_def,ETA_THM] >>
  rpt gen_tac >> strip_tac >>
  ‘MEM h allowed /\ !a. MEM a keys ==> MEM a allowed’ by metis_tac[MEM] >>
  ‘(if w h then srg_scan keys (srw_put h T prior) answers
     else srg_scan keys (srw_put h F prior) answers) =
     srg_scan keys (srw_put h (w h) prior) answers’ by (Cases_on ‘w h’ >> simp[]) >>
  simp[srg_scan_def,srs_run_def,srg_patch_step]
QED
Triviality srg_pick_laws:
  answer = srw_answers cohort offers accept w ==>
  MEM (srg_pick answer) (srg_actions offers) /\ srw_legal (srw_answers cohort offers accept) w (srg_pick answer)
Proof
  strip_tac >> Cases_on ‘answer’ >> simp[srg_actions_def,srg_pick_def,MEM_MAP,MEM_GENLIST,srw_legal_def] >>
  ‘MEM h (srw_answers cohort offers accept w)’ by metis_tac[MEM] >>
  fs[srw_rank_exact] >> metis_tac[]
QED

Definition srg_answers_def:
  srg_answers cohort offers policy =
    srw_answers cohort offers (λworld old r. srw_eval world (policy old r))
End
Theorem srg_projected_ranks:
  srg_answers cohort offers policy (srg_patch (srg_keys cohort offers policy) base world) =
  srg_answers cohort offers policy world
Proof
  simp[srg_answers_def] >> irule srw_same_support_same_ranks >>
  qexists_tac ‘srg_keys cohort offers policy’ >> simp[srg_patch_def,srg_key_exact] >> metis_tac[]
QED

Theorem srg_scan_wins:
  let keys = srg_keys cohort offers policy; answers = srg_answers cohort offers policy in
  srs_wins (LENGTH keys) (λa w. w a) (srw_legal answers) keys (srg_actions offers)
    worlds (srg_scan keys base answers)
Proof
  simp[LET_THM,srs_wins_def,srg_scan_run,srg_projected_ranks] >>
  metis_tac[srg_pick_laws,srg_answers_def]
QED

Definition srg_best_def:
  srg_best cohort offers policy prior history =
    let keys = srg_keys cohort offers policy;
        worlds = srw_cut history (srw_worlds keys prior)
    in srs_best (λa w. w a) (srw_legal (srg_answers cohort offers policy))
                keys (srg_actions offers) worlds
End

Triviality srg_winner_bound:
  srs_wins n read legal keys acts ws tree ==>
  ?d t. srs_best read legal keys acts ws = SOME (d,t) /\ d <= n
Proof
  strip_tac >> Cases_on ‘srs_best read legal keys acts ws’
  >- gvs[srs_best_none] >>
  Cases_on ‘x’ >> imp_res_tac srs_best_sound >> metis_tac[]
QED

Theorem srg_best_total:
  ?d t. srg_best cohort offers policy prior history = SOME (d,t) /\
        d <= LENGTH (srg_keys cohort offers policy)
Proof
  simp[srg_best_def,LET_THM] >>
  irule srg_winner_bound >> metis_tac[SIMP_RULE (srw_ss()) [LET_THM] srg_scan_wins]
QED

(* Compare against every strategy that may ask the same authorized facts.
   Refusal is a legal terminal answer exactly in worlds with no shared rank. *)
Theorem srg_best_optimal:
  srg_best cohort offers policy prior history = SOME (d,t) ==>
  let keys = srg_keys cohort offers policy;
      worlds = srw_cut history (srw_worlds keys prior);
      wins = λn tree. srs_wins n (λa w. w a) (srw_legal (srg_answers cohort offers policy))
                               keys (srg_actions offers) worlds tree
  in wins d t /\ !n other. wins n other ==> d <= n
Proof simp[srg_best_def,LET_THM] >> metis_tac[srs_best_sound]
QED

Triviality srg_run_projects:
  !d t. srs_run d (λa v. v a) keys w t =
        srs_run d (λa v. v a) keys (srg_patch keys prior w) t
Proof Induct >> Cases >> simp[srs_run_def,srg_patch_def] >> rw[]
QED

(* A real environment can differ from the enumerator's default at every
   unmentioned address. Provided its paid observations satisfy this cut,
   it executes the same winning strategy and gets the same admissible rank. *)
Theorem srg_live_answer:
  srg_best cohort offers policy prior history = SOME (d,t) /\
  (!a b. MEM (a,b) history ==> MEM a (srg_keys cohort offers policy) /\ world a = b) ==>
  ?move. srs_run d (λa v. v a) (srg_keys cohort offers policy) world t = SOME move /\
         srw_legal (srg_answers cohort offers policy) world move
Proof
  strip_tac >> qabbrev_tac ‘keys = srg_keys cohort offers policy’ >>
  ‘MEM (srg_patch keys prior world) (srw_cut history (srw_worlds keys prior))’
    by (simp[srw_cut_worlds,srg_patch_def] >> metis_tac[]) >>
  drule srg_best_optimal >> simp[LET_THM,srs_wins_def] >> strip_tac >>
  ‘?move. srs_run d (λa v. v a) keys (srg_patch keys prior world) t = SOME move /\
          srw_legal (srg_answers cohort offers policy) (srg_patch keys prior world) move’
    by metis_tac[] >>
  qexists_tac ‘move’ >> conj_tac >- metis_tac[srg_run_projects] >>
  Cases_on ‘move’ >> gvs[srw_legal_def,Abbr‘keys’,srg_projected_ranks]
QED

(* Minimax over finite representatives is exactly minimax over all live
   valuations satisfying the paid history, even outside the surveyed support. *)
Theorem srg_live_winning_iff:
  (!a b. MEM (a,b) history ==> MEM a (srg_keys cohort offers policy)) ==>
  let keys = srg_keys cohort offers policy; ans = srg_answers cohort offers policy in
  (srs_wins n (λa v. v a) (srw_legal ans) keys (srg_actions offers)
     (srw_cut history (srw_worlds keys prior)) tree <=>
   !w. (!a b. MEM (a,b) history ==> w a = b) ==>
     ?move. srs_run n (λa v. v a) keys w tree = SOME move /\
            MEM move (srg_actions offers) /\ srw_legal ans w move)
Proof
  strip_tac >> simp[LET_THM,srs_wins_def] >> eq_tac
  >- (rpt strip_tac >> qabbrev_tac ‘keys = srg_keys cohort offers policy’ >>
      ‘MEM (srg_patch keys prior w) (srw_cut history (srw_worlds keys prior))’
        by (simp[srw_cut_worlds,srg_patch_def] >> metis_tac[]) >>
      qpat_x_assum ‘!v. MEM v _ ==> _’ (qspec_then ‘srg_patch keys prior w’ mp_tac) >>
      simp[] >> disch_then (qx_choose_then ‘found’ strip_assume_tac) >>
      qexists_tac ‘found’ >> simp[] >> conj_tac
      >- metis_tac[srg_run_projects] >>
      Cases_on ‘found’ >> gvs[srw_legal_def,Abbr‘keys’,srg_projected_ranks]) >>
  simp[srw_cut_worlds] >> metis_tac[]
QED

Triviality srg_candle_member:
  cohort <> [] ==>
  (common_decision scope scope (src_rows name (λold r. srw_eval world (policy old r)) cohort offers) rank = 0 <=>
   MEM rank (srg_answers cohort offers policy world))
Proof simp[src_decision,srg_answers_def,srw_rank_exact,oEL_EQ_EL]
QED

Theorem srg_live_candle_or_refusal:
  cohort <> [] /\ srg_best cohort offers policy prior history = SOME (d,t) /\
  (!a b. MEM (a,b) history ==> MEM a (srg_keys cohort offers policy) /\ world a = b) ==>
  let result = srs_run d (λa v. v a) (srg_keys cohort offers policy) world t;
      cases = src_rows name (λold r. srw_eval world (policy old r)) cohort offers
  in (?rank. result = SOME (SOME rank) /\ common_decision scope scope cases rank = 0) \/
     (result = SOME NONE /\ !rank. common_decision scope scope cases rank <> 0)
Proof
  strip_tac >> drule_all srg_live_answer >> strip_tac >>
  Cases_on ‘move’ >> gvs[LET_THM,srg_candle_member,srw_legal_def]
QED

(* The final rank invokes the actual compiled, scoped admission at each
   old row in the same world. Taking the None answer certifies that no such
   rank exists in that world. *)
Definition srg_resident_def:
  srg_resident slot install old offer =
    case install old offer of (fixed,cells,ev,p) =>
       srf_policy slot fixed (so_depth p) cells ev p
End
Theorem srg_resident_vote:
  install old offer = (fixed,cells,ev,p) ==>
  (srw_eval w (srg_resident slot install old offer) <=>
   srf_member slot fixed (so_depth p) cells ev p w)
Proof simp[srg_resident_def,srf_program_correct]
QED

(* This source asks 7 and computes its second address. A true shared claim
   for its only route requires both 7 and 8. Before any payment, two reads
   are necessary in the worst case. A checked false 7 closes immediately. *)
Theorem srg_computed_cost:
  let admission = (λ(old:unit) (offer:unit). srf_policy 12 (K NONE) (so_depth srf_computed) [] [] srf_computed);
      plan = srg_best [()] [()] admission (K F)
  in OPTION_MAP FST (plan []) = SOME 2 /\ OPTION_MAP FST (plan [(7,F)]) = SOME 0 /\
     OPTION_MAP FST (plan [(7,T)]) = SOME 1
Proof EVAL_TAC
QED

val _ = List.app (fn (name,th) => if null (hyp th) then () else raise Fail name)
  (DB.thms "sectionRouteGroundPlan");
