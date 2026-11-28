Theory sectionRouteSourceFacts
Ancestors sectionRouteWorlds sectionRouteClaims scopedOperationProgram frontierReplay derivedQueryLexical
          list option arithmetic pair sum

(* The fact primitive carries Nat -> Bool; other typed operations (e.g. an
   old/new hop lookup) take their answer from this obligation/offer's fixed
   endpoints. A shared address may be computed by an earlier continuation. *)
Definition srf_fact_def:
  srf_fact alias (opid,A,B,arg) =
    if opid = alias /\ A = SONat /\ B = SOBool then SOME arg else NONE
End
Definition srf_db_def:
  srf_db inspect fixed world q =
    case inspect q of NONE => fixed q | SOME a => SOME (if world a then 1n else 0n)
End

(* Abstract execution constructs only the residual asks reached at each
   branch. A missing fixed answer parks exactly where the real query parks.
   A caller can grade success, explicit false, or a distinct stuck state
   by choosing the final observation on the scoped result. *)
Definition srf_expand_def:
  srf_expand step inspect fixed grade 0 s = SRWValue (grade s) /\
  srf_expand step inspect fixed grade (SUC fuel) s =
    case step s of INL v => SRWValue (grade s)
    | INR (q,next) =>
      case inspect q of
        SOME a => SRWInspect a (srf_expand step inspect fixed grade fuel (next 1))
                               (srf_expand step inspect fixed grade fuel (next 0))
      | NONE => case fixed q of NONE => SRWValue (grade s)
               | SOME bit => srf_expand step inspect fixed grade fuel (next bit)
End

Theorem srf_expand_exact:
  !fuel st. srw_eval world (srf_expand step inspect fixed grade fuel st) =
    grade (SND (af_walk step (srf_db inspect fixed world) fuel st))
Proof
  Induct >> simp[srf_expand_def,srw_eval_def,af_walk_def] >> gen_tac >>
  Cases_on ‘step st’ >> simp[srf_expand_def,srw_eval_def,af_walk_def,af_transition_def] >>
  PairCases_on ‘y’ >> simp[] >> Cases_on ‘inspect y0’ >>
  simp[srf_db_def,srw_eval_def,UNCURRY,LET_THM]
  >- (Cases_on ‘fixed y0’ >> simp[srw_eval_def,UNCURRY,LET_THM]) >>
  Cases_on ‘world x’ >> simp[UNCURRY,LET_THM]
QED

Definition srf_accept_def:
  srf_accept st <=> st = SOValue SOBool 1
End
Definition srf_policy_def:
  srf_policy slot fixed fuel cells rows p =
    srf_expand (dql_step so_terms) (srf_fact slot) fixed srf_accept fuel (so_run cells rows [] p)
End
Definition srf_member_def:
  srf_member slot fixed fuel cells rows p world <=>
    SND (af_walk (dql_step so_terms) (srf_db (srf_fact slot) fixed world) fuel
                 (so_run cells rows [] p)) = SOValue SOBool 1
End
Theorem srf_program_correct:
  srw_eval world (srf_policy slot fixed fuel cells rows p) =
  srf_member slot fixed fuel cells rows p world
Proof simp[srf_policy_def,srf_member_def,srf_expand_exact,srf_accept_def]
QED

(* At most one step per source perform. A finite budget from the syntax
   suffices even when a conditional or a computed fact address changes the
   continuation, and extending that budget preserves the entire read tape. *)
Definition srf_budget_def:
  srf_budget SOFault = 0 /\ srf_budget (SOValue A n) = 0 /\
  srf_budget (SORequest slot A B arg cells rows tail) = SUC (so_depth tail)
End
Triviality srf_request_tail:
  !p cells rows slot A B arg saved ev tail.
    so_run cells rows [] p = SORequest slot A B arg saved ev tail ==> so_depth tail < so_depth p
Proof
  Induct >> simp[so_run_def,so_run_with_def,so_depth_def] >> rpt gen_tac >>
  BasicProvers.every_case_tac >> gvs[] >> strip_tac >> fs[so_run_def] >> res_tac >> decide_tac
QED
Theorem srf_source_budget:
  srf_budget (so_run cells rows [] p) <= so_depth p
Proof
  Cases_on ‘so_run cells rows [] p’ >> simp[srf_budget_def] >>
  imp_res_tac srf_request_tail >> decide_tac
QED

Triviality srf_transition_decreases:
  af_transition (dql_step so_terms) db st = SOME (e,next) ==> srf_budget next < srf_budget st
Proof
  Cases_on ‘st’ >> simp[dql_step_def,af_transition_def,srf_budget_def] >>
  Cases_on ‘EVERY (λr. LENGTH r = 8) l0’ >> simp[] >>
  BasicProvers.every_case_tac >> gvs[srf_budget_def,GSYM so_run_def] >>
  metis_tac[srf_source_budget,so_capture_depth,LESS_EQ_IFF_LESS_SUC]
QED

Theorem srf_saturates:
  !fuel st extra. srf_budget st <= fuel ==>
    af_walk (dql_step so_terms) db (fuel + extra) st = af_walk (dql_step so_terms) db fuel st
Proof
  Induct
  >- (rpt strip_tac >> Cases_on ‘extra’ >> simp[af_walk_def] >>
      Cases_on ‘af_transition (dql_step so_terms) db st’ >> simp[] >>
      Cases_on ‘x’ >> imp_res_tac srf_transition_decreases >> fs[]) >>
  rpt strip_tac >> simp[ADD_CLAUSES,af_walk_def] >>
  Cases_on ‘af_transition (dql_step so_terms) db st’ >> simp[] >>
  Cases_on ‘x’ >> simp[] >> imp_res_tac srf_transition_decreases >>
  ‘srf_budget r <= fuel’ by decide_tac >>
  qpat_x_assum ‘!st extra. _’ (qspecl_then [‘r’,‘extra’] mp_tac) >>
  simp[ADD_COMM]
QED

Theorem srf_source_complete:
  af_walk (dql_step so_terms) db (so_depth p + extra) (so_run cells rows [] p) =
  af_walk (dql_step so_terms) db (so_depth p) (so_run cells rows [] p)
Proof metis_tac[srf_source_budget,srf_saturates]
QED

(* An authored source computes its second fact address from its first
   reply. On the false branch it asks the first address again. Independent
   answers to these two inspections would allow an extra successful run. *)
Definition srf_computed_def:
  srf_computed =
    SOPerform 12 SONat SOBool (SOExpr 0 [SOLit 7])
      (SOPerform 12 SONat SOBool
        (SOExpr 0 [SOIf (SOCell 0) (SOLit 8) (SOLit 7)])
        (SOReturn SOBool (SOExpr 0 [SOCell 1])))
End
Theorem srf_computed_asks:
  srf_policy 12 (K NONE) (so_depth srf_computed) [] [] srf_computed =
    SRWInspect 7 (SRWInspect 8 (SRWValue T) (SRWValue F))
                 (SRWInspect 7 (SRWValue T) (SRWValue F))
Proof EVAL_TAC
QED
Theorem srf_computed_acceptance:
  srf_member 12 (K NONE) (so_depth srf_computed) [] [] srf_computed world <=>
  world 7 /\ world 8
Proof rewrite_tac[GSYM srf_program_correct,srf_computed_asks,srw_eval_def] >> rw[]
QED

val _ = List.app (fn (name,th) => if null (hyp th) then () else raise Fail name)
  (DB.thms "sectionRouteSourceFacts");
