Theory dynamicPolicyCommitment
Ancestors dynamicPolicyPlay dynamicGame residentDynamics combin list

(* The resident makes two consecutive decisions. The fresh observation
   records the phase. At phase two its first decision has become hidden.
   Each of the four continuations is an arbitrary resident program. *)
Definition dcm_game_def:
  dcm_game leafprog =
    GResident (GResident (GStop (leafprog F F)) (GStop (leafprog F T)))
              (GResident (GStop (leafprog T F)) (GStop (leafprog T T)))
End

Definition dcm_phase_def:
  dcm_phase (h:bool list) <=> h <> []
End

Theorem dcm_reachable:
  dpp_reach a (dcm_game leafprog) [] h <=> h = [] \/ h = [a []]
Proof
  Cases_on `a []` >> simp[dcm_game_def,dpp_reach_def] >> metis_tac[]
QED

Theorem dcm_play_exact:
  (!enemy tr w r. dg_play I p enemy H (dcm_game leafprog) [] env s tr w r <=>
                  dg_play dcm_phase q enemy H (dcm_game leafprog) [] env s tr w r) <=>
  q F = p [] /\ q T = p [p []]
Proof
  pure_rewrite_tac[GSYM dpp_play_exact] >>
  simp[dcm_reachable,dcm_phase_def] >> eq_tac >> strip_tac
  >- (first_assum (qspec_then `[]` mp_tac) >>
      first_assum (qspec_then `[p []]` mp_tac) >> simp[] >> metis_tac[]) >>
  rpt strip_tac >> gvs[]
QED

(* Each policy can supply the child action before play begins. This
   translator may inspect the policy at the child its own root selects. *)
Theorem dcm_policy_transfer:
  !p. ?q. !H env s enemy tr w r.
    dg_play I p enemy H (dcm_game leafprog) [] env s tr w r <=>
    dg_play dcm_phase q enemy H (dcm_game leafprog) [] env s tr w r
Proof
  gen_tac >> qexists_tac `λphase. if phase then p [p []] else p []` >>
  simp[dcm_play_exact]
QED

Theorem dcm_no_union_readback:
  ~?back. !h. (?a. dpp_reach a (dcm_game leafprog) [] h) ==> back (dcm_phase h) = h
Proof
  strip_tac >>
  `dpp_reach (K F) (dcm_game leafprog) [] [F] /\ dpp_reach (K T) (dcm_game leafprog) [] [T]`
     by simp[dcm_reachable] >>
  `back (dcm_phase [F]) = [F] /\ back (dcm_phase [T]) = [T]` by metis_tac[] >>
  fs[dcm_phase_def]
QED

(* Even requiring a readback only to preserve actual traces for each
   client forces contradictory replies at the merged child observation. *)
Theorem dcm_no_common_client_readback:
  ~?back. !p enemy tr w r.
    dg_play I p enemy H (dcm_game leafprog) [] env s tr w r <=>
    dg_play dcm_phase (p o back) enemy H (dcm_game leafprog) [] env s tr w r
Proof
  strip_tac >> RULE_ASSUM_TAC (PURE_REWRITE_RULE[dcm_play_exact]) >>
  first_assum (qspec_then `λh. h = [F]` mp_tac) >>
  first_x_assum (qspec_then `λh. h <> [T]` mp_tac) >>
  simp[] >> rpt strip_tac >> gvs[]
QED
