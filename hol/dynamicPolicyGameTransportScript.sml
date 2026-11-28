Theory dynamicPolicyGameTransport
Ancestors dynamicPolicyPlay dynamicPolicyRefoliation dynamicGame
  uniformStrategyGame scopedInteractionDescent list combin

(* This domain depends on the old policy. A resident fixes its own moves,
   while its opponent can take either arm. Choices on the unvisited
   resident arms need not be recovered by a receiving implementation. *)
Definition dpg_consistent_def:
  dpg_consistent old p fresh g hist <=>
    sid_descends (dpp_reach (p o old) g hist) fresh (p o old)
End

Theorem dpg_replay_exact:
  (?q. !enemy tr w r. dg_play old p enemy H g hist env s tr w r <=>
                      dg_play fresh q enemy H g hist env s tr w r) <=>
  dpg_consistent old p fresh g hist
Proof
  PURE_REWRITE_TAC[GSYM dpp_play_exact,dpg_consistent_def,sid_factor,o_THM] >>
  metis_tac[]
QED

(* Full action tags and leaf totality make a one-sided inclusion already
   sufficient. This uses the same resident game, world and effect handler
   on both sides. Only the reading and strategy may change. *)
Theorem dpg_inclusion_replay:
  dpp_includes fresh q old p H g hist env s <=>
  !enemy tr w r. dg_play old p enemy H g hist env s tr w r <=>
                 dg_play fresh q enemy H g hist env s tr w r
Proof
  eq_tac >> strip_tac
  >- (drule dpp_run_reflects >> metis_tac[dpp_play_transfer]) >>
  simp[dpp_includes_def] >> metis_tac[ugs_realize_enemy,ugs_forget_enemy]
QED

(* An old strategy's own attainable outcomes constitute a legal payoff.
   A fresh winner for that particular payoff can only replay the old
   complete plays. This supplies necessity even for policies that share
   their coarse return values with a different policy. *)
Theorem dpg_source_payoff:
  dg_win old H g hist env s (ugs_run old p H g hist env s)
Proof
  rw[dg_win_def] >> qexists_tac `p` >> metis_tac[ugs_forget_enemy]
QED

Theorem dpg_payoff_replay:
  dg_win fresh H g hist env s (ugs_run old p H g hist env s) <=>
  dpg_consistent old p fresh g hist
Proof
  PURE_REWRITE_TAC[dg_win_def,ugs_all_enemies,GSYM dpp_includes_def,
             dpg_inclusion_replay,dpg_replay_exact] >> simp[]
QED

Theorem dpg_preserves_every_win:
  (!pay. dg_win old H g hist env s pay ==> dg_win fresh H g hist env s pay) <=>
  !p. dpg_consistent old p fresh g hist
Proof
  eq_tac >- metis_tac[dpg_source_payoff,dpg_payoff_replay] >>
  strip_tac >> gen_tac >> rw[dg_win_def] >>
  `?q. !enemy tr w r. dg_play old policy enemy H g hist env s tr w r <=>
                      dg_play fresh q enemy H g hist env s tr w r`
    by metis_tac[dpg_replay_exact] >>
  qexists_tac `q` >> metis_tac[]
QED

Theorem dpg_two_point_loss:
  ~(dg_win fresh H g hist env s (ugs_run old p H g hist env s)) <=>
  ?h k. dpp_reach (p o old) g hist h /\ dpp_reach (p o old) g hist k /\
        fresh h = fresh k /\ p (old h) <> p (old k)
Proof simp[dpg_payoff_replay,dpg_consistent_def,sid_descends_def,CONJ_ASSOC]
QED

(* For a chosen pairing of old/new histories, a compatible replacement
   reproduces the game whenever that pairing also covers each actual
   resident decision on the same replay. The other links may record
   archived or otherwise independently pinned actions. *)
Theorem dpg_linked_play:
  dpr_keeps link old fresh p q /\
  (!h. dpp_reach (p o old) g hist h ==> link h h) ==>
  !enemy tr w r. dg_play old p enemy H g hist env s tr w r <=>
                 dg_play fresh q enemy H g hist env s tr w r
Proof
  strip_tac >> irule dpp_play_transfer >> fs[dpr_keeps_def] >> metis_tac[]
QED
