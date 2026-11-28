Theory dynamicPolicyWorlds
Ancestors dynamicPolicyPlay dynamicPolicyGameTransport dynamicGame
          uniformStrategyGame scopedInteractionDescent list pair combin

(* The eligible invocations share one policy. Each invocation retains its own
   game, initial history, handler, environment and state on both replays. *)
Definition dpw_replay_def:
  dpw_replay live old p fresh q H game hist env s <=>
    !i. live i ==> !enemy tr w r.
      (dg_play (old i) p enemy (H i) (game i) (hist i) (env i) (s i) tr w r <=>
       dg_play (fresh i) q enemy (H i) (game i) (hist i) (env i) (s i) tr w r)
End

Definition dpw_reachable_def:
  dpw_reachable live old p game hist i h <=>
    live i /\ dpp_reach (p o old i) (game i) (hist i) h
End

Theorem dpw_fixed_replay:
  dpw_replay live old p fresh q H game hist env s <=>
  !i h. dpw_reachable live old p game hist i h ==> q (fresh i h) = p (old i h)
Proof
  PURE_REWRITE_TAC[dpw_replay_def,GSYM dpp_play_exact,dpw_reachable_def] >>
  metis_tac[]
QED

(* An ambiguity can arise between two different vats or worlds even when
   neither sees an ambiguity among its own reachable resident decisions. *)
Theorem dpw_shared_policy_exact:
  (?q. dpw_replay live old p fresh q H game hist env s) <=>
  !i h j k. dpw_reachable live old p game hist i h /\
            dpw_reachable live old p game hist j k /\ fresh i h = fresh j k ==>
            p (old i h) = p (old j k)
Proof
  PURE_REWRITE_TAC[dpw_fixed_replay] >> eq_tac
  >- (strip_tac >> metis_tac[]) >>
  strip_tac >> qexists_tac `λv. ?j k.
    dpw_reachable live old p game hist j k /\ fresh j k = v /\ p (old j k)` >>
  simp[] >> metis_tac[]
QED

(* A payoff can inspect the invocation, every Arm, the final world and the
   outcome. The receiving policy is chosen once for the entire family. *)
Definition dpw_wins_def:
  dpw_wins live view p H game hist env s pay <=>
    !i. live i ==> !enemy tr w r.
      dg_play (view i) p enemy (H i) (game i) (hist i) (env i) (s i) tr w r ==>
      pay i tr w r
End

Theorem dpw_replay_payoffs:
  dpw_replay live old p fresh q H game hist env s <=>
  !pay. dpw_wins live old p H game hist env s pay ==>
        dpw_wins live fresh q H game hist env s pay
Proof
  eq_tac >- (simp[dpw_replay_def,dpw_wins_def] >> metis_tac[]) >>
  strip_tac >>
  qabbrev_tac `attained = λi. ugs_run (old i) p (H i) (game i) (hist i) (env i) (s i)` >>
  `dpw_wins live old p H game hist env s attained` by
    (simp[dpw_wins_def,Abbr`attained`] >> metis_tac[ugs_forget_enemy]) >>
  `dpw_wins live fresh q H game hist env s attained` by metis_tac[] >>
  PURE_REWRITE_TAC[dpw_replay_def,GSYM dpg_inclusion_replay,dpp_includes_def] >>
  fs[dpw_wins_def,Abbr`attained`] >> metis_tac[ugs_realize_enemy]
QED

(* Two starting worlds reveal a private bit to the old policy. The new view
   erases it. Both arms immediately return seven, so only the action trace
   distinguishes what the resident actually did. *)
Theorem dpw_each_world_can_replay:
  !i:bool. ?q. !enemy tr w r.
    (dg_play (K i) I enemy H (GResident dg_leaf dg_leaf) [] env s tr w r <=>
     dg_play (K ()) q enemy H (GResident dg_leaf dg_leaf) [] env s tr w r)
Proof
  gen_tac >> qexists_tac `K i` >>
  PURE_REWRITE_TAC[GSYM dpp_play_exact] >> simp[]
QED

Theorem dpw_no_shared_replay:
  ~?q. dpw_replay (K T) (λi:bool. K i) I (λi:bool. K ()) q
            H (K (GResident dg_leaf dg_leaf)) (K []) env s
Proof
  PURE_REWRITE_TAC[dpw_shared_policy_exact] >> simp[dpw_reachable_def,dpp_reach_def,dg_leaf_def] >>
  metis_tac[DECIDE``T <> F``]
QED
