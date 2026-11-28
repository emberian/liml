Theory dynamicPolicyPlay
Ancestors uniformStrategyGame dynamicGame residentDynamics list combin

(* Histories are newest first. Only resident decisions belong to the
   support. An opponent may choose either successor, while the resident
   follows its actual action at the current observation. *)
Definition dpp_reach_def:
  dpp_reach a (GStop p) hist h = F /\
  dpp_reach a (GResident l r) hist h =
    (h = hist \/ if a hist then dpp_reach a r (T::hist) h
                           else dpp_reach a l (F::hist) h) /\
  dpp_reach a (GOpponent l r) hist h =
    (dpp_reach a l (F::hist) h \/ dpp_reach a r (T::hist) h)
End

Theorem dpp_play_transfer:
  !game hist. (!h. dpp_reach (p o v) game hist h ==> p (v h) = q (u h)) ==>
    !enemy tr w r.
      (dg_play v p enemy H game hist env s tr w r <=>
       dg_play u q enemy H game hist env s tr w r)
Proof
  Induct
  >- simp[dpp_reach_def,dg_play_def]
  >- (rpt gen_tac >> Cases_on `p (v hist)` >>
      simp[dpp_reach_def,dg_play_def,o_DEF] >> strip_tac >>
      `p (v hist) = q (u hist)` by metis_tac[] >> gvs[] >> metis_tac[]) >>
  rpt gen_tac >> simp[dpp_reach_def] >> strip_tac >> rpt gen_tac >>
  Cases_on `enemy hist` >> simp[dg_play_def] >> metis_tac[]
QED

(* At any leaf there is a run, including a denial or fault. Consequently a
   difference in a resident's Arm tag is visible even if neither branch
   returns a successful value. *)
Theorem dpp_run_total:
  ?tr w r. ugs_run v p H g hist env s tr w r
Proof metis_tac[dg_fixed_play_total,ugs_forget_enemy]
QED

Theorem dpp_resident_agrees:
  (!tr w r. ugs_run v p H (GResident a b) hist env s tr w r ==>
            ugs_run u q H (GResident a b) hist env s tr w r) ==>
  p (v hist) = q (u hist)
Proof
  strip_tac >> Cases_on `p (v hist)` >> Cases_on `q (u hist)` >> gvs[] >>
  gvs[ugs_run_def] >> metis_tac[dpp_run_total,CONS_11,dmark_11,DECIDE``T <> F``]
QED

Definition dpp_includes_def:
  dpp_includes v p u q H game hist env s <=>
    !tr w r. ugs_run v p H game hist env s tr w r ==>
             ugs_run u q H game hist env s tr w r
End

Theorem dpp_includes_resident:
  dpp_includes v p u q H (GResident l r) hist env s ==>
  p (v hist) = q (u hist) /\
  (if p (v hist) then dpp_includes v p u q H r (T::hist) env s
                 else dpp_includes v p u q H l (F::hist) env s)
Proof
  PURE_REWRITE_TAC[dpp_includes_def] >> strip_tac >>
  `p (v hist) = q (u hist)` by metis_tac[dpp_resident_agrees] >>
  Cases_on `p (v hist)` >> gvs[] >> rpt gen_tac
  >- (first_x_assum (qspecl_then [`Arm T::tr`,`w`,`r'`] mp_tac) >> simp[ugs_run_def])
  >> first_x_assum (qspecl_then [`Arm F::tr`,`w`,`r'`] mp_tac) >> simp[ugs_run_def]
QED

Theorem dpp_includes_opponent:
  dpp_includes v p u q H (GOpponent l r) hist env s ==>
  dpp_includes v p u q H l (F::hist) env s /\
  dpp_includes v p u q H r (T::hist) env s
Proof
  PURE_REWRITE_TAC[dpp_includes_def] >> strip_tac >> conj_tac >> rpt gen_tac
  >- (first_x_assum (qspecl_then [`Arm F::tr`,`w`,`r'`] mp_tac) >> simp[ugs_run_def])
  >> first_x_assum (qspecl_then [`Arm T::tr`,`w`,`r'`] mp_tac) >> simp[ugs_run_def]
QED

Theorem dpp_run_reflects:
  !game hist. dpp_includes v p u q H game hist env s ==>
    !h. dpp_reach (p o v) game hist h ==> p (v h) = q (u h)
Proof
  Induct
  >- simp[dpp_reach_def]
  >- (rpt gen_tac >> disch_then (strip_assume_tac o MATCH_MP dpp_includes_resident) >>
      Cases_on `p (v hist)` >> gvs[dpp_reach_def,o_DEF] >> metis_tac[]) >>
  rpt gen_tac >> disch_then (strip_assume_tac o MATCH_MP dpp_includes_opponent) >>
  simp[dpp_reach_def] >> metis_tac[]
QED

Theorem dpp_play_exact:
  (!h. dpp_reach (p o v) game hist h ==> p (v h) = q (u h)) <=>
  (!enemy tr w r. dg_play v p enemy H game hist env s tr w r <=>
                  dg_play u q enemy H game hist env s tr w r)
Proof
  eq_tac >- metis_tac[dpp_play_transfer] >> strip_tac >>
  `dpp_includes v p u q H game hist env s` by
      (rw[dpp_includes_def] >> metis_tac[ugs_realize_enemy,ugs_forget_enemy]) >>
  metis_tac[dpp_run_reflects]
QED
