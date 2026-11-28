Theory replyExperimentGame
Ancestors replyExperimentRound replyAdaptiveCuts replyAdaptive replyProtocolObservation
  list pred_set option pair combin

Theorem rex_same_cut_set:
  set fs = set gs ==> rac_same (rex_view d) (xs,fs) (rex_view d) (xs,gs)
Proof
  strip_tac >>
  irule (BETA_RULE (Q.INST
    [`R` |-> `λl r. FST l = FST r /\ set (SND l) = set (SND r)`] rac_coinduction)) >>
  simp[] >> rpt gen_tac >> PairCases_on `l` >> PairCases_on `r` >> simp[] >> strip_tac >> gvs[] >>
  `rex_view d (l0,l1) = rex_view d (l0,r1)`
    by (simp[rex_view_def] >> metis_tac[rac_at_ext]) >>
  simp[] >> Cases >> simp[rpa_next_def] >> Cases_on `rex_view d (l0,r1)` >> simp[] >>
  Cases_on `r` >> simp[] >>
  `rpa_admits l1 o' n = rpa_admits r1 o' n` by
    (Cases_on `o'` >> simp[] >> PairCases_on `x` >> fs[EXTENSION]) >>
  rw[] >> simp[]
QED

Theorem rex_rac_stable:
  rex_stable (λl r. rac_same (rex_view d) l (rex_view e) r)
Proof
  pure_rewrite_tac[rex_stable_def] >> BETA_TAC >> rpt strip_tac >>
  `rac_same (rex_view d) (xs,gift ++ fs) (rex_view e) (ys,gift ++ gs)` by metis_tac[rac_shared_gift] >>
  `rac_same (rex_view d) (xs,fs') (rex_view d) (xs,gift ++ fs) /\
   rac_same (rex_view e) (ys,gs') (rex_view e) (ys,gift ++ gs)` by metis_tac[rex_same_cut_set] >>
  fs[rac_same_def]
QED

(* Exactly one paid child per candidate answer. Gifts can still depend on
   either entire observed transcript. A unilateral send refusal is itself
   an observation, prior to the experiment which funds both participants. *)
Theorem rex_round_exact:
  rac_same (rex_view d) (xs,fs) (rex_view e) (ys,gs) <=>
  rex_res d xs fs = rex_res e ys gs /\
  !addr need x. rex_open d xs fs = SOME(addr,need) ==>
    (rpa_admits (need ++ fs) addr x <=> rpa_admits (need ++ gs) addr x) /\
    rac_same (rex_view d) (xs ++ [x],rex_fund addr x need fs gs ++ fs)
             (rex_view e) (ys ++ [x],rex_fund addr x need fs gs ++ gs)
Proof
  CONV_TAC (LAND_CONV (REWR_CONV rac_round_exact)) >>
  mp_tac (Q.INST [`allowed` |-> `K T`,`child` |-> `λl r. rac_same (rex_view d) l (rex_view e) r`] rex_round_reduce) >>
  simp[rex_rac_stable,rex_round_def,rac_round_def]
QED

Theorem rex_pin_source:
  rex_view (λxs. rpo_describe G env p (past ++ xs)) = rpa_pin G env p past
Proof simp[FUN_EQ_THM,FORALL_PROD,rex_view_def,rpa_pin_def]
QED
