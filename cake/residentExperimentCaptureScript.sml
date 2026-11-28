Theory residentExperimentCapture
Ancestors residentExperimentWire residentExperimentWords residentExperiment replyAdaptive
          replyExperimentMachine list rich_list arithmetic pred_set

Theorem rew_progress:
  !rows old st seen n bank finalSt err.
    reo_run view rows old st = (seen,n,bank,finalSt,err) /\ rew_bank old ==>
    n <= LENGTH rows /\ rew_bank bank
Proof
  Induct >> simp[reo_run_def,LET_THM] >> rpt gen_tac >>
  BasicProvers.TOP_CASE_TAC >- (simp[] >> rpt strip_tac >> gvs[]) >> simp[] >>
  BasicProvers.TOP_CASE_TAC >- (simp[] >> rpt strip_tac >> gvs[]) >> simp[] >>
  Cases_on `reo_run view rows (reo_regs (view st)) x'` >> PairCases_on `r` >>
  simp[] >> rpt strip_tac >> gvs[] >>
  qpat_x_assum `!old st seen n bank finalSt err. _`
    (qspecl_then [`reo_regs (view st)`,`x'`,`q`,`r0`,`(r1,r2,r3,r4)`,`(r5,r6)`,`err`] mp_tac) >>
  simp[rew_screen_bank]
QED

Theorem rew_capture_reopens:
  rew_restore cap = SOME(rows,pc,old) /\
  reo_run view (TAKE fuel (DROP pc rows)) old st = (seen,n,bank,finalSt,err) ==>
  rew_restore (rew_save rows (pc+n) bank) = SOME(rows,pc+n,bank)
Proof
  strip_tac >>
  `rew_restore (rew_save rows pc old) = SOME(rows,pc,old)` by metis_tac[rew_restore_canonical] >>
  pop_assum mp_tac >> rewrite_tac[rew_restore_save] >>
  COND_CASES_TAC >> simp[] >> fs[] >>
  `n <= LENGTH (TAKE fuel (DROP pc rows)) /\ rew_bank bank` by metis_tac[rew_progress] >>
  simp[rew_restore_save] >> fs[LENGTH_TAKE_EQ] >> decide_tac
QED

(* A failed register read has no corresponding policy action. Every trace,
   including a register fault, is exactly the play of its completed prefix. *)
Theorem rew_prefix_play:
  !rows st hist seen n bank finish err.
    reo_run view rows (reo_old init hist) st = (seen,n,bank,finish,err) ==>
    seen = rpa_play view st hist (MAP (reo_policy init) (TAKE n rows))
Proof
  Induct >> simp[reo_run_def,rpa_play_def] >> rpt gen_tac >> simp[LET_THM] >>
  BasicProvers.TOP_CASE_TAC >- (simp[] >> rw[] >> simp[rpa_play_def]) >> simp[] >>
  BasicProvers.TOP_CASE_TAC >- (simp[] >> rw[] >> simp[rpa_play_def]) >> simp[] >>
  Cases_on `reo_run view rows (reo_regs (view st)) x'` >> PairCases_on `r` >>
  simp[] >> rpt strip_tac >> gvs[rpa_play_def,reo_policy_def,LET_THM] >>
  metis_tac[reo_old_def]
QED

Theorem rew_machine_prefix:
  reo_run (rew_view r frame) rows (reo_old init hist) (xs,fs) = (seen,n,bank,finish,err) /\
  rem_read frame fs = SOME(G,env,p,past,r) ==>
  rem_play r frame (xs,fs) hist (MAP (reo_policy init) (TAKE n rows)) seen
Proof
  strip_tac >>
  `!ys gift. rew_view r frame (ys,gift ++ fs) = rpa_pin G env p past (ys,gift ++ fs)` by
    (rpt gen_tac >> irule rew_funded_view >> fs[rem_read_exact,SUBSET_DEF] >> metis_tac[MEM_APPEND]) >>
  `rpa_same (rew_view r frame) (rpa_pin G env p past) (xs,fs)`
    by metis_tac[rpa_growing_congruence,APPEND] >>
  metis_tac[rew_prefix_play,rpa_strategies,rem_read_play]
QED
