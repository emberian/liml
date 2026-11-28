Theory replyExperimentPolicy
Ancestors replyAdaptiveCuts replyAdaptive list arithmetic combin

(* A dialect restricts only the numerical values an experiment can send.
   Donations may contain arbitrary triples and a failed send still costs one. *)
Definition res_allowed_def[simp]:
  res_allowed alphabet (RPADonate gift) = T /\
  res_allowed alphabet (RPASend x) = MEM x alphabet
End

Definition res_agree_def:
  res_agree alphabet budget v l w r <=>
    !ms. EVERY (res_allowed alphabet) ms /\ rpa_sends ms <= budget ==>
      rpa_trace v l ms = rpa_trace w r ms
End

Theorem res_sends_append[simp]:
  !ms ns. rpa_sends (ms ++ ns) = rpa_sends ms + rpa_sends ns
Proof Induct >> simp[] >> Cases >> simp[]
QED

Theorem res_budget_mono:
  small <= big /\ res_agree alphabet big v l w r ==> res_agree alphabet small v l w r
Proof simp[res_agree_def] >> metis_tac[LESS_EQ_TRANS]
QED

Triviality res_trace_nonempty[simp]:
  rpa_trace v l ms <> []
Proof Cases_on `ms` >> simp[rpa_trace_def]
QED

(* Use the left policy's realized script on both sides. If both traces
   agree, they encountered exactly the same screens, made the same
   choices from those screens, and stopped at the same point. *)
Theorem res_realized_path:
  !plan l r hist.
    let ms = rpa_choices v l hist plan in
      rpa_trace v l ms = rpa_trace w r ms ==>
        rpa_play v l hist plan = rpa_play w r hist plan /\
        rpa_choices v l hist plan = rpa_choices w r hist plan
Proof
  Induct >> simp[rpa_choices_def,rpa_trace_def,rpa_play_def,LET_THM] >>
  rpt gen_tac >> strip_tac >> gvs[] >>
  Cases_on `rpa_next l (w r) (h (w r::hist))` >>
  Cases_on `rpa_next r (w r) (h (w r::hist))` >> gvs[] >> metis_tac[]
QED

Theorem res_fixed_policy:
  !ms l hist. rpa_play v l hist (MAP K ms) = rpa_trace v l ms
Proof
  Induct >> simp[rpa_trace_def,rpa_play_def,LET_THM] >> rpt gen_tac >>
  Cases_on `rpa_next l (v l) h` >> simp[]
QED

Theorem res_fixed_prefix:
  !ms l hist. ?rest. ms = rpa_choices v l hist (MAP K ms) ++ rest
Proof
  Induct >> simp[rpa_choices_def,LET_THM] >> rpt gen_tac >>
  Cases_on `rpa_next l (v l) h` >> simp[]
QED

Theorem res_agree_policies:
  res_agree alphabet budget v l w r <=>
  !plan hist. EVERY (res_allowed alphabet) (rpa_choices v l hist plan) /\
              rpa_sends (rpa_choices v l hist plan) <= budget ==>
              rpa_play v l hist plan = rpa_play w r hist plan
Proof
  rewrite_tac[res_agree_def] >> eq_tac
  >- metis_tac[SIMP_RULE (srw_ss()) [LET_THM] res_realized_path] >>
  rpt strip_tac >> first_x_assum (qspecl_then [`MAP K ms`,`[]`] mp_tac) >>
  simp[res_fixed_policy] >> disch_then irule >>
  mp_tac (Q.SPECL [`ms`,`l`,`[]`] (Q.INST [`v` |-> `v`] res_fixed_prefix)) >>
  strip_tac >> metis_tac[EVERY_APPEND,res_sends_append,LESS_EQ_ADD,LESS_EQ_TRANS]
QED

Triviality res_policy_allowed:
  !plan l hist. EVERY (λf. !seen. res_allowed alphabet (f seen)) plan ==>
    EVERY (res_allowed alphabet) (rpa_choices v l hist plan)
Proof
  Induct >> simp[rpa_choices_def,LET_THM] >> rpt strip_tac >>
  Cases_on `rpa_next l (v l) (h (v l::hist))` >> simp[]
QED

Theorem res_all_policies:
  (!budget. res_agree alphabet budget v l w r) <=>
  !plan hist. EVERY (λf. !seen. res_allowed alphabet (f seen)) plan ==>
    rpa_play v l hist plan = rpa_play w r hist plan
Proof
  eq_tac >- metis_tac[res_agree_policies,res_policy_allowed,LESS_EQ_REFL] >>
  rw[res_agree_def] >> first_x_assum (qspecl_then [`MAP K ms`,`[]`] mp_tac) >>
  simp[EVERY_MAP,combinTheory.o_DEF,res_fixed_policy,ETA_THM] >> fs[EVERY_MEM]
QED

Theorem res_agree_head:
  res_agree alphabet n v l w r ==> v l = w r
Proof simp[res_agree_def] >> disch_then (qspec_then `[]` mp_tac) >> simp[rpa_trace_def]
QED

Theorem res_agree_donate:
  res_agree alphabet n v (xs,fs) w (ys,gs) ==>
  res_agree alphabet n v (xs,gift ++ fs) w (ys,gift ++ gs)
Proof
  rw[res_agree_def] >> first_x_assum (qspec_then `RPADonate gift::ms` mp_tac) >>
  simp[rpa_trace_def,rpa_next_def]
QED

Theorem res_agree_send:
  res_agree alphabet (SUC n) v l w r /\ MEM x alphabet ==>
  rac_step (λa b. res_agree alphabet n v a w b)
           (rpa_next l (v l) (RPASend x)) (rpa_next r (w r) (RPASend x))
Proof
  simp[res_agree_def] >> strip_tac >>
  Cases_on `rpa_next l (v l) (RPASend x)` >> Cases_on `rpa_next r (w r) (RPASend x)` >> simp[] >>
  TRY (first_x_assum (qspec_then `[RPASend x]` mp_tac) >> simp[rpa_trace_def] >> NO_TAC) >>
  rpt strip_tac >> first_x_assum (qspec_then `RPASend x::ms` mp_tac) >> simp[rpa_trace_def]
QED
