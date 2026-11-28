Theory replyExperimentPolicyRound
Ancestors replyExperimentPolicy replyExperimentRound replyAdaptiveCuts replyAdaptive
          replyProtocolObservation holeDonation list option pair pred_set arithmetic

Triviality res_admits_ext:
  set fs = set gs ==> rpa_admits fs addr x = rpa_admits gs addr x
Proof Cases_on `addr` >> simp[] >> PairCases_on `x'` >> simp[EXTENSION]
QED

Triviality res_trace_ext:
  !ms xs fs gs. set fs = set gs ==>
    rpa_trace (rex_view d) (xs,fs) ms = rpa_trace (rex_view d) (xs,gs) ms
Proof
  Induct >> rpt gen_tac >> strip_tac >>
  `rex_view d (xs,fs) = rex_view d (xs,gs)` by metis_tac[rex_view_def,rac_at_ext] >>
  simp[rpa_trace_def] >> Cases_on `h` >> simp[rpa_next_def] >>
  Cases_on `rex_view d (xs,gs)` >> simp[] >> Cases_on `r` >> simp[] >>
  `rpa_admits fs o' n = rpa_admits gs o' n` by metis_tac[res_admits_ext] >>
  rw[] >> simp[]
QED

Theorem res_agree_stable:
  rex_stable (λl r. res_agree alphabet n (rex_view d) l (rex_view e) r)
Proof
  simp[rex_stable_def] >> rpt strip_tac >>
  `res_agree alphabet n (rex_view d) (xs,gift ++ fs) (rex_view e) (ys,gift ++ gs)`
    by metis_tac[res_agree_donate] >>
  rw[res_agree_def] >>
  `rpa_trace (rex_view d) (xs,fs') ms = rpa_trace (rex_view d) (xs,gift ++ fs) ms`
    by simp[res_trace_ext] >>
  `rpa_trace (rex_view e) (ys,gs') ms = rpa_trace (rex_view e) (ys,gift ++ gs) ms`
    by simp[res_trace_ext] >> fs[res_agree_def]
QED

Triviality res_zero_run:
  !ms xs fs ys gs. (!gift. rex_view d (xs,gift ++ fs) = rex_view e (ys,gift ++ gs)) /\
    rpa_sends ms = 0 ==>
    rpa_trace (rex_view d) (xs,fs) ms = rpa_trace (rex_view e) (ys,gs) ms
Proof
  Induct >> rpt gen_tac >> strip_tac >>
  `rex_view d (xs,fs) = rex_view e (ys,gs)` by metis_tac[APPEND] >>
  simp[rpa_trace_def] >> Cases_on `h` >> gvs[rpa_next_def] >> metis_tac[APPEND_ASSOC]
QED

Theorem res_agree_zero:
  res_agree alphabet 0 (rex_view d) (xs,fs) (rex_view e) (ys,gs) <=>
  rex_res d xs fs = rex_res e ys gs
Proof
  simp[rex_view_def,rex_res_def,GSYM rac_two_residues] >> eq_tac >> strip_tac
  >- metis_tac[res_agree_donate,res_agree_head,rex_view_def] >>
  simp[res_agree_def] >> metis_tac[res_zero_run,rex_view_def]
QED

Triviality res_round_donate:
  rex_round A R d xs fs e ys gs ==> rex_round A R d xs (gift ++ fs) e ys (gift ++ gs)
Proof simp[rex_round_def] >> metis_tac[APPEND_ASSOC]
QED

Triviality res_round_here:
  rex_round A R d xs fs e ys gs ==>
  rex_view d (xs,fs) = rex_view e (ys,gs) /\
  !x. A x ==> rac_step R
       (rpa_next (xs,fs) (rex_view d (xs,fs)) (RPASend x))
       (rpa_next (ys,gs) (rex_view e (ys,gs)) (RPASend x))
Proof
  simp[rex_round_def] >> strip_tac >> first_x_assum (qspec_then `[]` mp_tac) >> simp[] >>
  strip_tac >> simp[rpa_next_def] >> Cases_on `rex_view e (ys,gs)` >> simp[] >>
  Cases_on `r` >> gvs[] >> gen_tac >> rw[] >> gvs[] >> metis_tac[]
QED

Triviality res_round_run:
  !ms xs fs ys gs.
    rex_round (λx. MEM x alphabet) (λl r. res_agree alphabet n (rex_view d) l (rex_view e) r)
      d xs fs e ys gs /\ EVERY (res_allowed alphabet) ms /\ rpa_sends ms <= SUC n ==>
    rpa_trace (rex_view d) (xs,fs) ms = rpa_trace (rex_view e) (ys,gs) ms
Proof
  Induct >> rpt gen_tac >> strip_tac >> drule res_round_here >> simp[] >>
  strip_tac >> simp[rpa_trace_def] >> Cases_on `h` >> gvs[]
  >- (simp[rpa_next_def] >> metis_tac[res_round_donate]) >>
  first_x_assum (qspec_then `n'` mp_tac) >> simp[] >>
  BasicProvers.every_case_tac >> gvs[res_agree_def]
QED

Theorem res_agree_round:
  res_agree alphabet (SUC n) (rex_view d) (xs,fs) (rex_view e) (ys,gs) <=>
  rex_round (λx. MEM x alphabet) (λl r. res_agree alphabet n (rex_view d) l (rex_view e) r)
    d xs fs e ys gs
Proof
  reverse eq_tac >- (strip_tac >> rewrite_tac[res_agree_def] >> metis_tac[res_round_run]) >>
  strip_tac >> simp[rex_round_def] >> gen_tac >>
  `res_agree alphabet (SUC n) (rex_view d) (xs,gift ++ fs) (rex_view e) (ys,gift ++ gs)`
    by metis_tac[res_agree_donate] >>
  drule res_agree_head >> strip_tac >> simp[] >> rpt gen_tac >> strip_tac >>
  drule_all res_agree_send >> gvs[rpa_next_def] >>
  rw[] >> gvs[]
QED
