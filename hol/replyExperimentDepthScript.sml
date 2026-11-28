Theory replyExperimentDepth
Ancestors replyExperimentPolicy replyAdaptiveCuts replyAdaptive replyProtocolDepth
          replyProtocolObservation replyProtocolCut replyProtocol list arithmetic

(* Follow already known conditionals. A returned value cannot accept another
   send. An open read reserves one send plus the depth of its continuation. *)
Definition red_head_height_def:
  red_head_height (RPValue A v) = 0 /\
  red_head_height (RPField A q) = SUC (rpd_depth q)
End

Definition red_remaining_def:
  red_remaining G vs p prefix =
    if rp_check_code G p then
      case rp_walk (p,vs) prefix of NONE => 0 | SOME ((q,ws),ds) =>
        red_head_height (FST (rp_peek q ws))
    else 0
End

Theorem red_head_bound:
  red_head_height (FST (rp_peek q ws)) <= rpd_depth q
Proof
  Cases_on `rp_peek q ws` >> Cases_on `q'` >> simp[red_head_height_def] >>
  imp_res_tac rpd_peek_decreases >> decide_tac
QED

Theorem red_remaining_bound:
  red_remaining G vs p prefix <= rpd_depth p - LENGTH prefix
Proof
  simp[red_remaining_def] >> Cases_on `rp_check_code G p` >> simp[] >>
  Cases_on `rp_walk (p,vs) prefix` >> simp[] >> PairCases_on `x` >> simp[] >>
  imp_res_tac rpd_remainder >> mp_tac (Q.INST [`q` |-> `x0`, `ws` |-> `x1`] red_head_bound) >> decide_tac
QED

Theorem red_open_step:
  rpo_at fs (rpo_describe G vs p prefix) = RPOOpen (RPOField addr) ==>
  red_remaining G vs p (prefix ++ [x]) < red_remaining G vs p prefix
Proof
  Cases_on `rp_check_code G p` >> simp[rpo_describe_def,rpo_at_def] >>
  Cases_on `rp_walk (p,vs) prefix` >> simp[rpo_at_def] >> PairCases_on `x'` >>
  Cases_on `rp_peek x'0 x'1` >> Cases_on `q` >> simp[rpo_at_def,LET_THM] >>
  rw[] >> gvs[red_remaining_def,rp_walk_append,rp_walk_def,rp_step_def,red_head_height_def] >>
  metis_tac[red_head_bound,LESS_EQ_IFF_LESS_SUC]
QED

Definition red_bound_def:
  red_bound G vs p past xs H ws q other ys =
    MIN (red_remaining G vs p (past ++ xs)) (red_remaining H ws q (other ++ ys))
End

(* Only one resident must have a decreasing rank. If it cannot offer a
   field then an observer with the same current screen cannot send to its
   partner either. A refusal on just one side is tested before recurring. *)
Theorem red_one_side:
  (!xs fs addr x. v (xs,fs) = RPOOpen (RPOField addr) ==>
     rank (xs ++ [x]) < rank xs) ==>
  !ms xs fs ys gs n. EVERY (res_allowed alphabet) ms /\ rank xs <= n /\
    res_agree alphabet n v (xs,fs) w (ys,gs) ==>
    rpa_trace v (xs,fs) ms = rpa_trace w (ys,gs) ms
Proof
  strip_tac >> Induct >- (simp[rpa_trace_def] >> metis_tac[res_agree_head]) >>
  Cases_on `h` >> simp[] >> rpt gen_tac >> strip_tac >>
  `v (xs,fs) = w (ys,gs)` by metis_tac[res_agree_head]
  >- (simp[rpa_trace_def,rpa_next_def] >> metis_tac[res_agree_donate]) >>
  Cases_on `w (ys,gs)` >> gvs[rpa_trace_def,rpa_next_def] >>
  Cases_on `r` >> gvs[] >>
  `rank (xs ++ [n]) < rank xs` by metis_tac[] >>
  Cases_on `n'` >> gvs[] >>
  drule_all res_agree_send >> simp[rpa_next_def] >>
  Cases_on `rpa_admits fs o' n` >> Cases_on `rpa_admits gs o' n` >>
  gvs[] >> strip_tac >> `rank (xs ++ [n]) <= n''` by decide_tac >> metis_tac[]
QED

Triviality red_pin_rank:
  !xs fs addr x. rpa_pin G env p past (xs,fs) = RPOOpen (RPOField addr) ==>
    red_remaining G env p (past ++ (xs ++ [x])) < red_remaining G env p (past ++ xs)
Proof simp[rpa_pin_def,APPEND_ASSOC] >> metis_tac[red_open_step]
QED

Triviality red_left:
  res_agree alphabet budget (rpa_pin G env p past) (xs,fs) w (ys,gs) /\
  red_remaining G env p (past ++ xs) <= budget /\ EVERY (res_allowed alphabet) ms ==>
  rpa_trace (rpa_pin G env p past) (xs,fs) ms = rpa_trace w (ys,gs) ms
Proof
  mp_tac (MATCH_MP (BETA_RULE (Q.INST [`rank` |-> `λxs. red_remaining G env p (past ++ xs)`,
    `v` |-> `rpa_pin G env p past`] red_one_side)) red_pin_rank) >> metis_tac[]
QED

Triviality red_sym:
  res_agree alphabet budget v l w r <=> res_agree alphabet budget w r v l
Proof simp[res_agree_def] >> metis_tac[]
QED

(* The shallower pin suffices even when the other has arbitrarily many
   remaining reads. Donations before the first send and after the last
   still count as observations. Each side keeps its own initial cut. *)
Theorem red_complete:
  res_agree alphabet (red_bound G vs p past xs H ws q other ys)
    (rpa_pin G vs p past) (xs,fs) (rpa_pin H ws q other) (ys,gs) <=>
  !ms. EVERY (res_allowed alphabet) ms ==>
    rpa_trace (rpa_pin G vs p past) (xs,fs) ms = rpa_trace (rpa_pin H ws q other) (ys,gs) ms
Proof
  reverse eq_tac >- simp[res_agree_def] >>
  simp[red_bound_def,MIN_DEF] >> rw[] >> gvs[] >>
  metis_tac[red_left,red_sym,LESS_EQ_REFL]
QED

Theorem red_policies:
  res_agree alphabet (red_bound G vs p past xs H ws q other ys)
    (rpa_pin G vs p past) (xs,fs) (rpa_pin H ws q other) (ys,gs) <=>
  !plan hist. EVERY (λf. !seen. res_allowed alphabet (f seen)) plan ==>
    rpa_play (rpa_pin G vs p past) (xs,fs) hist plan =
    rpa_play (rpa_pin H ws q other) (ys,gs) hist plan
Proof
  rewrite_tac[GSYM res_all_policies,red_complete,res_agree_def] >> metis_tac[LESS_EQ_REFL]
QED
