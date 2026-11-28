Theory replyExperimentSearch
Ancestors replyExperimentPolicyRound replyExperimentPolicy replyExperimentRound
          replyAdaptive replyProtocolObservation continuationProbe list option pair arithmetic pred_set

(* Pay only when a donation changes the cut. An admission clash at a paid
   input is observable because exactly one of the two sends terminates. *)
Definition res_pay_def:
  res_pay gift x ms = if NULL gift then RPASend x::ms else RPADonate gift::RPASend x::ms
End

Definition res_branch_def:
  res_branch search addr need fs gs x =
    if rpa_admits (need ++ fs) addr x <> rpa_admits (need ++ gs) addr x then
      SOME (res_pay need x [])
    else let gift = rex_fund addr x need fs gs in
      OPTION_MAP (res_pay gift x) (search x (gift ++ fs) (gift ++ gs))
End

Definition res_probe_def:
  res_probe d xs fs e ys gs =
    if rex_res d xs fs = rex_res e ys gs then NONE
    else if rex_view d (xs,fs) <> rex_view e (ys,gs) then SOME []
    else SOME [RPADonate (rex_probe d xs fs e ys gs)]
End

Definition res_search_def:
  res_search 0 alphabet d xs fs e ys gs = res_probe d xs fs e ys gs /\
  res_search (SUC n) alphabet d xs fs e ys gs =
    case res_probe d xs fs e ys gs of SOME ms => SOME ms | NONE =>
    case rex_open d xs fs of NONE => NONE | SOME (addr,need) =>
      cdp_search (res_branch (λx ls rs. res_search n alphabet d (xs ++ [x]) ls e (ys ++ [x]) rs)
                    addr need fs gs) alphabet
End

Triviality res_probe_none:
  res_probe d xs fs e ys gs = NONE <=> rex_res d xs fs = rex_res e ys gs
Proof simp[res_probe_def] >> rw[]
QED

Triviality res_branch_none:
  res_branch search addr need fs gs x = NONE <=>
    (rpa_admits (need ++ fs) addr x <=> rpa_admits (need ++ gs) addr x) /\
    let gift = rex_fund addr x need fs gs in search x (gift ++ fs) (gift ++ gs) = NONE
Proof simp[res_branch_def,LET_THM] >> rw[]
QED

Triviality res_pay_cost[simp]:
  rpa_sends (res_pay gift x ms) = SUC (rpa_sends ms) /\
  (EVERY (res_allowed alphabet) (res_pay gift x ms) <=> MEM x alphabet /\ EVERY (res_allowed alphabet) ms)
Proof simp[res_pay_def] >> rw[]
QED

Triviality res_clash:
  v (xs,need ++ fs) = RPOOpen (RPOField addr) /\ w (ys,need ++ gs) = RPOOpen (RPOField addr) /\
  rpa_admits (need ++ fs) addr x <> rpa_admits (need ++ gs) addr x ==>
  rpa_trace v (xs,fs) (res_pay need x []) <> rpa_trace w (ys,gs) (res_pay need x [])
Proof
  rw[res_pay_def,NULL_EQ] >> gvs[rpa_trace_def,rpa_next_def] >>
  BasicProvers.every_case_tac >> gvs[]
QED

Triviality res_continue:
  v (xs,gift ++ fs) = RPOOpen (RPOField addr) /\ w (ys,gift ++ gs) = RPOOpen (RPOField addr) /\
  rpa_admits (gift ++ fs) addr x /\ rpa_admits (gift ++ gs) addr x /\
  rpa_trace v (xs ++ [x],gift ++ fs) ms <> rpa_trace w (ys ++ [x],gift ++ gs) ms ==>
  rpa_trace v (xs,fs) (res_pay gift x ms) <> rpa_trace w (ys,gs) (res_pay gift x ms)
Proof rw[res_pay_def,NULL_EQ] >> gvs[rpa_trace_def,rpa_next_def]
QED

Definition res_witness_def:
  res_witness alphabet n d xs fs e ys gs ms <=>
    EVERY (res_allowed alphabet) ms /\ rpa_sends ms <= n /\
    rpa_trace (rex_view d) (xs,fs) ms <> rpa_trace (rex_view e) (ys,gs) ms
End

Triviality res_head_witness:
  res_probe d xs fs e ys gs = SOME ms ==> res_witness alphabet n d xs fs e ys gs ms
Proof
  rw[res_probe_def] >> gvs[res_witness_def,rpa_trace_def,rpa_next_def] >>
  metis_tac[SIMP_RULE (srw_ss()) [LET_THM] rex_probe_exact]
QED

Triviality res_open_pair:
  rex_res d xs fs = rex_res e ys gs /\ rex_open d xs fs = SOME(addr,need) /\
  set need SUBSET set gift ==>
  rex_view d (xs,gift ++ fs) = RPOOpen (RPOField addr) /\
  rex_view e (ys,gift ++ gs) = RPOOpen (RPOField addr)
Proof simp[rex_exposes,rex_open_res] >> metis_tac[]
QED

Triviality res_child_witness:
  (!x ls rs t. search x ls rs = SOME t ==>
    res_witness alphabet n d (xs ++ [x]) ls e (ys ++ [x]) rs t) /\
  MEM x alphabet /\ rex_res d xs fs = rex_res e ys gs /\ rex_open d xs fs = SOME(addr,need) /\
  res_branch search addr need fs gs x = SOME ms ==>
  res_witness alphabet (SUC n) d xs fs e ys gs ms
Proof
  Cases_on `rpa_admits (need ++ fs) addr x = rpa_admits (need ++ gs) addr x` >>
  simp[res_branch_def,LET_THM,OPTION_MAP_EQ_SOME] >> rpt strip_tac >> gvs[] >>
  fs[res_witness_def] >> simp[res_witness_def] >>
  metis_tac[res_continue,res_clash,res_open_pair,rex_fund_minimal,SUBSET_REFL]
QED

Theorem res_search_witness:
  !n xs fs ys gs ms. res_search n alphabet d xs fs e ys gs = SOME ms ==>
    res_witness alphabet n d xs fs e ys gs ms
Proof
  Induct >- simp[res_search_def,res_head_witness] >> rpt gen_tac >>
  reverse (Cases_on `res_probe d xs fs e ys gs`)
  >- (simp[res_search_def] >> metis_tac[res_head_witness]) >>
  Cases_on `rex_open d xs fs` >> simp[res_search_def] >> PairCases_on `x` >> simp[] >>
  disch_then (strip_assume_tac o MATCH_MP cdp_search_sound) >>
  irule res_child_witness >> fs[res_probe_none] >>
  qexistsl_tac [`λx ls rs. res_search n alphabet d (xs ++ [x]) ls e (ys ++ [x]) rs`,`x`] >> simp[]
QED

Theorem res_search_sound = REWRITE_RULE [res_witness_def] res_search_witness

Triviality res_agree_test:
  res_agree alphabet (SUC n) (rex_view d) (xs,fs) (rex_view e) (ys,gs) <=>
    rex_res d xs fs = rex_res e ys gs /\
    !addr need x. rex_open d xs fs = SOME (addr,need) /\ MEM x alphabet ==>
       (rpa_admits (need ++ fs) addr x <=> rpa_admits (need ++ gs) addr x) /\
       res_agree alphabet n (rex_view d) (xs ++ [x],rex_fund addr x need fs gs ++ fs)
                            (rex_view e) (ys ++ [x],rex_fund addr x need fs gs ++ gs)
Proof simp[res_agree_round,rex_round_reduce,res_agree_stable]
QED

Theorem res_search_none:
  !n xs fs ys gs. res_search n alphabet d xs fs e ys gs = NONE <=>
    res_agree alphabet n (rex_view d) (xs,fs) (rex_view e) (ys,gs)
Proof
  Induct >- simp[res_search_def,res_probe_none,res_agree_zero] >> rpt gen_tac >>
  Cases_on `res_probe d xs fs e ys gs` >> simp[res_search_def,res_agree_test] >>
  reverse (Cases_on `rex_open d xs fs`) >> simp[] >>
  TRY (metis_tac[res_probe_none,NOT_SOME_NONE]) >>
  PairCases_on `x` >> simp[cdp_search_none,res_branch_none,LET_THM] >>
  metis_tac[res_probe_none]
QED
