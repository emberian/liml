Theory replyExperimentCoverDepth
Ancestors replyExperimentDepth replyProtocolDecision replyProtocolCut residentConvertedTyping
          residentConversion residentCalculus rich_list pred_set replyExperimentPolicy replyAdaptiveCuts replyAdaptive replyProtocolDepth
          replyProtocolObservation replyProtocol list arithmetic option pair

(* Keep the prefix through its first different screen or refusal. A gift
   always retries both live states. Every earlier paid field must advance
   both sides before its experiment can move on. *)
Definition rec_probe_def:
  rec_probe v l w r [] = [] /\
  rec_probe v l w r (m::ms) =
    (if v l <> w r then [] else
      case (rpa_next l (v l) m,rpa_next r (w r) m) of
        (SOME a,SOME b) => m::rec_probe v a w b ms
      | (NONE,NONE) => []
      | _ => [m])
End

Theorem rec_probe_prefix:
  !ms l r. ?suffix. ms = rec_probe v l w r ms ++ suffix
Proof
  Induct >> simp[rec_probe_def] >> rpt gen_tac >>
  Cases_on `v l = w r` >> simp[] >>
  Cases_on `rpa_next l (w r) h` >> Cases_on `rpa_next r (w r) h` >> simp[]
QED

Triviality rec_trace_nonempty[simp]:
  rpa_trace v l ms <> []
Proof Cases_on `ms` >> simp[rpa_trace_def]
QED

Theorem rec_probe_observable:
  !ms l r. let short = rec_probe v l w r ms in
    (rpa_trace v l short = rpa_trace w r short <=>
     rpa_trace v l ms = rpa_trace w r ms)
Proof
  Induct >> simp[rec_probe_def,rpa_trace_def,LET_THM] >> rpt gen_tac >>
  Cases_on `v l = w r` >> simp[rpa_trace_def] >>
  Cases_on `rpa_next l (w r) h` >> Cases_on `rpa_next r (w r) h` >>
  simp[rpa_trace_def] >> fs[LET_THM]
QED

Definition rec_field_bound_def:
  rec_field_bound rank v <=> !xs fs addr x. v (xs,fs) = RPOOpen (RPOField addr) ==> rank (xs ++ [x]) < rank xs
End

Triviality rec_next_field:
  rpa_next st head (RPASend x) = SOME u ==> ?addr. head = RPOOpen (RPOField addr)
Proof
  PairCases_on `st` >> Cases_on `head` >> simp[rpa_next_def] >>
  Cases_on `r` >> simp[] >> rw[] >> metis_tac[]
QED

Triviality rec_next_cost:
  rec_field_bound rank v /\ rpa_next (xs,fs) (v (xs,fs)) m = SOME (us,gs) ==>
  rpa_sends [m] + rank us <= rank xs
Proof
  Cases_on `m` >> simp[rpa_next_def,AllCaseEqs()] >> rpt strip_tac >>
  gvs[rec_field_bound_def] >> metis_tac[DECIDE ``a < b ==> a + 1 <= b``]
QED

Triviality rec_one_cost:
  rec_field_bound rank v /\ rpa_next st (v (xs,fs)) m = SOME u ==>
  rpa_sends [m] <= rank xs
Proof
  Cases_on `m` >> simp[] >> strip_tac >> imp_res_tac rec_next_field >>
  fs[rec_field_bound_def] >> metis_tac[DECIDE ``a < b ==> 1 <= b``]
QED

Theorem rec_probe_bound:
  rec_field_bound rank v ==>
  !ms xs fs r. rpa_sends (rec_probe v (xs,fs) w r ms) <= rank xs
Proof
  strip_tac >> Induct >> simp[rec_probe_def] >> rpt gen_tac >>
  Cases_on `v (xs,fs) = w r` >> simp[] >>
  Cases_on `rpa_next (xs,fs) (w r) h` >> Cases_on `rpa_next r (w r) h` >> simp[]
  >- metis_tac[rec_one_cost]
  >- metis_tac[rec_one_cost] >>
  PairCases_on `x` >>
  `rpa_sends [h] + rank x0 <= rank xs` by metis_tac[rec_next_cost] >>
  first_x_assum (qspecl_then [`x0`,`x1`,`x'`] assume_tac) >>
  Cases_on `h` >> gvs[] >> decide_tac
QED

Theorem rec_probe_swap:
  !ms l r. rec_probe v l w r ms = rec_probe w r v l ms
Proof
  Induct >> simp[rec_probe_def] >> rpt gen_tac >> Cases_on `v l = w r` >>
  simp[] >> Cases_on `rpa_next l (w r) h`  >> Cases_on `rpa_next r (w r) h` >> simp[] >> metis_tac[]
QED

Theorem rec_probe_both:
  rec_field_bound f v /\ rec_field_bound g w ==>
  rpa_sends (rec_probe v (xs,fs) w (ys,gs) ms) <= MIN (f xs) (g ys)
Proof strip_tac >> rw[MIN_DEF] >> metis_tac[rec_probe_bound,rec_probe_swap]
QED

Theorem rec_probe_allowed:
  EVERY permitted ms ==> EVERY permitted (rec_probe v l w r ms)
Proof metis_tac[rec_probe_prefix,EVERY_APPEND]
QED

(* Restricting to a fixed dialect does not restrict the number of donations. *)
Theorem rec_rank_agreement:
  rec_field_bound f v /\ rec_field_bound g w ==>
  (res_agree alphabet (MIN (f xs) (g ys)) v (xs,fs) w (ys,gs) <=>
    !ms. EVERY (res_allowed alphabet) ms ==>
        rpa_trace v (xs,fs) ms = rpa_trace w (ys,gs) ms)
Proof
  strip_tac >> pure_rewrite_tac[res_agree_def] >> eq_tac >> rpt strip_tac >-
    (qpat_x_assum `!ms. _ /\ _ ==> _` (qspec_then `rec_probe v (xs,fs) w (ys,gs) ms` mp_tac) >>
     asm_simp_tac (srw_ss()) [rec_probe_allowed,rec_probe_both,
                                SIMP_RULE (srw_ss()) [LET_THM] rec_probe_observable]) >>
  metis_tac[]
QED

Definition rec_sent_values_def:
  rec_sent_values [] = [] /\
  rec_sent_values (RPASend x::ms) = x::rec_sent_values ms /\
  rec_sent_values (RPADonate d::ms) = rec_sent_values ms
End

Triviality rec_sent_values_admits:
  !ms alpha. set (rec_sent_values ms) SUBSET set alpha ==> EVERY (res_allowed alpha) ms
Proof Induct >> simp[rec_sent_values_def] >> Cases >> simp[rec_sent_values_def]
QED

Theorem rec_rank_unbounded:
  rec_field_bound f v /\ rec_field_bound g w ==>
  (rac_same v (xs,fs) w (ys,gs) <=>
    !alphabet. res_agree alphabet (MIN (f xs) (g ys)) v (xs,fs) w (ys,gs))
Proof
  strip_tac >> simp[rec_rank_agreement,rac_same_def] >>
  metis_tac[rec_sent_values_admits,SUBSET_REFL]
QED

Theorem rec_probe_earliest:
  !ms l r pre tail. rec_probe v l w r ms = pre ++ tail /\ tail <> [] ==>
    rpa_trace v l pre = rpa_trace w r pre
Proof
  Induct >> simp[rec_probe_def] >> rpt gen_tac >>
  Cases_on `v l = w r` >> simp[] >>
  Cases_on `rpa_next l (w r) h` >> Cases_on `rpa_next r (w r) h` >>
  Cases_on `pre` >> simp[rpa_trace_def] >> rpt strip_tac >> gvs[]
QED

Theorem rec_resident_rank:
  rec_field_bound (λxs. red_remaining G env p (past ++ xs)) (rpa_pin G env p past)
Proof simp[rec_field_bound_def,rpa_pin_def,APPEND_ASSOC] >> metis_tac[red_open_step]
QED

Theorem rec_resident_witness:
  let v = rpa_pin G env p past; w = rpa_pin H ws q other;
      l = (xs,fs); r = (ys,gs); short = rec_probe v l w r ms in
  EVERY (res_allowed alphabet) ms /\ rpa_trace v l ms <> rpa_trace w r ms ==>
    (?tail. ms = short ++ tail) /\ EVERY (res_allowed alphabet) short /\
    rpa_sends short <= red_bound G env p past xs H ws q other ys /\
    rpa_trace v l short <> rpa_trace w r short /\
    !pre tail. short = pre ++ tail /\ tail <> [] ==> rpa_trace v l pre = rpa_trace w r pre
Proof
  simp_tac bool_ss [LET_THM] >> strip_tac >>
  `rpa_sends (rec_probe (rpa_pin G env p past) (xs,fs) (rpa_pin H ws q other) (ys,gs) ms) <=
       red_bound G env p past xs H ws q other ys` by
   (simp[red_bound_def] >>
    mp_tac (MATCH_MP rec_probe_both (CONJ rec_resident_rank
      (Q.INST [`G` |-> `H`,`env` |-> `ws`,`p` |-> `q`,`past` |-> `other`] rec_resident_rank))) >>
    simp[]) >>
  metis_tac[rec_probe_prefix,rec_probe_allowed,SIMP_RULE (srw_ss()) [LET_THM] rec_probe_observable,
            rec_probe_earliest]
QED

Definition red_chain_def:
  red_chain 0 z = RPReturn RNat (RLit z) /\
  red_chain (SUC n) z = RPRead RNat (red_chain n z)
End

Theorem red_chain_depth[simp]:
  !n. rpd_depth (red_chain n z) = n
Proof Induct >> simp[red_chain_def]
QED

Triviality red_checked:
  !n G. rp_check_code G (red_chain n z)
Proof Induct >> simp[red_chain_def,rp_check_code_def,rp_checks_def,cv_wft_def,cv_infer_def,cv_type_equal_def]
QED

Triviality red_describe:
  !n xs G env.
    rpo_describe G env (red_chain n z) xs =
      if LENGTH xs < n then SOME (RPOField NONE,[]) else
      if LENGTH xs = n then SOME (RPOResult NONE z,[]) else NONE
Proof
  Induct >> Cases_on `xs` >>
  simp[red_chain_def,rpo_describe_def,red_checked,rp_check_code_def,rp_checks_def,cv_wft_def,
       cv_infer_def,cv_type_equal_def,rp_walk_def,rp_step_def,rp_peek_def,rc_eval_def] >>
  rpt gen_tac >>
  qpat_x_assum `!xs G env. _` (qspecl_then [`t`,`RNat::G`,`h::env`] mp_tac) >>
  simp[rpo_describe_def,red_checked] >>
  Cases_on `rp_walk (red_chain n z,h::env) t` >> simp[] >> Cases_on `x` >> simp[]
QED

Triviality red_trace:
  !k xs. LENGTH xs + k = n ==>
    rpa_trace (rpa_pin G env (red_chain n z) []) (xs,fs) (REPLICATE k (RPASend x)) =
    REPLICATE k (RPOOpen (RPOField NONE)) ++ [RPOOpen (RPOResult NONE z)]
Proof
  Induct >- simp[REPLICATE,rpa_trace_def,rpa_pin_def,red_describe,rpo_at_def] >>
  rpt strip_tac >>
  `LENGTH xs < n /\ LENGTH (xs ++ [x]) + k = n` by (simp[] >> decide_tac) >>
  simp[REPLICATE,rpa_trace_def,rpa_pin_def,red_describe,rpo_at_def,rpa_next_def]
QED

(* At every depth, one send less can be insufficient, even when the full
   strategy space admits arbitrarily many donations and just one message.
   Any nonempty dialect contains a constant-value distinguishing word. *)
Theorem red_depth_sharp:
  MEM x alphabet /\ a <> b ==>
  (res_agree alphabet budget
     (rpa_pin G env (red_chain n a) []) ([],fs)
     (rpa_pin H ws (red_chain n b) []) ([],fs) <=> budget < n)
Proof
  strip_tac >> simp[res_agree_def] >> eq_tac
  >- (strip_tac >>
      first_x_assum (qspec_then `REPLICATE n (RPASend x)` mp_tac) >>
      `rpa_sends (REPLICATE n (RPASend x)) = n` by (Induct_on `n` >> simp[REPLICATE]) >>
      simp[red_trace,EVERY_REPLICATE]) >>
  strip_tac >>
  `rpd_before G env (red_chain n a) H ws (red_chain n b) n` by
    simp[rpd_before_def,rpd_observe_def,GSYM rpo_adequate,red_describe] >>
  rpt strip_tac >> irule rpa_schema_shorter >> qexists_tac `n` >> simp[] >> decide_tac
QED
