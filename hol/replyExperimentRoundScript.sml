Theory replyExperimentRound
Ancestors replyAdaptiveCuts replyAdaptive holeDonation holeFutureCuts
  replyProtocolObservation list option pair pred_set combin

(* A descriptor computes both the eventual observation and its ordered
   evidence obligations at a numerical prefix. Neither is chosen by the
   receiver. Only the fact table changes as the experiment donates. *)
Definition rex_view_def:
  rex_view d (xs:num list,fs) = rpo_at fs (d xs)
End
Definition rex_res_def:
  rex_res d (xs:num list) fs = hd_residue fs (d xs)
End
Definition rex_probe_def:
  rex_probe d xs fs e ys gs = hd_probe [] (rex_res d xs fs) (rex_res e ys gs)
End

Theorem rex_probe_exact:
  let gift = rex_probe d xs fs e ys gs in
  (rex_view d (xs,gift ++ fs) <> rex_view e (ys,gift ++ gs) <=>
   rex_res d xs fs <> rex_res e ys gs)
Proof simp[LET_THM,rex_view_def,rex_probe_def,rex_res_def,hd_donation] >>
  metis_tac[SIMP_RULE (srw_ss()) [LET_THM] (Q.INST [`base` |-> `[]`] hd_probe_exact)]
QED

Theorem rex_probe_least:
  rex_view d (xs,gift ++ fs) <> rex_view e (ys,gift ++ gs) ==>
  set (rex_probe d xs fs e ys gs) SUBSET set gift
Proof simp[rex_view_def,rex_probe_def,rex_res_def,hd_donation] >>
  metis_tac[SIMP_RULE (srw_ss()) [] (Q.INST [`base` |-> `[]`] hd_probe_least)]
QED

Definition rex_open_def:
  rex_open d xs fs = case rex_res d xs fs of SOME (RPOField addr,need) => SOME(addr,need) | _ => NONE
End

Triviality rex_open_test:
  !d. rpo_at gift d = RPOOpen (RPOField addr) <=>
  ?need. d = SOME(RPOField addr,need) /\ set need SUBSET set gift
Proof
  Cases >> simp[rpo_at_def] >> PairCases_on `x` >>
  simp[rpo_at_def,LET_THM] >> Cases_on `x0` >>
  simp[] >> rw[] >> gvs[NULL_EQ,FILTER_EQ_NIL,EVERY_MEM,SUBSET_DEF] >> metis_tac[]
QED

Theorem rex_open_res:
  rex_open d xs fs = SOME(addr,need) <=> rex_res d xs fs = SOME(RPOField addr,need)
Proof
  Cases_on `rex_res d xs fs` >> simp[rex_open_def] >>
  PairCases_on `x` >> Cases_on `x0` >> simp[]
QED

Theorem rex_exposes:
  rex_view d (xs,gift ++ fs) = RPOOpen (RPOField addr) <=>
  ?need. rex_open d xs fs = SOME(addr,need) /\ set need SUBSET set gift
Proof simp[rex_view_def,hd_donation,rex_open_test,rex_open_res,rex_res_def]
QED

Definition rex_fund_def:
  rex_fund NONE x need fs gs = need /\
  rex_fund (SOME(r,k)) x need fs gs =
    if rpa_admits (need ++ fs) (SOME(r,k)) x /\ rpa_admits (need ++ gs) (SOME(r,k)) x
    then need else (r,k,x)::need
End

Theorem rex_fund_minimal:
  set need SUBSET set (rex_fund addr x need fs gs) /\
  rpa_admits (rex_fund addr x need fs gs ++ fs) addr x /\
  rpa_admits (rex_fund addr x need fs gs ++ gs) addr x /\
  !gift. set need SUBSET set gift /\ rpa_admits (gift ++ fs) addr x /\
         rpa_admits (gift ++ gs) addr x ==> set (rex_fund addr x need fs gs) SUBSET set gift
Proof
  Cases_on `addr` >> simp[rex_fund_def] >> PairCases_on `x'` >>
  simp[rex_fund_def,SUBSET_DEF] >> rw[] >> gvs[] >> metis_tac[]
QED

Theorem rex_admits_grow:
  set need SUBSET set gift /\
  (rpa_admits (need ++ fs) addr x <=> rpa_admits (need ++ gs) addr x) ==>
  (rpa_admits (gift ++ fs) addr x <=> rpa_admits (gift ++ gs) addr x)
Proof Cases_on `addr` >> simp[] >> PairCases_on `x'` >> simp[SUBSET_DEF] >> metis_tac[]
QED

Definition rex_stable_def:
  rex_stable (child:(num list # (num#num#num) list) -> (num list # (num#num#num) list) -> bool) <=>
    !xs fs ys gs gift fs' gs'. child (xs,fs) (ys,gs) /\
      set fs' = set (gift ++ fs) /\ set gs' = set (gift ++ gs) ==> child (xs,fs') (ys,gs')
End

Triviality rex_absorb:
  set small SUBSET set gift ==> set (gift ++ (small ++ base)) = set (gift ++ base)
Proof simp[EXTENSION,SUBSET_DEF] >> metis_tac[]
QED

Theorem rex_child_grow:
  rex_stable child /\ child (xs,small ++ fs) (ys,small ++ gs) /\ set small SUBSET set gift ==>
  child (xs,gift ++ fs) (ys,gift ++ gs)
Proof
  rewrite_tac[rex_stable_def] >> strip_tac >>
  first_x_assum (qspecl_then [`xs`,`small ++ fs`,`ys`,`small ++ gs`,`gift`,`gift ++ fs`,`gift ++ gs`] mp_tac) >>
  disch_then irule >> conj_tac >- first_assum ACCEPT_TAC >>
  metis_tac[rex_absorb]
QED

Definition rex_round_def:
  rex_round allowed child d xs fs e ys gs <=>
    !gift. rex_view d (xs,gift ++ fs) = rex_view e (ys,gift ++ gs) /\
      !addr x. allowed x /\ rex_view d (xs,gift ++ fs) = RPOOpen (RPOField addr) ==>
        (rpa_admits (gift ++ fs) addr x <=> rpa_admits (gift ++ gs) addr x) /\
        (rpa_admits (gift ++ fs) addr x ==> child (xs ++ [x],gift ++ fs) (ys ++ [x],gift ++ gs))
End

Triviality rex_heads:
  (!gift. rex_view d (xs,gift ++ fs) = rex_view e (ys,gift ++ gs)) <=>
  rex_res d xs fs = rex_res e ys gs
Proof simp[rex_view_def,rex_res_def,rac_two_residues]
QED

Theorem rex_round_reduce:
  rex_stable child ==>
  (rex_round allowed child d xs fs e ys gs <=>
     rex_res d xs fs = rex_res e ys gs /\
     !addr need x. rex_open d xs fs = SOME(addr,need) /\ allowed x ==>
       (rpa_admits (need ++ fs) addr x <=> rpa_admits (need ++ gs) addr x) /\
       child (xs ++ [x],rex_fund addr x need fs gs ++ fs)
             (ys ++ [x],rex_fund addr x need fs gs ++ gs))
Proof
  strip_tac >> rewrite_tac[rex_round_def,GSYM rex_heads,rex_exposes] >> eq_tac
  >- (strip_tac >> conj_tac >- metis_tac[] >> rpt gen_tac >> strip_tac >>
      conj_tac
      >- (first_x_assum (qspec_then `need` mp_tac) >> metis_tac[SUBSET_REFL]) >>
      first_x_assum (qspec_then `rex_fund addr x need fs gs` mp_tac) >>
      metis_tac[rex_fund_minimal]) >>
  strip_tac >> gen_tac >> conj_tac >- metis_tac[] >> rpt gen_tac >> strip_tac >>
  qpat_x_assum `!addr need x. _` (qspecl_then [`addr`,`need`,`x`] mp_tac) >> simp[] >> strip_tac >>
  `rpa_admits (gift ++ fs) addr x <=> rpa_admits (gift ++ gs) addr x` by metis_tac[rex_admits_grow] >>
  simp[] >> strip_tac >> irule rex_child_grow >> metis_tac[rex_fund_minimal]
QED
