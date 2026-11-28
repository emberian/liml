Theory scopedDebtCredit
Ancestors scopedDebtAdmission scopedFamilyGrowth scopedReplyFamily commonWitness list option pair pred_set

(* This store keeps the receiver's durable facts separate from its local
   proof deposits. Commit/authority change clear the overlay. A change of
   edition bypasses it even before the new image is committed. *)
Definition sde_report_def:
  sde_report raw credits ed NONE q row j = sf_gate (raw ++ credits) ed q row j /\
  sde_report raw credits ed (SOME next) q row j =
    if sf_extends ed next then sf_gate raw next q row j else SFUnavailable
End

Definition sde_deposit_def:
  sde_deposit check scope rules slots raw credits offers =
    if IS_SOME (sdp_run check scope rules slots (raw ++ credits) offers)
    then SOME (credits ++ MAP FST offers) else NONE
End

Theorem sde_deposit_exact:
  sde_deposit check scope rules slots raw credits offers = SOME next <=>
  sdp_run check scope rules slots (raw ++ credits) offers = SOME (raw ++ next) /\
  next = credits ++ MAP FST offers
Proof Cases_on `sdp_run check scope rules slots (raw ++ credits) offers` >>
      simp[sde_deposit_def,sdp_run_exact,APPEND_ASSOC] >> fs[sdp_run_exact] >> metis_tac[]
QED

Theorem sde_credit_coverage:
  sde_report raw credits ed NONE q row j = SFWait slots debt ==>
  ((?next. sde_deposit check scope rules slots raw credits offers = SOME next /\
           sde_report raw next ed NONE q row j = SFPaid slots) <=>
   ALL_DISTINCT (MAP FST offers) /\ set (MAP FST offers) = set debt /\
   EVERY (λ(g,cert). sdp_authorized check scope rules slots g cert) offers)
Proof
  simp_tac bool_ss [sde_report_def] >> strip_tac >>
  drule sdp_release_iff >> disch_then (qspecl_then [`scope`,`rules`,`offers`,`check`] mp_tac) >>
  simp[sde_deposit_exact,sdp_run_exact,APPEND_ASSOC] >> metis_tac[]
QED

(* Even a fully funded prior edition has no claim on the next one's
   locally certified facts. A raw previously-held triple can pay both. *)
Theorem sde_reopen:
  sf_extends before after /\
  sf_gate raw after q row j = SFWait slots missing /\ MEM g missing ==>
    (!previous. sde_report raw previous before (SOME after) q row j = SFWait slots missing) /\
    (!newCredits. sde_report raw newCredits after NONE q row j = SFPaid slots ==> MEM g newCredits) /\
    ~MEM g raw
Proof
  strip_tac >> imp_res_tac sdp_reached >>
  fs[sde_report_def,sdp_view_def,sdp_after_deposits,sf_holes_mem] >>
  rw[] >> gvs[FILTER_EQ_NIL,EVERY_MEM,sf_holes_mem] >> metis_tac[]
QED

Theorem sde_after_clear:
  sf_gate raw ed q row j = SFWait slots debts ==>
  sde_report raw [] ed NONE q row j = SFWait slots debts /\
  (!credits. sde_report raw credits ed NONE q row j = SFPaid slots <=>
       set debts SUBSET set credits)
Proof
  strip_tac >> conj_tac >- simp[sde_report_def] >>
  drule sdp_reached >> strip_tac >> simp[sde_report_def,sdp_view_def,sdp_after_deposits] >>
  simp[FILTER_EQ_NIL,EVERY_MEM,SUBSET_DEF] >> rw[] >> gvs[]
QED

(* Two case programs coincide on this return. The old donor's menu fits
   label 10. Adding label 11 preserves the very same triple but its menu
   excludes 7. Raw policy, a generously extended rule, and the stale
   certificate give three distinct, directly calculable results. *)
Theorem sde_same_ground_new_label:
  let a = SFCase 10 (SFBool T) (SFLit 8) (SFLit 4) SFArg;
      b = SFCase 11 (SFBool T) (SFLit 8) (SFLit 4) SFResult;
      prior = SFEdition SONat 1 [a]; next = SFEdition SONat 2 [a;b];
      q = [0;0;0;0;0;0;7]; row = q ++ [7]; g = (8,4,7);
      one = [(10,g)]; both = [(10,g);(11,g)];
      rule = K (SOME [(10,[7]);(11,[8])])
  in sf_extends prior next /\
     sde_report [] [g] prior NONE q row [] = SFPaid one /\
     sde_report [] [g] prior (SOME next) q row [] = SFWait both [g] /\
     sde_report [g] [] prior (SOME next) q row [] = SFPaid both /\
     sdp_rows rule one g = SOME [(10,[7])] /\
     sdp_rows rule both g = SOME [(10,[7]);(11,[8])] /\
     common_decision [1] [1] [(10,[7])] 7 = 0 /\
     common_decision [2] [1] [(10,[7]);(11,[8])] 7 = 1 /\
     common_decision [2] [2] [(10,[7]);(11,[8])] 7 = 3 /\
     common_decision [2] [2] [(10,[7]);(11,[8;7])] 7 = 0
Proof
  simp[LET_THM,sde_report_def,sf_extends_def,sf_wf_def,sf_case_wf_def,sf_type_def,sf_id_def] >> EVAL_TAC
QED

(* The durable store sorts its local payment list. Neither sorting it nor
   changing the storage order of the raw bank changes the visible verdict
   or the order of any labels or outstanding obligations. *)
Theorem sde_storage_order:
  set raw = set raw' /\ set credits = set credits' ==>
  sde_report raw credits ed change q row j = sde_report raw' credits' ed change q row j
Proof
  strip_tac >>
  `set (raw ++ credits) = set (raw' ++ credits')` by simp[] >>
  `!slots. sf_holes (raw ++ credits) slots = sf_holes (raw' ++ credits') slots /\
           sf_holes raw slots = sf_holes raw' slots` by metis_tac[sdp_bank_ext] >>
  Cases_on `ed` >> Cases_on `change` >>
  simp[sde_report_def,sf_gate_def] >> Cases_on `x` >> simp[sf_gate_def]
QED
