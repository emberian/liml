Theory scopedDebtAdmission
Ancestors scopedFamilyGrowth scopedReplyFamily commonWitness list alist pair option pred_set

(* The live rule belongs to the root/key address. Its rows are restricted
   by the actual candidate and the receiver's reached case order. *)
Definition sdp_ids_def:
  sdp_ids slots g = MAP FST (FILTER (λs. SND s = g) slots)
End

Definition sdp_pick_def:
  sdp_pick table [] = SOME [] /\
  sdp_pick table (id::ids) =
    OPTION_BIND (ALOOKUP table id) (λws.
      OPTION_MAP (CONS (id,ws)) (sdp_pick table ids))
End

Theorem sdp_pick_exact:
  !ids rows. sdp_pick table ids = SOME rows <=>
    MAP FST rows = ids /\ EVERY (λ(id,ws). ALOOKUP table id = SOME ws) rows
Proof
  Induct >- (Cases_on `rows` >> simp[sdp_pick_def]) >>
  simp[sdp_pick_def,OPTION_BIND_SOME,OPTION_MAP_EQ_SOME] >>
  gen_tac >> Cases_on `rows` >> simp[] >> PairCases_on `h'` >> simp[] >> metis_tac[]
QED

Definition sdp_rows_def:
  sdp_rows rules slots (r,k,w) =
    OPTION_BIND (rules (r,k)) (λtable. sdp_pick table (sdp_ids slots (r,k,w)))
End

Theorem sdp_rows_exact:
  sdp_rows rules slots (r,k,w) = SOME rows <=>
  ?table. rules (r,k) = SOME table /\
    MAP FST rows = sdp_ids slots (r,k,w) /\
    EVERY (λ(id,ws). ALOOKUP table id = SOME ws) rows
Proof simp[sdp_rows_def,OPTION_BIND_SOME,sdp_pick_exact]
QED

Theorem sdp_ids_member:
  MEM id (sdp_ids slots g) <=> MEM (id,g) slots
Proof simp[sdp_ids_def,MEM_MAP,MEM_FILTER,EXISTS_PROD] >> metis_tac[]
QED

Theorem sdp_missing_has_case:
  MEM g (sf_holes fs slots) ==> sdp_ids slots g <> []
Proof
  simp[sf_holes_mem,MEM_MAP,EXISTS_PROD] >> strip_tac >>
  CCONTR_TAC >> gvs[] >> metis_tac[sdp_ids_member,CONJUNCT1 MEM]
QED

(* Independent proof objects may certify the same fact. Their own validator
   is applied to the receiver's reconstructed scope, cases and witness. *)
Definition sdp_authorized_def:
  sdp_authorized check scope rules slots (r,k,w) cert <=>
    ?cases. sdp_rows rules slots (r,k,w) = SOME cases /\
            check (scope (r,k,w)) cases w cert
End

Definition sdp_apply_def:
  sdp_apply check scope rules slots fs (g,cert) =
    if MEM g (sf_holes fs slots) /\ sdp_authorized check scope rules slots g cert
    then SOME (fs ++ [g]) else NONE
End

Definition sdp_run_def:
  sdp_run check scope rules slots fs [] = SOME fs /\
  sdp_run check scope rules slots fs (ofer::rest) =
    OPTION_BIND (sdp_apply check scope rules slots fs ofer)
      (λnow. sdp_run check scope rules slots now rest)
End

Theorem sdp_bank_ext:
  set a = set b ==> sf_holes a slots = sf_holes b slots
Proof
  simp[EXTENSION,sf_holes_def] >> strip_tac >>
  `(λg. ~MEM g a) = (λg. ~MEM g b)` by simp[FUN_EQ_THM] >>
  asm_rewrite_tac[]
QED

Theorem sdp_after_deposits:
  sf_holes (fs ++ gs) slots = FILTER (λg. ~MEM g gs) (sf_holes fs slots)
Proof
  `set (fs ++ gs) = set (gs ++ fs)` by (simp[EXTENSION] >> metis_tac[]) >>
  metis_tac[sdp_bank_ext,sfg_after_funding]
QED

Theorem sdp_remaining_one:
  sf_holes (fs ++ [g]) slots = FILTER (λx. x <> g) (sf_holes fs slots)
Proof simp[sdp_after_deposits]
QED

Theorem sdp_run_exact:
  !offers fs now. sdp_run check scope rules slots fs offers = SOME now <=>
    now = fs ++ MAP FST offers /\ ALL_DISTINCT (MAP FST offers) /\
    EVERY (λ(g,cert). MEM g (sf_holes fs slots) /\
      sdp_authorized check scope rules slots g cert) offers
Proof
  Induct >- simp[sdp_run_def,EQ_SYM_EQ] >>
  gen_tac >> Cases_on `h` >> simp[sdp_run_def,sdp_apply_def] >> rpt gen_tac >>
  simp[sdp_remaining_one,EVERY_MEM,MEM_FILTER,MEM_MAP,FORALL_PROD,EXISTS_PROD,
       APPEND_ASSOC] >> metis_tac[]
QED

Definition sdp_view_def:
  sdp_view slots fs = if sf_holes fs slots = [] then SFPaid slots
                     else SFWait slots (sf_holes fs slots)
End

(* The slots, q, row and journal describe the actual parked occurrence. All
   changes of facts at this image re-evaluate to the same labelled slots. *)
Theorem sdp_reached:
  sf_gate fs ed q row j = SFWait slots missing ==>
    missing = sf_holes fs slots /\ !now. sf_gate now ed q row j = sdp_view slots now
Proof
  Cases_on `ed` >> simp[sf_gate_def,sdp_view_def] >>
  BasicProvers.every_case_tac >> rw[] >> gvs[] >>
  BasicProvers.every_case_tac >> gvs[]
QED

Theorem sdp_parked_batch:
  sf_gate fs ed q row j = SFWait slots missing /\
  sdp_run check scope rules slots fs offers = SOME now ==>
    (sf_gate now ed q row j = SFPaid slots <=> set missing = set (MAP FST offers)) /\
    sf_holes now slots = FILTER (λg. ~MEM g (MAP FST offers)) missing
Proof
  strip_tac >> drule sdp_reached >> strip_tac >>
  fs[sdp_run_exact,sdp_view_def,sdp_after_deposits] >>
  simp[EXTENSION,FILTER_EQ_NIL,EVERY_MEM] >>
  fs[EVERY_MEM,FORALL_PROD,MEM_MAP,EXISTS_PROD] >>
  rw[] >> metis_tac[]
QED

(* Exactly one occurrence per missing fact can be funded. Every case and
   its label still reaches the caller when all Ground debts are discharged. *)
Theorem sdp_release_iff:
  sf_gate fs ed q row j = SFWait slots missing ==>
  ((?now. sdp_run check scope rules slots fs offers = SOME now /\
          sf_gate now ed q row j = SFPaid slots) <=>
   ALL_DISTINCT (MAP FST offers) /\ set (MAP FST offers) = set missing /\
   EVERY (λ(g,cert). sdp_authorized check scope rules slots g cert) offers)
Proof
  strip_tac >> imp_res_tac sdp_reached >> eq_tac >> strip_tac
  >- (imp_res_tac sdp_parked_batch >> fs[sdp_run_exact,EVERY_MEM,FORALL_PROD] >>
      metis_tac[]) >>
  qexists_tac `fs ++ MAP FST offers` >>
  `sdp_run check scope rules slots fs offers = SOME (fs ++ MAP FST offers)` by
    (simp[sdp_run_exact,EVERY_MEM,FORALL_PROD] >>
     fs[EXTENSION,MEM_MAP,EXISTS_PROD,EVERY_MEM,FORALL_PROD] >> metis_tac[]) >>
  metis_tac[sdp_parked_batch]
QED

(* Independent donations may arrive in either order at the same image and
   authority epoch. The fact journal records that order, while the reached
   family and the answer to any outstanding sibling debt are unchanged. *)
Theorem sdp_other_deposit:
  IS_SOME (sdp_apply check scope rules slots (fs ++ [h]) (g,p)) <=>
  h <> g /\ IS_SOME (sdp_apply check scope rules slots fs (g,p))
Proof rw[sdp_apply_def,sdp_remaining_one,MEM_FILTER] >> gvs[] >> metis_tac[]
QED

Theorem sdp_commuting_deposits:
  sf_gate fs ed q row j = SFWait slots missing /\
  sdp_run check scope rules slots fs [(g,p);(h,b)] = SOME after ==>
  ?other. sdp_run check scope rules slots fs [(h,b);(g,p)] = SOME other /\
          sf_gate after ed q row j = sf_gate other ed q row j /\
          after = fs ++ [g;h] /\ other = fs ++ [h;g]
Proof
  strip_tac >> imp_res_tac sdp_reached >>
  fs[sdp_run_exact] >>
  `set (fs ++ [g;h]) = set (fs ++ [h;g])` by
    (simp[EXTENSION] >> metis_tac[]) >>
  simp[sdp_view_def] >> metis_tac[sdp_bank_ext]
QED
