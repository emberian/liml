Theory scopedOperationAllocation
Ancestors scopedOperationDispatch scopedOperationProgram residentSource residentExpr relation list alist option pair arithmetic

(* The catalog survives withdrawal. Availability and the active handler
   are separate from the ABI attached to the issuer's permanent method. *)
Datatype:
  soa_state = <| nextName : (num # num) -> num; nextEpoch : (num # num) -> num;
                 catalog : num -> (so_type # so_type) option;
                 offered : sod_op -> bool;
                 serving : (num # num) -> sod_op -> sod_handler option |>
End
Definition soa_empty_def:
  soa_empty = <| nextName := K 0; nextEpoch := K 0; catalog := K NONE;
                 offered := K F; serving := K (K NONE) |>
End
Definition soa_mint_def:
  soa_mint s i A B = SODOp i (s.nextName i) A B
End
Definition soa_publish_def:
  soa_publish s i A B = let opid = soa_mint s i A B in
    s with <| nextName := (λj. if j = i then SUC (s.nextName i) else s.nextName j);
              catalog := (λk. if k = sod_method opid then SOME (A,B) else s.catalog k);
              offered := (λq. q = opid \/ s.offered q) |>
End
Definition soa_declared_def:
  soa_declared s opid <=> s.offered opid /\ s.catalog (sod_method opid) = SOME (sod_signature opid)
End
Definition soa_binding_def:
  soa_binding s site opid = SODBinding opid site (s.nextEpoch site)
End
Definition soa_install_def:
  soa_install s site opid pre post links body =
    s with <| nextEpoch := (λi. if i = site then SUC (s.nextEpoch site) else s.nextEpoch i);
              serving := (λi q. if i = site /\ q = opid then
                   SOME (SODHandler (soa_binding s site opid) pre post links body)
                 else s.serving i q) |>
End
Definition soa_drop_def:
  soa_drop s opid = s with offered := (λq. q <> opid /\ s.offered q)
End
Definition soa_unbind_def:
  soa_unbind s site opid = s with serving := (λi q.
    if i = site /\ q = opid then NONE else s.serving i q)
End
Definition soa_cut_def:
  soa_cut s ambient = ambient with <| declared := soa_declared s; handlers := s.serving |>
End

Definition soa_step_def:
  soa_step s t <=>
    (?i A B. t = soa_publish s i A B) \/
    (?i opid pre post links body. soa_declared s opid /\ t = soa_install s i opid pre post links body) \/
    (?opid. t = soa_drop s opid) \/ (?i opid. t = soa_unbind s i opid)
End
Definition soa_wf_def:
  soa_wf s <=>
    (!i n A B. IS_SOME (s.catalog (sod_method (SODOp i n A B))) ==> n < s.nextName i) /\
    (!i opid h. s.serving i opid = SOME h ==>
      ?e. sod_bound h = SODBinding opid i e /\ e < s.nextEpoch i)
End

Theorem soa_empty_wf:
  soa_wf soa_empty
Proof simp[soa_wf_def,soa_empty_def]
QED

Theorem soa_publish_wf:
  soa_wf s ==> soa_wf (soa_publish s i A B)
Proof
  rw[soa_wf_def,soa_publish_def,soa_mint_def,sod_generative] >>
  gvs[AllCaseEqs()] >> Cases_on `i' = i` >> Cases_on `n = s.nextName i` >> gvs[] >> res_tac >> decide_tac
QED
Theorem soa_install_wf:
  soa_wf s ==> soa_wf (soa_install s i opid pre post links body)
Proof
  rw[soa_wf_def,soa_install_def,soa_binding_def,sod_bound_def] >>
  gvs[AllCaseEqs(),sod_bound_def] >> res_tac >> metis_tac[arithmeticTheory.LESS_TRANS,prim_recTheory.LESS_SUC_REFL]
QED
Theorem soa_step_wf:
  soa_wf s /\ soa_step s t ==> soa_wf t
Proof
  rw[soa_step_def] >- metis_tac[soa_publish_wf] >- metis_tac[soa_install_wf] >-
    (fs[soa_wf_def,soa_drop_def] >> metis_tac[]) >>
  fs[soa_wf_def,soa_unbind_def] >> rpt strip_tac >> gvs[AllCaseEqs()] >> metis_tac[]
QED
Theorem soa_reachable_wf:
  RTC soa_step soa_empty s ==> soa_wf s
Proof metis_tac[RTC_lifts_invariants,soa_step_wf,soa_empty_wf]
QED

Theorem soa_fresh:
  soa_wf s ==> s.catalog (sod_method (soa_mint s i A B)) = NONE
Proof
  simp[soa_wf_def,soa_mint_def] >> strip_tac >>
  Cases_on `s.catalog (sod_method (SODOp i (s.nextName i) A B))` >> simp[] >>
  first_x_assum (qspecl_then [`i`,`s.nextName i`,`A`,`B`] mp_tac) >> simp[]
QED
Theorem soa_method_abi:
  soa_declared s a /\ soa_declared s b /\ sod_method a = sod_method b ==> a = b
Proof
  strip_tac >> `sod_signature a = sod_signature b` by metis_tac[soa_declared_def,SOME_11] >>
  Cases_on `a` >> Cases_on `b` >> gvs[sod_generative,sod_signature_def]
QED
Theorem soa_catalog_step:
  soa_wf s /\ soa_step s t /\ s.catalog k = SOME sig ==> t.catalog k = SOME sig
Proof
  rw[soa_step_def,soa_publish_def,soa_install_def,soa_drop_def,soa_unbind_def] >>
  gvs[] >> IF_CASES_TAC >> gvs[] >> metis_tac[soa_fresh,NOT_SOME_NONE]
QED
Theorem soa_catalog_permanent:
  soa_wf s /\ RTC soa_step s t /\ s.catalog k = SOME sig ==> t.catalog k = SOME sig
Proof
  `!u v. (soa_wf u /\ u.catalog k = SOME sig) /\ RTC soa_step u v ==>
     (soa_wf v /\ v.catalog k = SOME sig)` by
     (ho_match_mp_tac RTC_lifts_invariants >> metis_tac[soa_step_wf,soa_catalog_step]) >> metis_tac[]
QED

Theorem soa_next_lexical:
  sod_method (soa_mint s i A B) <> sod_method (soa_mint (soa_publish s i A B) i A B) /\
  (j <> i ==> sod_method (soa_mint s i A B) <> sod_method (soa_mint s j C D)) /\
  (j <> i ==> soa_mint (soa_publish s i A B) j C D = soa_mint s j C D)
Proof simp[soa_mint_def,soa_publish_def,sod_generative]
QED

Theorem soa_installed_live:
  soa_declared s opid ==>
  sod_live (soa_cut (soa_install s i opid pre post links p) ambient)
    (soa_binding s i opid) (SODHandler (soa_binding s i opid) pre post links p)
Proof simp[sod_live_def,soa_cut_def,soa_binding_def,soa_install_def,sod_bound_def,
           sod_site_def,sod_name_def,soa_declared_def]
QED
Theorem soa_independent_install:
  i <> j \/ a <> b ==>
  (soa_install s i a pre post links p).serving j b = s.serving j b
Proof simp[soa_install_def] >> metis_tac[]
QED
Theorem soa_install_invalidates:
  soa_wf s /\ s.serving i opid = SOME prior ==>
  ~sod_open route (soa_cut (soa_install s i opid pre post links p) ambient)
      stack caller names alias A B arg (sod_bound prior) h past q out
Proof
  simp[soa_wf_def] >> rpt strip_tac >>
  `?e. sod_bound prior = SODBinding opid i e /\ e < s.nextEpoch i` by metis_tac[] >>
  gvs[sod_open_def,sod_live_def,soa_cut_def,soa_install_def,sod_site_def,sod_name_def,
      sod_bound_def,soa_binding_def]
QED
Theorem soa_withdrawn_open:
  ~sod_open route (soa_cut (soa_drop s opid) ambient) stack caller names alias A B arg
      (SODBinding opid site e) h past q out
Proof simp[sod_open_def,sod_live_def,soa_cut_def,soa_drop_def,soa_declared_def,sod_name_def]
QED

(* Lexical source forms run after their grant, ABI and capture checks.
   A caller supplies the install check on the fully materialised handler.
   The observation may execute a resident body before it selects a form. *)
Datatype:
  soa_ref = SOADecl sod_op | SOACall sod_binding
End
Datatype:
  soa_form = SOADone
           | SOALet num so_type so_type soa_form
           | SOAInstall num num (num list) (num list) ((num # sod_binding) list) so_program soa_form
           | SOAChoose so_program soa_form soa_form
End
Definition soa_run_def:
  soa_run grant allow observe site names s SOADone = SOME (s,names) /\
  soa_run grant allow observe site names s (SOALet alias A B k) =
    (let opid = soa_mint s site A B in
     if grant opid then soa_run grant allow observe site ((alias,SOADecl opid)::names)
                             (soa_publish s site A B) k else NONE) /\
  soa_run grant allow observe site names s (SOAInstall input alias pre post links body k) =
    (case ALOOKUP names input of SOME (SOADecl opid) =>
      (let b = soa_binding s site opid in
       if soa_declared s opid /\ allow (SODHandler b pre post links body)
       then soa_run grant allow observe site ((alias,SOACall b)::names)
                    (soa_install s site opid pre post links body) k else NONE)
     | _ => NONE) /\
  soa_run grant allow observe site names s (SOAChoose test yes no) =
    (case observe s names test of NONE => NONE | SOME take =>
      if take then soa_run grant allow observe site names s yes
              else soa_run grant allow observe site names s no)
End
Definition soa_native_def:
  soa_native eval cells rows replies (s:soa_state) (names:(num # soa_ref) list) p =
    case so_run_with eval cells rows replies p of
        SOValue SOBool n => if n = 0 then SOME F else if n = 1 then SOME T else NONE
      | _ => NONE
End

Theorem soa_choose_return:
  so_run_with eval cells rows replies test = SOValue SOBool (if bit then 1 else 0) ==>
  soa_run grant allow (soa_native eval cells rows replies) site names s (SOAChoose test yes no) =
    soa_run grant allow (soa_native eval cells rows replies) site names s (if bit then yes else no)
Proof Cases_on `bit` >> simp[soa_run_def,soa_native_def]
QED

Theorem soa_conditional_mint:
  so_run_with eval cells rows replies test = SOValue SOBool (if bit then 1 else 0) /\
  grant (soa_mint s site A B) ==>
  soa_run grant allow (soa_native eval cells rows replies) site names s
     (SOAChoose test (SOALet alias A B SOADone) SOADone) =
    if bit then SOME (soa_publish s site A B, (alias,SOADecl (soa_mint s site A B))::names)
           else SOME (s,names)
Proof Cases_on `bit` >> simp[soa_run_def,soa_native_def]
QED

Theorem soa_shadowed_declarations:
  grant (soa_mint s site A B) /\ grant (soa_mint (soa_publish s site A B) site A B) ==>
  ?s' fresh old.
    soa_run grant allow observe site names s (SOALet alias A B (SOALet alias A B SOADone)) =
      SOME (s',(alias,SOADecl fresh)::(alias,SOADecl old)::names) /\
    ALOOKUP ((alias,SOADecl fresh)::(alias,SOADecl old)::names) alias = SOME (SOADecl fresh) /\
    sod_method fresh <> sod_method old /\ soa_declared s' old /\ soa_declared s' fresh
Proof
  simp[soa_run_def,ALOOKUP_def,soa_declared_def,soa_mint_def,soa_publish_def,
       sod_signature_def,sod_generative]
QED

Theorem soa_run_reachable:
  !src names s t out. soa_run grant allow observe site names s src = SOME(t,out) ==> RTC soa_step s t
Proof
  Induct >> rpt gen_tac >> simp[soa_run_def,AllCaseEqs()] >> rpt strip_tac >> gvs[] >>
  metis_tac[soa_step_def,RTC_RULES]
QED

Definition soa_test_cell_def:
  soa_test_cell = SOReturn SOBool (SOExpr 0 [SOCell 0])
End
Theorem soa_test_cell_returns:
  so_run_with so_terms [if bit then 1 else 0] [] [] soa_test_cell =
    SOValue SOBool (if bit then 1 else 0)
Proof Cases_on `bit` >> EVAL_TAC
QED
Theorem soa_observed_allocation:
  soa_run (K T) allow (soa_native so_terms [if bit then 1 else 0] [] [])
    site names s (SOAChoose soa_test_cell (SOALet alias A B SOADone) SOADone) =
  if bit then SOME (soa_publish s site A B,(alias,SOADecl (soa_mint s site A B))::names)
         else SOME(s,names)
Proof metis_tac[soa_conditional_mint,soa_test_cell_returns,combinTheory.K_THM]
QED

Theorem soa_published_declared:
  soa_declared (soa_publish s i A B) (soa_mint s i A B)
Proof simp[soa_declared_def,soa_publish_def,soa_mint_def,sod_signature_def]
QED

(* Both occurrences refer to the newly evaluated declaration in the same
   lexical slot. On the false branch neither counter nor binding changes. *)
Theorem soa_observed_installation:
  let opid = soa_mint s i A B; published = soa_publish s i A B;
      b = soa_binding published i opid in
  soa_run (K T) (K T) (soa_native so_terms [if bit then 1 else 0] [] []) i names s
    (SOAChoose soa_test_cell
      (SOALet alias A B (SOAInstall alias alias pre post links body SOADone)) SOADone) =
  if bit then SOME (soa_install published i opid pre post links body,
                    (alias,SOACall b)::(alias,SOADecl opid)::names)
         else SOME (s,names)
Proof
  Cases_on `bit` >> simp[soa_run_def,soa_native_def,
    SIMP_RULE (srw_ss()) [] (Q.INST [`bit` |-> `T`] soa_test_cell_returns),
    SIMP_RULE (srw_ss()) [] (Q.INST [`bit` |-> `F`] soa_test_cell_returns),
    ALOOKUP_def,soa_published_declared]
QED

Definition soa_retired_def:
  soa_retired s i opid e <=>
    e < s.nextEpoch i /\ !h. s.serving i opid = SOME h ==> sod_bound h <> SODBinding opid i e
End
Theorem soa_epoch_retired:
  s.serving i opid = SOME h /\ sod_bound h = SODBinding opid i e /\ soa_wf s ==>
  soa_retired (soa_unbind s i opid) i opid e /\
  soa_retired (soa_install s i opid pre post links body) i opid e
Proof
  strip_tac >>
  `?k. sod_bound h = SODBinding opid i k /\ k < s.nextEpoch i` by metis_tac[soa_wf_def] >>
  `e < s.nextEpoch i` by gvs[] >>
  simp[soa_retired_def,soa_unbind_def,soa_install_def,soa_binding_def,sod_bound_def] >>
  decide_tac
QED
Theorem soa_retired_step:
  soa_retired s i opid e /\ soa_step s t ==> soa_retired t i opid e
Proof
  rw[soa_step_def] >>
  gvs[soa_retired_def,soa_publish_def,soa_install_def,soa_drop_def,soa_unbind_def] >>
  rpt strip_tac >> gvs[AllCaseEqs(),soa_binding_def,sod_bound_def] >>
  BasicProvers.every_case_tac >> gvs[soa_binding_def,sod_bound_def] >> res_tac >> decide_tac
QED
Theorem soa_retired_forever:
  soa_retired s i opid e /\ RTC soa_step s t ==> soa_retired t i opid e
Proof
  `!u v. soa_retired u i opid e /\ RTC soa_step u v ==> soa_retired v i opid e`
    by (ho_match_mp_tac RTC_lifts_invariants >> metis_tac[soa_retired_step]) >>
  metis_tac[]
QED
Theorem soa_retired_no_replay:
  soa_retired s i opid e /\ RTC soa_step s t ==>
  ~sod_open route (soa_cut t ambient) stack caller names alias A B arg (SODBinding opid i e) h past q out
Proof
  strip_tac >> drule_all soa_retired_forever >>
  simp[soa_retired_def,sod_open_def,sod_live_def,soa_cut_def,sod_site_def,sod_name_def] >>
  metis_tac[]
QED

Definition soa_withdrawn_def:
  soa_withdrawn s opid <=> soa_wf s /\ ~s.offered opid /\ IS_SOME (s.catalog (sod_method opid))
End
Theorem soa_withdraw_step:
  soa_withdrawn s opid /\ soa_step s t ==> soa_withdrawn t opid
Proof
  strip_tac >>
  `soa_wf s /\ ~s.offered opid /\ ?ab. s.catalog (sod_method opid) = SOME ab`
    by fs[soa_withdrawn_def,IS_SOME_EXISTS] >>
  `soa_wf t /\ t.catalog (sod_method opid) = SOME ab` by metis_tac[soa_step_wf,soa_catalog_step] >>
  simp[soa_withdrawn_def] >> gvs[soa_step_def,soa_publish_def,soa_install_def,soa_drop_def,soa_unbind_def] >>
  metis_tac[soa_fresh,NOT_SOME_NONE]
QED
Theorem soa_withdrawn_forever:
  soa_wf s /\ soa_declared s opid /\ RTC soa_step (soa_drop s opid) t ==> ~soa_declared t opid
Proof
  `!u v. soa_withdrawn u opid /\ RTC soa_step u v ==> soa_withdrawn v opid` by
    (ho_match_mp_tac RTC_lifts_invariants >> metis_tac[soa_withdraw_step]) >>
  strip_tac >>
  `soa_withdrawn (soa_drop s opid) opid` by
    (fs[soa_withdrawn_def,soa_wf_def,soa_declared_def,soa_drop_def] >> metis_tac[]) >>
  metis_tac[soa_withdrawn_def,soa_declared_def]
QED

(* A declaration shadowing an older callable name hides that binding.
   Dispatch receives only the callable part of the present lexical scope. *)
Definition soa_links_def:
  soa_links [] = [] /\
  soa_links ((k,SOADecl opid)::xs) = ADELKEY k (soa_links xs) /\
  soa_links ((k,SOACall b)::xs) = (k,b)::soa_links xs
End
Theorem soa_links_lookup:
  !names. ALOOKUP (soa_links names) k = SOME b <=> ALOOKUP names k = SOME (SOACall b)
Proof
  Induct >> simp[soa_links_def,ALOOKUP_def] >> gen_tac >> PairCases_on `h` >>
  Cases_on `h1` >> simp[soa_links_def,ALOOKUP_ADELKEY,ALOOKUP_def] >> rw[]
QED

(* A routed computation can supply the guard as well. The claimed bit
   must be the result of the exact checked receipt tree and journal.
   cuts s describes the cuts actually served during this execution. *)
Definition soa_receipted_def:
  soa_receipted eval route admit cuts caller cells rows evidence s names test =
    case evidence s names test of NONE => NONE | SOME (bit,receipts,journal) =>
      if sod_exec eval route admit (cuts s) [] caller (soa_links names) cells rows test
                  SOBool (if bit then 1 else 0) receipts journal
      then SOME bit else NONE
End
Theorem soa_receipted_exact:
  soa_receipted eval route admit cuts caller cells rows evidence s names test = SOME bit <=>
  ?receipts journal. evidence s names test = SOME(bit,receipts,journal) /\
    sod_exec eval route admit (cuts s) [] caller (soa_links names) cells rows test
             SOBool (if bit then 1 else 0) receipts journal
Proof simp[soa_receipted_def,AllCaseEqs(),EXISTS_PROD] >> metis_tac[]
QED
Theorem soa_allocate_after_dispatch:
  evidence s names test = SOME(bit,receipts,journal) /\
  sod_exec eval route admit (cuts s) [] caller (soa_links names) cells rows test
           SOBool (if bit then 1 else 0) receipts journal /\ grant (soa_mint s caller A B) ==>
  soa_run grant allow (soa_receipted eval route admit cuts caller cells rows evidence)
    caller names s (SOAChoose test (SOALet alias A B SOADone) SOADone) =
    if bit then SOME (soa_publish s caller A B,(alias,SOADecl (soa_mint s caller A B))::names)
           else SOME(s,names)
Proof Cases_on `bit` >> simp[soa_run_def,soa_receipted_def]
QED

Theorem soa_counters_step:
  soa_step s t ==> s.nextName i <= t.nextName i /\ s.nextEpoch i <= t.nextEpoch i
Proof rw[soa_step_def] >> simp[soa_publish_def,soa_install_def,soa_drop_def,soa_unbind_def] >>
      BasicProvers.every_case_tac >> simp[]
QED
Theorem soa_counters_monotone:
  !s t. RTC soa_step s t ==> s.nextName i <= t.nextName i /\ s.nextEpoch i <= t.nextEpoch i
Proof ho_match_mp_tac RTC_INDUCT >> simp[] >> metis_tac[soa_counters_step,LESS_EQ_TRANS]
QED

Theorem soa_sibling_declarations:
  i <> j ==>
  let a = soa_mint s i A B; b = soa_mint s j C D;
      both = soa_publish (soa_publish s i A B) j C D in
  sod_method a <> sod_method b /\ soa_declared both a /\ soa_declared both b
Proof simp[soa_mint_def,soa_publish_def,soa_declared_def,sod_generative,sod_signature_def] >>
      metis_tac[]
QED

(* A grant for this binding and its actual outbound route suffices to open
   the freshly installed handler. No prior rows or stacked obligations are
   needed for this first performance. *)
Theorem soa_open_minted:
  let opid = soa_mint s i A B; pub = soa_publish s i A B; b = soa_binding pub i opid;
      ready = soa_install pub i opid pre post links body;
      q = sod_question caller (ambient.serial caller) b arg in
  ambient.knows caller b /\ ambient.allowed F caller i b /\
  ambient.channels F caller i = SOME r /\ ambient.permitted r /\ ambient.prior r = NONE ==>
  sod_open sod_event (soa_cut ready ambient) [] caller ((alias,b)::names) alias A B arg b
    (SODHandler b pre post links body) [] q (SODTransit caller i r n (sod_packet q []))
Proof
  simp[sod_open_def,sod_routed_exact,sod_suspended_def,sod_share_def,sod_rows_def,ALOOKUP_def,
       soa_cut_def,sod_live_def,soa_binding_def,soa_publish_def,soa_install_def,
       soa_mint_def,soa_declared_def,sod_name_def,sod_site_def,sod_bound_def,sod_signature_def]
QED
