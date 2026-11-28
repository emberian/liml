Theory interactionFieldShape
Ancestors interactionFieldExpressive replyAdaptive replyProtocolObservation list pred_set option pair

Definition ifz_allowed_def:
  (ifz_allowed donors (RPADonate gift) <=> set gift SUBSET donors) /\
  (ifz_allowed donors (RPASend v) <=> T)
End

Definition ifz_custody_def:
  ifz_custody donors c fs x y <=>
    !h u. set h SUBSET donors ==>
      (MEM (x,c,u) (h ++ fs) <=> MEM (y,c,u) (h ++ fs))
End

Definition ifz_tests_def:
  ifz_tests donors r c fs x y <=>
    !g lot. set g SUBSET donors ==>
      ((MEM (r,x,lot) (g ++ fs) <=> MEM (r,y,lot) (g ++ fs)) /\
       (MEM (r,x,lot) (g ++ fs) ==> ifz_custody donors c (g ++ fs) x y))
End

Theorem ifz_tests_grow:
  set gift SUBSET donors /\ ifz_tests donors r c fs x y ==>
  ifz_tests donors r c (gift ++ fs) x y
Proof
  rewrite_tac[ifz_tests_def] >> strip_tac >> rpt gen_tac >> strip_tac >>
  qpat_x_assum ‘!g lot. _’ (qspecl_then [‘g ++ gift’,‘lot’] mp_tac) >>
  simp[APPEND_ASSOC] >> metis_tac[]
QED

Theorem ifz_custody_grow:
  set gift SUBSET donors /\ ifz_custody donors c fs x y ==>
  ifz_custody donors c (gift ++ fs) x y
Proof
  rewrite_tac[ifz_custody_def] >> strip_tac >> rpt gen_tac >> strip_tac >>
  qpat_x_assum ‘!h u. _’ (qspecl_then [‘h ++ gift’,‘u’] mp_tac) >> simp[] >> metis_tac[]
QED

Triviality ifz_s0:
  rpa_next ([x],fs) (ife_view r c ([x],fs)) (RPASend lot) =
    if MEM (r,x,lot) fs then SOME ([x;lot],fs) else NONE
Proof simp[rpa_next_def,ife_view_def,ife_depot_desc,rpo_at_def]
QED

Triviality ifz_s1:
  MEM (r,x,lot) fs ==>
  rpa_next ([x;lot],fs) (ife_view r c ([x;lot],fs)) (RPASend u) =
    if MEM (x,c,u) fs then SOME ([x;lot;u],fs) else NONE
Proof simp[rpa_next_def,ife_view_def,ife_lot_desc,rpo_at_def]
QED

Triviality ifz_s2:
  rpa_next ([x;lot;u],fs) (ife_view r c ([x;lot;u],fs)) (RPASend v) = NONE
Proof simp[rpa_next_def,ife_view_def,ife_receipt_desc,rpo_at_def] >> rw[]
QED

Triviality ifz_done:
  !ms fs. LENGTH (rpa_trace (ife_view r c) ([x;lot;u],fs) ms) =
          LENGTH (rpa_trace (ife_view r c) ([y;lot;u],fs) ms)
Proof
  Induct >> simp[rpa_trace_def] >> Cases_on ‘h’ >> simp[rpa_next_def,ifz_s2]
QED

Triviality ifz_one:
  !ms fs. EVERY (ifz_allowed donors) ms /\ ifz_custody donors c fs x y /\
          MEM (r,x,lot) fs /\ MEM (r,y,lot) fs ==>
    LENGTH (rpa_trace (ife_view r c) ([x;lot],fs) ms) =
    LENGTH (rpa_trace (ife_view r c) ([y;lot],fs) ms)
Proof
  Induct >> simp[rpa_trace_def] >> Cases_on ‘h’ >>
  simp[ifz_allowed_def] >> rpt strip_tac
  >- (simp[rpa_next_def] >> metis_tac[ifz_custody_grow,MEM_APPEND]) >>
  ‘MEM (x,c,n) fs <=> MEM (y,c,n) fs’ by
    (fs[ifz_custody_def] >> first_x_assum (qspecl_then [‘[]’,‘n’] mp_tac) >> simp[]) >>
  simp[ifz_s1] >> rw[] >> simp[ifz_done]
QED

Theorem ifz_script_sound:
  !ms fs. EVERY (ifz_allowed donors) ms /\ ifz_tests donors r c fs x y ==>
    LENGTH (rpa_trace (ife_view r c) ([x],fs) ms) =
    LENGTH (rpa_trace (ife_view r c) ([y],fs) ms)
Proof
  Induct >> simp[rpa_trace_def] >> Cases_on ‘h’ >>
  simp[ifz_allowed_def] >> rpt strip_tac
  >- (simp[rpa_next_def] >> metis_tac[ifz_tests_grow]) >>
  ‘(MEM (r,x,n) fs <=> MEM (r,y,n) fs) /\
     (MEM (r,x,n) fs ==> ifz_custody donors c fs x y)’ by
    (fs[ifz_tests_def] >> first_x_assum (qspecl_then [‘[]’,‘n’] mp_tac) >> simp[]) >>
  Cases_on ‘MEM (r,x,n) fs’ >> gvs[ifz_s0] >> metis_tac[ifz_one]
QED

Theorem ifz_script_complete:
  (!ms. EVERY (ifz_allowed donors) ms ==>
    LENGTH (rpa_trace (ife_view r c) ([x],fs) ms) =
    LENGTH (rpa_trace (ife_view r c) ([y],fs) ms)) ==>
  ifz_tests donors r c fs x y
Proof
  strip_tac >> rewrite_tac[ifz_tests_def] >> rpt gen_tac >> strip_tac >>
  ‘MEM (r,x,lot) (g ++ fs) <=> MEM (r,y,lot) (g ++ fs)’ by
    (qpat_x_assum ‘!ms. _’ (qspec_then ‘[RPADonate g; RPASend lot]’ mp_tac) >>
     asm_simp_tac bool_ss [EVERY_DEF,ifz_allowed_def] >>
     metis_tac[ife_detector_exact,ife_detector_def]) >>
  conj_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  ‘MEM (r,y,lot) (g ++ fs)’ by metis_tac[] >>
  rewrite_tac[ifz_custody_def] >> rpt gen_tac >> strip_tac >>
  qpat_x_assum ‘!ms. _’ (qspec_then ‘[RPADonate g; RPASend lot; RPADonate h; RPASend u]’ mp_tac) >>
  asm_simp_tac bool_ss [EVERY_DEF,ifz_allowed_def,ife_two_send_trace,APPEND_ASSOC] >>
  rw[] >> gvs[]
QED

Theorem ifz_all_scripts:
  (!ms. EVERY (ifz_allowed donors) ms ==>
    LENGTH (rpa_trace (ife_view r c) ([x],fs) ms) =
    LENGTH (rpa_trace (ife_view r c) ([y],fs) ms)) <=>
  ifz_tests donors r c fs x y
Proof metis_tac[ifz_script_sound,ifz_script_complete]
QED

Triviality ifz_manifest:
  ife_profile r c fs donors x = ife_profile r c fs donors y <=>
  !g lot. set g SUBSET donors ==>
    (MEM (r,x,lot) (g ++ fs) <=> MEM (r,y,lot) (g ++ fs))
Proof simp[FUN_EQ_THM,FORALL_PROD,ife_detector_exact,ife_profile_def] >> metis_tac[]
QED

Theorem ifz_custody_profile:
  ifz_custody donors c fs x y <=> ife_custody c fs donors x = ife_custody c fs donors y
Proof simp[FUN_EQ_THM,FORALL_PROD,ife_custody_def,ifz_custody_def] >> metis_tac[]
QED

(* After two different depots have been identified at the manifest field,
   no authorized singleton donation can open a previously unknown common
   lot: that singleton itself would have distinguished the depots. Thus
   downstream custody is observable precisely when a manifest is already
   available. Dormant continuations do not incur a comparison obligation. *)
Theorem ifz_contexts:
  ifz_tests donors r c fs x y <=>
  ife_profile r c fs donors x = ife_profile r c fs donors y /\
  ((?lot. MEM (r,x,lot) fs) ==> ife_custody c fs donors x = ife_custody c fs donors y)
Proof
  Cases_on `x = y` >- simp[ifz_tests_def,ifz_custody_def] >> eq_tac
  >- (disch_tac >> conj_tac >- metis_tac[ifz_manifest,ifz_tests_def] >>
      disch_then (qx_choose_then `lot` assume_tac) >> rewrite_tac[GSYM ifz_custody_profile] >>
      qpat_x_assum `ifz_tests _ _ _ _ _ _` (mp_tac o REWRITE_RULE[ifz_tests_def]) >>
      disch_then (qspecl_then [`[]`,`lot`] mp_tac) >> simp[]) >>
  strip_tac >> pure_rewrite_tac[ifz_tests_def] >> rpt gen_tac >> disch_tac >>
  conj_tac >- metis_tac[ifz_manifest] >> disch_tac >>
  `MEM (r,x,lot) fs` by metis_tac[ife_manifest_stable] >>
  `ifz_custody donors c fs x y` by metis_tac[ifz_custody_profile] >>
  metis_tac[ifz_custody_grow]
QED

(* The observer may make arbitrarily many donations, yet can never exercise
   the differing custody receipts without an admissible manifest. *)
Theorem ifz_dormant_custody:
  (r:num) <> x /\ r <> y /\ x <> y ==>
    ifz_tests {(x,(c:num),(u:num))} r c [] x y /\ ~ifz_custody {(x,c,u)} c [] x y
Proof simp[ifz_contexts,ife_fixed_profile,ifz_custody_profile,ife_custody_exact] >> metis_tac[]
QED

Theorem ifz_continuation_criterion:
  (!ms. EVERY (ifz_allowed donors) ms ==>
    LENGTH (rpa_trace (ife_view r c) ([x],fs) ms) =
    LENGTH (rpa_trace (ife_view r c) ([y],fs) ms)) <=>
  ife_profile r c fs donors x = ife_profile r c fs donors y /\
  ((?lot. MEM (r,x,lot) fs) ==> ife_custody c fs donors x = ife_custody c fs donors y)
Proof metis_tac[ifz_all_scripts,ifz_contexts]
QED

(* The identical dormant difference becomes observable if *both* depots
   gain the same manifest. The manifest observer alone still merges them. *)
Theorem ifz_manifest_reveals_custody:
  r <> x /\ r <> y /\ x <> y ==>
    let fs = [(r,x,lot);(r,y,lot)]; donors = {(x,c,u)} in
      ife_profile r c fs donors x = ife_profile r c fs donors y /\
      ~ifz_tests donors r c fs x y
Proof strip_tac >> simp[ifz_contexts,ife_fixed_profile,ife_custody_exact] >> metis_tac[]
QED
