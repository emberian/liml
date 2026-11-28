Theory openClockImage
Ancestors
  openClockView openClockDescent openImageReplay openImage frontierReplay alist
  list option pair arithmetic

Definition oc_asks_def:
  oc_asks [] = [] /\
  oc_asks (OIAsk q arms fallback :: code) = q :: oc_asks code /\
  oc_asks (OIStop x y z :: code) = oc_asks code /\
  oc_asks (OIPut g x y z :: code) = oc_asks code
End

(* Replay consults archived questions, and future execution can ask only a
   question in the revised image. Both programs themselves stay resident. *)
Definition oc_scope_def:
  oc_scope tape new = nub (MAP FST tape ++ oc_asks new)
End

Definition oc_facts_def:
  oc_facts vs tape new raw = oc_record vs (oc_scope tape new) (ALOOKUP raw)
End

Definition oc_image_run_def:
  oc_image_run vs old new entry tape raw grants fuel =
    oi_run old new entry tape (oc_facts vs tape new raw) grants fuel
End

Theorem oc_facts_lookup:
  ALOOKUP (oc_facts vs tape new raw) q =
    if MEM q (MAP FST tape) \/ MEM q (oc_asks new) then oc_cut vs (ALOOKUP raw) q else NONE
Proof simp[oc_facts_def,oc_scope_def,oc_record_lookup]
QED

Theorem oc_checked_fact:
  ALOOKUP (oc_facts vs tape new raw) q = SOME a ==> oc_cut vs (ALOOKUP raw) q = SOME a
Proof rw[oc_facts_lookup] >> gvs[]
QED

Theorem oc_facts_distinct:
  ALL_DISTINCT (MAP FST (oc_facts vs tape new raw))
Proof simp[oc_facts_def,oc_scope_def,oc_record_distinct]
QED

Definition oc_middle_def:
  oc_middle vs ws tape new raw =
    oc_record ws (nub (oc_raw_scope vs (oc_scope tape new))) (ALOOKUP raw)
End

Theorem oc_middle_distinct:
  ALL_DISTINCT (MAP FST (oc_middle vs ws tape new raw))
Proof simp[oc_middle_def,oc_record_distinct]
QED

Theorem oc_facts_fusion:
  oc_facts (vs ++ ws) tape new raw = oc_facts vs tape new (oc_middle vs ws tape new raw)
Proof
  simp[oc_facts_def,oc_middle_def] >> irule oc_record_comp >>
  simp[oc_raw_scope_def,MEM_MAP] >> metis_tac[]
QED

Theorem oc_image_fusion:
  oc_image_run (vs ++ ws) old new entry tape raw grants fuel =
    oc_image_run vs old new entry tape (oc_middle vs ws tape new raw) grants fuel
Proof simp[oc_image_run_def,oc_facts_fusion]
QED

Theorem oc_valid:
  af_valid (ALOOKUP (oc_facts vs tape new raw)) tape <=> af_valid (oc_cut vs (ALOOKUP raw)) tape
Proof
  PURE_REWRITE_TAC [af_valid_mem] >> eq_tac >> rpt strip_tac
  >- metis_tac[oc_checked_fact]
  >> `MEM q (MAP FST tape)` by (simp[MEM_MAP] >> metis_tac[FST]) >>
  simp[oc_facts_lookup]
QED

Theorem oc_replay_exact:
  oi_load old new (oc_facts vs tape new raw) p r n tape = (OILoaded u v,tape) <=>
  oi_pc old p tape = SOME u /\ oi_pc new r tape = SOME v /\
  (!q a. MEM (q,a) tape ==> ?b. ALOOKUP raw (oc_address vs q) = SOME b /\ oc_decode vs q b = SOME a)
Proof
  simp[oe_loaded,oc_valid,af_valid_mem,oc_cut_def] >>
  metis_tac[option_CASES,option_case_def,NOT_NONE_SOME]
QED

Theorem oc_cut_descent:
  oc_cut vs db = ocd_view (oc_address vs) (oc_decode vs) db
Proof
  simp[FUN_EQ_THM,oc_cut_def,ocd_view_def] >> qx_gen_tac `q` >> Cases_on `db (oc_address vs q)` >> simp[]
QED

(* One recipient answer must support every archived observation at an aliased
   address. This characterizes unmodified, native replay of the edited image
   among all unambiguous physical tables drawn from the offered inventory. *)
Theorem oc_image_descent:
  oi_pc old p tape = SOME u /\ oi_pc new r tape = SOME v ==>
  ((?rows. ocd_solve (oc_address vs) (oc_decode vs) offered tape = INR rows) <=>
   ?raw. ocd_allowed (oc_address vs) offered tape (ALOOKUP raw) /\ ALL_DISTINCT (MAP FST raw) /\
     oi_load old new (oc_facts vs tape new raw) p r n tape = (OILoaded u v,tape))
Proof
  strip_tac >> simp[oe_loaded,oc_valid,oc_cut_descent] >>
  metis_tac[ocd_solve_sound,ocd_solve_complete,ocd_solve_domain]
QED
