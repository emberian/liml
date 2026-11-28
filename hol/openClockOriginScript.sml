Theory openClockOrigin
Ancestors
  openClockImage openClockView openImageReplay openImageExecution openImage
  frontierReplay list alist option pair

(* At a fixed receiving cut the physical event includes the physical clock
   mark. The reconstructed local mark may be different. *)
Definition oco_receipt_def:
  oco_receipt vs db (q,a) (k,b) <=>
    k = oc_address vs q /\ db k = SOME b /\ oc_decode vs q b = SOME a
End

Definition oco_origin_def:
  oco_origin vs db (q,a) =
    let k = oc_address vs q in
    case db k of NONE => NONE | SOME b =>
      if oc_decode vs q b = SOME a then SOME (k,b) else NONE
End

Definition oco_raw_prefix_def:
  oco_raw_prefix vs db [] = SOME [] /\
  oco_raw_prefix vs db (e::t) =
    OPTION_BIND (oco_origin vs db e)
      (λp. OPTION_MAP (CONS p) (oco_raw_prefix vs db t))
End

Theorem oco_event_exact:
  oco_origin vs db e = SOME p <=> oco_receipt vs db e p
Proof
  Cases_on `e` >> Cases_on `p` >> simp[oco_receipt_def,oco_origin_def] >>
  BasicProvers.every_case_tac >> gvs[] >> metis_tac[SOME_11]
QED

Theorem oco_prefix_exact:
  !t r. oco_raw_prefix vs db t = SOME r <=> LIST_REL (oco_receipt vs db) t r
Proof
  Induct >- simp[oco_raw_prefix_def] >> rpt gen_tac >> Cases_on `r` >>
  first_x_assum (fn ih => simp[oco_raw_prefix_def,GSYM oco_event_exact,GSYM ih]) >>
  Cases_on `oco_origin vs db h` >> Cases_on `oco_raw_prefix vs db t` >> simp[]
QED

Triviality oco_event_domain:
  IS_SOME (oco_origin vs db (q,a)) <=> oc_cut vs db q = SOME a
Proof
  simp[oco_origin_def,oc_cut_def] >> BasicProvers.every_case_tac >> simp[]
QED

Theorem oco_prefix_domain:
  !t. IS_SOME (oco_raw_prefix vs db t) <=> af_valid (oc_cut vs db) t
Proof
  Induct >- simp[oco_raw_prefix_def,af_valid_def] >>
  Cases_on `h` >> simp[oco_raw_prefix_def,af_valid_def] >>
  Cases_on `oco_origin vs db (q,r)` >> Cases_on `oco_raw_prefix vs db t` >>
  fs[af_valid_def,GSYM oco_event_domain]
QED

(* Cut composition factors the receipt itself, so there is no ambiguity about
   which physical occurrence, answer, or clock mark the composite retained. *)
Theorem oco_event_comp:
  oco_origin (vs ++ ws) db e =
  OPTION_BIND (oco_origin vs (oc_cut ws db) e) (oco_origin ws db)
Proof
  Cases_on `e` >>
  simp[oco_origin_def,oc_address_comp,oc_decode_comp,oc_cut_def] >>
  BasicProvers.every_case_tac >> gvs[oco_origin_def]
QED

Theorem oco_prefix_comp:
  !t. oco_raw_prefix (vs ++ ws) db t =
    OPTION_BIND (oco_raw_prefix vs (oc_cut ws db) t) (oco_raw_prefix ws db)
Proof
  Induct >> simp[oco_raw_prefix_def,oco_event_comp] >>
  Cases_on `oco_origin vs (oc_cut ws db) h` >>
  Cases_on `oco_raw_prefix vs (oc_cut ws db) t` >> simp[oco_raw_prefix_def] >>
  BasicProvers.every_case_tac >> gvs[] >> metis_tac[option_CASES]
QED

Triviality oco_load_valid:
  oi_load old new facts p r n tape = (z,pre) ==> af_valid (ALOOKUP facts) pre
Proof simp[oe_load_exact,oe_explains_def,oe_prefix_def] >> metis_tac[]
QED

Triviality oco_drive_valid:
  af_valid (ALOOKUP facts) pre /\ oi_drive new facts grants fuel p pre = (out,t) ==>
  af_valid (ALOOKUP facts) t
Proof simp[oix_exact_reach,af_valid_def] >> metis_tac[EVERY_APPEND]
QED

Theorem oco_run_valid:
  oi_run old new entry tape facts grants fuel = (out,kept) ==>
  af_valid (ALOOKUP facts) kept
Proof
  rw[oi_run_def] >> gvs[] >> TRY (simp[af_valid_def] >> NO_TAC) >>
  Cases_on `oi_load old new facts entry entry 0 tape` >> fs[] >>
  imp_res_tac oco_load_valid >> Cases_on `q` >> gvs[] >> metis_tac[oco_drive_valid]
QED

Theorem oco_image_origins:
  oc_image_run vs old new entry tape raw grants fuel = (out,kept) ==>
  ?!physical. LIST_REL (oco_receipt vs (ALOOKUP raw)) kept physical
Proof
  rw[oc_image_run_def] >> imp_res_tac oco_run_valid >>
  `af_valid (oc_cut vs (ALOOKUP raw)) kept` by
    (fs[af_valid_mem] >> metis_tac[oc_checked_fact]) >>
  `IS_SOME (oco_raw_prefix vs (ALOOKUP raw) kept)` by simp[oco_prefix_domain] >>
  Cases_on `oco_raw_prefix vs (ALOOKUP raw) kept` >>
  fs[GSYM oco_prefix_exact,EXISTS_UNIQUE_THM]
QED

Triviality oco_locality:
  !t. (!q a. MEM (q,a) t ==> db (oc_address vs q) = db' (oc_address vs q)) ==>
      oco_raw_prefix vs db t = oco_raw_prefix vs db' t
Proof
  Induct >- simp[oco_raw_prefix_def] >> Cases_on `h` >> simp[] >> strip_tac >>
  `db (oc_address vs q) = db' (oc_address vs q)` by metis_tac[] >>
  `oco_raw_prefix vs db t = oco_raw_prefix vs db' t` by metis_tac[] >>
  simp[oco_raw_prefix_def,oco_origin_def]
QED

(* The intermediate receipt tape is recoverable from the actual finite
   cut materialized for this image. Following it gives exactly the same
   physical tape as the fused run, for every termination status. *)
Theorem oco_image_origin_fusion:
  oc_image_run (vs ++ ws) old new entry tape raw grants fuel = (out,kept) ==>
  ?mid physical.
    oco_raw_prefix vs (ALOOKUP (oc_middle vs ws tape new raw)) kept = SOME mid /\
    oco_raw_prefix ws (ALOOKUP raw) mid = SOME physical /\
    oco_raw_prefix (vs ++ ws) (ALOOKUP raw) kept = SOME physical
Proof
  strip_tac >> imp_res_tac oco_image_origins >>
  `af_valid (ALOOKUP (oc_facts (vs ++ ws) tape new raw)) kept` by
    metis_tac[oc_image_run_def,oco_run_valid] >>
  `oco_raw_prefix vs (oc_cut ws (ALOOKUP raw)) kept =
   oco_raw_prefix vs (ALOOKUP (oc_middle vs ws tape new raw)) kept` by
    (irule oco_locality >> rpt strip_tac >>
     `ALOOKUP (oc_facts (vs ++ ws) tape new raw) q = SOME a` by metis_tac[af_valid_mem] >>
     `MEM q (oc_scope tape new)` by
       (fs[oc_facts_def,oc_record_lookup] >> metis_tac[NOT_NONE_SOME]) >>
     simp[oc_middle_def,oc_record_lookup,oc_raw_scope_def,MEM_MAP] >> metis_tac[]) >>
  fs[EXISTS_UNIQUE_THM,GSYM oco_prefix_exact] >>
  fs[oco_prefix_comp] >>
  Cases_on `oco_raw_prefix vs (ALOOKUP (oc_middle vs ws tape new raw)) kept` >> gvs[]
QED
