Theory openImageReconstruction
Ancestors
  openImage frontierReplay openImageAssembler openImageReplay frontierPasting alist list option pair arithmetic

(* An unfinished capture prescribes the next request as well as a historical
   journal. Control can observe previous replies when choosing a question.
   Clock bits remain available to the terminal computation. *)
Definition oir_offer_def:
  oir_offer code pc q <=> ?cs d. oi_fetch code pc = SOME (OIAsk q cs d)
End

Definition oir_takes_def:
  oir_takes code pc t q <=>
    ?v. oi_pc code pc t = SOME v /\ oir_offer code v q
End

Definition oir_cursor_def:
  oir_cursor code pc [] = SOME pc /\
  oir_cursor code pc (a::rest) =
    case oi_fetch code pc of
      SOME (OIAsk q cs d) => oir_cursor code (oi_next cs d a) rest
    | _ => NONE
End

Definition oir_name_def:
  oir_name code entry history =
    case oir_cursor code entry history of
      NONE => NONE
    | SOME pc => case oi_fetch code pc of SOME (OIAsk q cs d) => SOME q | _ => NONE
End

Definition oir_demands_def:
  oir_demands path [] key = [(path,key)] /\
  oir_demands path ((q,a,b)::t) key =
    (path,q)::oir_demands (path ++ [a]) t key
End

Definition oir_table_def:
  oir_table samples = FLAT (MAP (λ(t,key). oir_demands [] t key) samples)
End

Definition oir_consistent_def:
  oir_consistent rows <=>
    !history a b. MEM (history,a) rows /\ MEM (history,b) rows ==> a = b
End

Theorem oir_ok_lookup:
  oir_consistent rows /\ MEM (p,k) rows ==> ALOOKUP rows p = SOME k
Proof
  simp[oir_consistent_def] >> rpt strip_tac >>
  Cases_on `ALOOKUP rows p` >> gvs[ALOOKUP_NONE,MEM_MAP,EXISTS_PROD] >>
  metis_tac[ALOOKUP_MEM]
QED

Theorem oir_cursor_append:
  !p pc rest. oir_cursor code pc (p ++ rest) =
    case oir_cursor code pc p of NONE => NONE | SOME v => oir_cursor code v rest
Proof
  Induct >> simp[oir_cursor_def] >> rpt gen_tac >>
  Cases_on `oi_fetch code pc` >> simp[] >> Cases_on `x` >> simp[]
QED

Theorem oir_advance:
  oi_advance code pc q a = SOME v ==>
    oir_offer code pc q /\ oir_cursor code pc [a] = SOME v
Proof
  Cases_on `oi_fetch code pc` >> simp[oi_advance_def] >>
  Cases_on `x` >> simp[] >> rw[] >>
  simp[oir_offer_def,oir_cursor_def]
QED

Theorem oir_at:
  oir_cursor code entry h = SOME pc /\ oir_offer code pc q ==>
    oir_name code entry h = SOME q
Proof
  rw[oir_name_def,oir_offer_def] >> gvs[]
QED

Theorem oir_accept_cons:
  oir_takes code pc ((q,a,b)::t) k <=>
    ?v. oi_advance code pc q a = SOME v /\ oir_takes code v t k
Proof
  simp[oir_takes_def,oi_pc_def] >>
  Cases_on `oi_advance code pc q a` >> simp[]
QED

(* The program itself induces a unique table of next requests on observed
   histories. Distinct archives can mention unrelated intermediate PCs. *)
Theorem oir_cursor_snoc:
  oir_cursor code entry h = SOME pc /\ oi_advance code pc q a = SOME v ==>
  oir_cursor code entry (h ++ [a]) = SOME v
Proof
  rw[oir_cursor_append] >> metis_tac[oir_advance]
QED

Theorem oir_induced:
  !t pc q h. oir_takes code pc t q /\ oir_cursor code entry h = SOME pc ==>
    !path key. MEM (path,key) (oir_demands h t q) ==> oir_name code entry path = SOME key
Proof
  Induct_on `t`
  >- (simp[oir_takes_def,oi_pc_def,oir_demands_def] >> metis_tac[oir_at,PAIR_EQ]) >>
  gen_tac >> PairCases_on `h` >> rpt gen_tac >> simp[oir_accept_cons,oir_demands_def] >>
  rpt strip_tac
  >- (gvs[] >> metis_tac[oir_advance,oir_at]) >>
  metis_tac[oir_cursor_snoc]
QED

Theorem oir_table_mem:
  MEM (path,k) (oir_table samples) <=>
    ?t q. MEM (t,q) samples /\ MEM (path,k) (oir_demands [] t q)
Proof
  simp[oir_table_def,MEM_FLAT,MEM_MAP,EXISTS_PROD] >> metis_tac[]
QED

Theorem oir_necessary:
  (!t q. MEM (t,q) samples ==> oir_takes code entry t q) ==>
    oir_consistent (oir_table samples)
Proof
  simp[oir_consistent_def,oir_table_mem] >> rpt strip_tac >>
  metis_tac[oir_induced,oir_cursor_def,SOME_11]
QED

(* The sparse assembler allocates a PC per registered reply history. Rows
   constrain only the observed transitions. Unobserved continuations use a
   shared Stop in this particular constructive completion. *)
Theorem oir_assembler_serves:
  !t path k. (!h q. MEM (h,q) (oir_demands path t k) ==> ALOOKUP rows h = SOME q) ==>
    oir_takes (oia_compile rows) (oia_addr rows path) t k
Proof
  Induct_on `t`
  >- (simp[oir_demands_def,oir_takes_def,oi_pc_def,oir_offer_def] >>
      metis_tac[oia_fetch,PAIR_EQ]) >>
  gen_tac >> PairCases_on `h` >> rpt gen_tac >> simp[oir_demands_def,oir_accept_cons] >>
  strip_tac >> qexists_tac `oia_addr rows (path ++ [h1])` >>
  conj_tac >- metis_tac[oia_advance] >> metis_tac[]
QED

Theorem oir_synthesize:
  oir_consistent (oir_table samples) /\ MEM (t,k) samples ==>
    oir_takes (oia_compile (oir_table samples)) 0 t k
Proof
  strip_tac >>
  `oir_takes (oia_compile (oir_table samples)) (oia_addr (oir_table samples) []) t k`
    by (irule oir_assembler_serves >> metis_tac[oir_table_mem,oir_ok_lookup]) >>
  gvs[oia_entry]
QED

Theorem oir_exact:
  (?code entry. oi_image_ok code entry /\
      !t q. MEM (t,q) samples ==> oir_takes code entry t q) <=>
    oir_consistent (oir_table samples)
Proof
  metis_tac[oir_necessary,oir_synthesize,oia_valid]
QED

(* This executable answer returns a control table or two contradictory
   next questions with the reply history at which they conflict. *)
Definition oir_infer_def:
  oir_infer samples =
    let rows = oir_table samples in
    case fp_conflict [rows] of NONE => INL (oia_compile rows) | SOME bad => INR bad
End

Triviality oir_conflict_none:
  fp_conflict [rows] = NONE <=> oir_consistent rows
Proof
  simp[fp_finite_effective,fp_supports_def,oir_consistent_def] >>
  eq_tac >- metis_tac[SOME_11] >>
  strip_tac >> qexists_tac `ALOOKUP rows` >>
  metis_tac[oir_ok_lookup,oir_consistent_def]
QED

Theorem oir_infer_success:
  (?code. oir_infer samples = INL code) <=>
    ?code entry. oi_image_ok code entry /\
      !t q. MEM (t,q) samples ==> oir_takes code entry t q
Proof
  simp[oir_exact,oir_infer_def,LET_THM,GSYM oir_conflict_none] >>
  Cases_on `fp_conflict [oir_table samples]` >> simp[]
QED

Theorem oir_infer_image:
  oir_infer samples = INL code ==>
    oi_image_ok code 0 /\ !t q. MEM (t,q) samples ==> oir_takes code 0 t q
Proof
  simp[oir_infer_def,LET_THM] >> Cases_on `fp_conflict [oir_table samples]` >>
  simp[] >> rw[] >> metis_tac[oia_valid,oir_synthesize,oir_conflict_none]
QED

Theorem oir_infer_conflict:
  oir_infer samples = INR (path,a,b) ==>
    a <> b /\ ?t k u m. MEM (t,k) samples /\ MEM (u,m) samples /\
       MEM (path,a) (oir_demands [] t k) /\ MEM (path,b) (oir_demands [] u m)
Proof
  simp[oir_infer_def,LET_THM] >> Cases_on `fp_conflict [oir_table samples]` >>
  simp[] >> rw[] >> gvs[] >> imp_res_tac fp_conflict_witness >>
  gvs[oir_table_mem] >> metis_tac[]
QED

(* A common code image can serve many historical cuts even when no one
   present-day fact table can authenticate all of their observations.
   Single-cut reconstruction checks these two conditions independently. *)
Definition oir_rows_def:
  oir_rows samples = FLAT (MAP FST samples)
End

Definition oir_facts_def:
  oir_facts samples = nub (oir_rows samples)
End

Theorem oir_rows_mem:
  MEM (q,a) (oir_rows samples) <=> ?t k. MEM (t,k) samples /\ MEM (q,a) t
Proof
  simp[oir_rows_def,MEM_FLAT,MEM_MAP,EXISTS_PROD] >> metis_tac[]
QED

Theorem oir_profile:
  oir_consistent (oir_rows samples) ==>
    ALL_DISTINCT (MAP FST (oir_facts samples)) /\
    !t k. MEM (t,k) samples ==> af_valid (ALOOKUP (oir_facts samples)) t
Proof
  strip_tac >> conj_tac
  >- (irule ALL_DISTINCT_MAP_INJ >> simp[oir_facts_def,MEM_nub,FORALL_PROD] >>
      fs[oir_consistent_def] >> metis_tac[]) >>
  simp[af_valid_mem] >> rpt strip_tac >> irule oir_ok_lookup >>
  fs[oir_facts_def,oir_consistent_def,MEM_nub] >> metis_tac[oir_rows_mem]
QED

Definition oir_loaded_offer_def:
  oir_loaded_offer code entry fs (t,k) <=>
    ?v. oi_load code code fs entry entry 0 t = (OILoaded v v,t) /\ oir_offer code v k
End

Theorem oir_loaded_iff:
  oir_loaded_offer code entry fs (t,k) <=>
    oir_takes code entry t k /\ af_valid (ALOOKUP fs) t
Proof
  simp[oir_loaded_offer_def,oe_loaded,oir_takes_def] >> metis_tac[]
QED

Theorem oir_common_cut:
  (?code entry fs. oi_image_ok code entry /\ ALL_DISTINCT (MAP FST fs) /\
          !t k. MEM (t,k) samples ==> oir_loaded_offer code entry fs (t,k)) <=>
    oir_consistent (oir_table samples) /\ oir_consistent (oir_rows samples)
Proof
  simp[oir_loaded_iff] >> eq_tac
  >- (rpt strip_tac
      >- metis_tac[oir_necessary] >>
      rw[oir_consistent_def] >> fs[oir_rows_mem] >> metis_tac[af_valid_mem,SOME_11]) >>
  rpt strip_tac >> qexistsl_tac [`oia_compile (oir_table samples)`,`0`,`oir_facts samples`] >>
  metis_tac[oir_profile,oir_synthesize,oia_valid]
QED

Datatype:
  oir_result = OIRImage (oi_ins list) ((num # num # bool) list)
             | OIRControl (num list # num # num)
             | OIREvidence (num # (num # bool) # (num # bool))
End

Definition oir_reconstruct_def:
  oir_reconstruct samples = case oir_infer samples of
    INR bad => OIRControl bad
  | INL code => case fp_conflict [oir_rows samples] of
        SOME bad => OIREvidence bad
      | NONE => OIRImage code (oir_facts samples)
End

Theorem oir_reconstruct_image:
  oir_reconstruct samples = OIRImage code fs ==>
    oi_image_ok code 0 /\ ALL_DISTINCT (MAP FST fs) /\
    !t k. MEM (t,k) samples ==> oir_loaded_offer code 0 fs (t,k)
Proof
  simp[oir_reconstruct_def] >> Cases_on `oir_infer samples` >> simp[] >>
  Cases_on `fp_conflict [oir_rows samples]` >> simp[] >> rw[] >>
  metis_tac[oir_profile,oir_infer_image,oir_loaded_iff,oir_conflict_none]
QED

Theorem oir_reconstruct_complete:
  (?code fs. oir_reconstruct samples = OIRImage code fs) <=>
    ?code entry fs. oi_image_ok code entry /\ ALL_DISTINCT (MAP FST fs) /\
      !t k. MEM (t,k) samples ==> oir_loaded_offer code entry fs (t,k)
Proof
  simp[oir_common_cut,GSYM oir_conflict_none,oir_reconstruct_def,oir_infer_def,LET_THM] >>
  Cases_on `fp_conflict [oir_table samples]` >>
  Cases_on `fp_conflict [oir_rows samples]` >> simp[]
QED

Theorem oir_reconstruct_control:
  oir_reconstruct samples = OIRControl (p,a,b) ==>
    a <> b /\ ?t k u m. MEM (t,k) samples /\ MEM (u,m) samples /\
       MEM (p,a) (oir_demands [] t k) /\ MEM (p,b) (oir_demands [] u m)
Proof
  simp[oir_reconstruct_def] >> Cases_on `oir_infer samples` >> simp[] >>
  Cases_on `fp_conflict [oir_rows samples]` >> simp[] >> rw[] >>
  metis_tac[oir_infer_conflict]
QED

Theorem oir_reconstruct_evidence:
  oir_reconstruct samples = OIREvidence (q,a,b) ==>
    a <> b /\ ?t k u m. MEM (t,k) samples /\ MEM (u,m) samples /\
       MEM (q,a) t /\ MEM (q,b) u
Proof
  simp[oir_reconstruct_def] >> Cases_on `oir_infer samples` >> simp[] >>
  Cases_on `fp_conflict [oir_rows samples]` >> simp[] >> rw[] >>
  gvs[] >> imp_res_tac fp_conflict_witness >> gvs[oir_rows_mem] >> metis_tac[]
QED
