Theory openClockView
Ancestors
  list alist option pair arithmetic

(* Keys run from the program towards the custodian. Responses run back;
   a table for one source key can identify replies, swap clock marks, or
   omit a new response. A missing table means the identity observation.
   Thus an explicitly empty table hides the entire response fiber. *)
Datatype:
  oc_chart = OCChart ((num # num) list)
              ((num # (((num # bool) # (num # bool)) list)) list)
End

Definition oc_name_def:
  oc_name (OCChart names charts) q = case ALOOKUP names q of NONE => q | SOME k => k
End

Definition oc_read_def:
  oc_read (OCChart names charts) q a =
    case ALOOKUP charts q of NONE => SOME a | SOME rows => ALOOKUP rows a
End

Definition oc_address_def:
  oc_address [] q = q /\
  oc_address (v::vs) q = oc_address vs (oc_name v q)
End

Definition oc_decode_def:
  oc_decode [] q a = SOME a /\
  oc_decode (v::vs) q a =
    case oc_decode vs (oc_name v q) a of NONE => NONE | SOME b => oc_read v q b
End

Definition oc_cut_def:
  oc_cut vs db q =
    case db (oc_address vs q) of NONE => NONE | SOME a => oc_decode vs q a
End

Theorem oc_address_comp:
  !vs ws q. oc_address (vs ++ ws) q = oc_address ws (oc_address vs q)
Proof
  Induct >> simp[oc_address_def]
QED

Theorem oc_decode_comp:
  !vs ws q a. oc_decode (vs ++ ws) q a =
    case oc_decode ws (oc_address vs q) a of NONE => NONE | SOME b => oc_decode vs q b
Proof
  Induct >> simp[oc_address_def,oc_decode_def] >> rpt gen_tac >>
  BasicProvers.every_case_tac >> gvs[]
QED

Theorem oc_cut_comp:
  !vs ws db. oc_cut (vs ++ ws) db = oc_cut vs (oc_cut ws db)
Proof
  rw[FUN_EQ_THM,oc_cut_def,oc_address_comp,oc_decode_comp] >>
  BasicProvers.every_case_tac >> gvs[]
QED

Definition oc_record_def:
  oc_record vs [] db = [] /\
  oc_record vs (q::qs) db =
    case oc_cut vs db q of NONE => oc_record vs qs db |
      SOME a => (q,a)::oc_record vs qs db
End

Theorem oc_record_lookup:
  !qs q. ALOOKUP (oc_record vs qs db) q =
     if MEM q qs then oc_cut vs db q else NONE
Proof
  Induct >> simp[oc_record_def] >> rpt gen_tac >>
  Cases_on `oc_cut vs db h` >> simp[ALOOKUP_def] >>
  Cases_on `h = q` >> gvs[]
QED

Definition oc_raw_scope_def:
  oc_raw_scope vs qs = MAP (oc_address vs) qs
End

(* Materializing the intermediate local cut requests only the addresses
   reached from the declared scope. Composition works on bags with aliases
   and duplicates, even if either stage withholds a response. *)
Theorem oc_record_ext:
  !qs. (!q. MEM q qs ==> oc_cut vs db q = oc_cut vs' db' q) ==>
    oc_record vs qs db = oc_record vs' qs db'
Proof
  Induct >> simp[oc_record_def] >> strip_tac >>
  `oc_cut vs db h = oc_cut vs' db' h` by metis_tac[] >>
  `oc_record vs qs db = oc_record vs' qs db'` by metis_tac[] >>
  Cases_on `oc_cut vs db h` >> gvs[]
QED

Theorem oc_record_comp:
  !qs ds. (!q. MEM q qs ==> MEM (oc_address vs q) ds) ==>
    oc_record (vs ++ ws) qs db = oc_record vs qs (ALOOKUP (oc_record ws ds db))
Proof
  rpt strip_tac >> irule oc_record_ext >> rpt strip_tac >>
  simp[oc_cut_comp] >>
  simp[oc_cut_def,oc_record_lookup]
QED

Theorem oc_record_exact_scope:
  oc_record (vs ++ ws) qs db =
    oc_record vs qs (ALOOKUP (oc_record ws (oc_raw_scope vs qs) db))
Proof
  irule oc_record_comp >> simp[oc_raw_scope_def,MEM_MAP] >> metis_tac[]
QED

Theorem oc_record_keys:
  !qs q. MEM q (MAP FST (oc_record vs qs db)) <=> MEM q qs /\ IS_SOME (oc_cut vs db q)
Proof
  Induct >> simp[oc_record_def] >> rpt gen_tac >>
  Cases_on `oc_cut vs db h` >> simp[] >> Cases_on `h=q` >> gvs[]
QED

Theorem oc_record_distinct:
  !qs. ALL_DISTINCT qs ==> ALL_DISTINCT (MAP FST (oc_record vs qs db))
Proof
  Induct >> simp[oc_record_def] >> strip_tac >>
  Cases_on `oc_cut vs db h` >> simp[oc_record_keys]
QED
