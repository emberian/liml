Theory sectionDisclosureBit
Ancestors presentedClockMergeSupport presentedClockMerge list pair option arithmetic

(* The caller assigns support rows to classes. Folding one class reads only
   its Boolean evidence and carries no row names, citations or aliases. *)
Definition sdb_signs_def:
  sdb_signs [] = (F,F) /\
  sdb_signs (b::bs) =
    let (no,yes) = sdb_signs bs in (~b \/ no,b \/ yes)
End

Definition sdb_reading_def:
  sdb_reading bs =
    let (no,yes) = sdb_signs bs in
    1n + (if no then 1 else 0) + (if yes then 2 else 0)
End

Theorem sdb_signs_exact:
  !bs. sdb_signs bs = (MEM F bs,MEM T bs)
Proof Induct >> simp[sdb_signs_def] >> Cases_on `h` >> simp[]
QED

Theorem sdb_reading_cases:
  sdb_reading bs <> 0 /\
  (sdb_reading bs = 1 <=> ~MEM F bs /\ ~MEM T bs) /\
  (sdb_reading bs = 2 <=> MEM F bs /\ ~MEM T bs) /\
  (sdb_reading bs = 3 <=> ~MEM F bs /\ MEM T bs) /\
  (sdb_reading bs = 4 <=> MEM F bs /\ MEM T bs)
Proof
  Cases_on `MEM F bs` >> Cases_on `MEM T bs` >>
  simp[sdb_reading_def,sdb_signs_exact]
QED

Theorem sdb_reading_exact:
  sdb_reading xs = sdb_reading ys <=> !b. MEM b xs <=> MEM b ys
Proof
  Cases_on `MEM F xs` >> Cases_on `MEM T xs` >>
  Cases_on `MEM F ys` >> Cases_on `MEM T ys` >>
  simp[sdb_reading_def,sdb_signs_exact,FORALL_BOOL]
QED

Definition sdb_local_def:
  sdb_local key (rows:('a # bool) list) =
    MAP SND (FILTER (λr. FST r = key) rows)
End

Definition sdb_disclose_def:
  sdb_disclose selected reading rows key =
    if selected /\ reading then sdb_reading (sdb_local key rows) else 0n
End

Theorem sdb_local_exact:
  MEM b (sdb_local key rows) <=> MEM (key,b) rows
Proof simp[sdb_local_def,MEM_MAP,MEM_FILTER,EXISTS_PROD]
QED

(* Withholding a class reading and granting a class with no evidence have
   distinct results. A granted class reveals exactly which signs it received,
   independently of the order, repetitions and evidence on other classes. *)
Theorem sdb_disclose_exact:
  sdb_disclose selected reading rows key = sdb_disclose selected' reading' rows' key <=>
  ((selected /\ reading) <=> (selected' /\ reading')) /\
  (selected /\ reading ==> !b. MEM (key,b) rows <=> MEM (key,b) rows')
Proof
  Cases_on `selected /\ reading` >> Cases_on `selected' /\ reading'` >>
  simp[sdb_disclose_def,sdb_reading_cases,sdb_reading_exact,sdb_local_exact]
QED

Theorem sdb_absent:
  sdb_disclose selected reading rows key = 0 <=> ~(selected /\ reading)
Proof Cases_on `selected` >> Cases_on `reading` >> simp[sdb_disclose_def,sdb_reading_cases]
QED

Theorem sdb_clock_reading:
  pcmv_bits rows ==>
  sdb_reading (MAP (λr. pcm_value r = 1) rows) = SUC (pcmv_tag rows)
Proof
  strip_tac >>
  `MEM F (MAP (λr. pcm_value r = 1) rows) <=> EXISTS (λr. pcm_value r = 0) rows`
    by (simp[MEM_MAP,EXISTS_MEM] >> fs[pcmv_bits_def] >> metis_tac[DECIDE ``0n <> 1``]) >>
  `MEM T (MAP (λr. pcm_value r = 1) rows) <=> EXISTS (λr. pcm_value r = 1) rows`
    by (simp[MEM_MAP,EXISTS_MEM] >> metis_tac[]) >>
  simp[sdb_reading_def,sdb_signs_exact,pcmv_tag_def] >> rw[] >> simp[]
QED
