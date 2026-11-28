Theory holeFutureCuts
Ancestors holeDonation replyProtocolObservation list rich_list pred_set pair option

Triviality hfd_filter:
  !ds. FILTER (λf. ~MEM f (gift ++ base)) ds =
    FILTER (λf. ~MEM f gift) (FILTER (λf. ~MEM f base) ds)
Proof Induct >> simp[] >> gen_tac >> Cases_on `MEM h base` >> Cases_on `MEM h gift` >> simp[]
QED

Theorem hd_residue_compose:
  !d. hd_residue (gift ++ base) d = hd_residue gift (hd_residue base d)
Proof Cases >> simp[hd_residue_def] >> PairCases_on `x` >> simp[hd_residue_def,hfd_filter]
QED

Theorem hd_residue_identity[simp]:
  !d. hd_residue [] d = d
Proof Cases >> simp[hd_residue_def] >> PairCases_on `x` >> simp[hd_residue_def,FILTER_T,ETA_THM]
QED

Theorem hd_residue_extensional:
  !d. set first = set second ==> hd_residue first d = hd_residue second d
Proof
  Cases >> simp[hd_residue_def] >> PairCases_on `x` >> simp[hd_residue_def,EXTENSION] >>
  strip_tac >> AP_THM_TAC >> AP_TERM_TAC >> simp[FUN_EQ_THM]
QED
