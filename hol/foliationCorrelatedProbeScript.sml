Theory foliationCorrelatedProbe
Ancestors foliationHistoryLanguage interactionFoliationProbe list pair

(* Each source consists of exactly two possible archives. With matching
   ports the live rows are 00 and 11; with opposite ports they are 01 and
   10. The grade identifies each port with its own clock fiber. *)
Definition fcp_archive_def:
  fcp_archive opposed bit (port:bool) = if opposed /\ port then ~bit else bit
End

Definition fcp_source_def:
  fcp_source opposed live <=> ?bit. live = fcp_archive opposed bit
End

Definition fcp_read_def:
  fcp_read live (word,port) = fh_probe (K I) I live (word,port)
End

Theorem fcp_after[simp]:
  fcp_read live (word,port) <=> live port /\ ~MEM port word
Proof simp[fcp_read_def,fh_probe_def,ifp_available_after] >> metis_tac[]
QED

Theorem fcp_source_exact:
  fcp_source opposed live <=> live T = (if opposed then ~(live F) else live F)
Proof
  simp[fcp_source_def,FUN_EQ_THM,fcp_archive_def,FORALL_BOOL]
QED

Theorem fcp_reports:
  fh_report (fcp_source opposed) fcp_read qs out <=>
    ?bit. MAP (fcp_read (fcp_archive opposed bit)) qs = out
Proof simp[fh_report_def,fcp_source_def,PULL_EXISTS]
QED

Triviality fcp_bool_exists:
  (?b:bool. P b) <=> P T \/ P F
Proof eq_tac >> strip_tac >- (Cases_on `b` >> gvs[]) >> metis_tac[]
QED

(* A port already probed always reads false. At every other port and
   prefix both booleans occur, in either source. *)
Theorem fcp_single_port:
  fh_report (fcp_source opposed) fcp_read [(word,port)] [b] <=>
  (b ==> ~MEM port word)
Proof
  simp[fcp_reports,fcp_archive_def] >>
  Cases_on `opposed` >> Cases_on `port` >> Cases_on `b` >> simp[fcp_bool_exists]
QED

(* Multiple queries must share the very same archive. At one unadvanced
   cut the allowed pairs therefore disagree between the two sources. *)
Theorem fcp_common_cut:
  fh_report (fcp_source opposed) fcp_read [([],F);([],T)] [first;second] <=>
  second = (if opposed then ~first else first)
Proof simp[fcp_reports,fcp_archive_def] >> metis_tac[]
QED

(* The distinction also survives ordinary destructive probing: inspect F,
   fire it, then inspect and fire T. Both ports have then gone dark. *)
Theorem fcp_sequential_run:
  fh_report (fcp_source opposed) fcp_read
    [([],F);([F],T);([F;T],F);([F;T],T)] out <=>
  ?first. out = [first; (if opposed then ~first else first); F; F]
Proof simp[fcp_reports,fcp_archive_def] >> metis_tac[]
QED


(* A query menu exposes a port when its prefix leaves that port available. *)
Definition fcp_exposes_def:
  fcp_exposes queries port <=> ?word. MEM (word,port) queries /\ ~MEM port word
End

Theorem fcp_match_archives:
  MAP (fcp_read (fcp_archive F b)) queries = MAP (fcp_read (fcp_archive T c)) queries <=>
    (fcp_exposes queries F ==> b = c) /\ (fcp_exposes queries T ==> b <> c)
Proof
  simp[MAP_EQ_f,FORALL_PROD,fcp_exposes_def] >>
  Cases_on `b` >> Cases_on `c` >> simp[fcp_archive_def,FORALL_BOOL] >> metis_tac[]
QED

Theorem fcp_joint_menu:
  fh_report (fcp_source F) fcp_read queries = fh_report (fcp_source T) fcp_read queries <=>
  ~(fcp_exposes queries F /\ fcp_exposes queries T)
Proof
  simp[FUN_EQ_THM,fh_report_def,fcp_source_def,PULL_EXISTS,fcp_bool_exists] >>
  Cases_on `fcp_exposes queries F` >> Cases_on `fcp_exposes queries T` >>
  map_every (fn (b,c) => mp_tac (Q.INST [`b` |-> b, `c` |-> c] fcp_match_archives))
    [(`F`,`F`),(`T`,`F`),(`F`,`T`),(`T`,`T`)] >>
  simp[] >> metis_tac[]
QED

(* One question never distinguishes these two finite rosters, but the
   pair at the initial cut prevents inclusion in either direction. *)
Theorem fcp_separates_sources:
  ~fh_includes (K T) (fcp_source opposed) fcp_read (fcp_source (~opposed)) fcp_read
Proof
  strip_tac >>
  qpat_x_assum `fh_includes _ _ _ _ _`
    (mp_tac o Q.SPECL [`[([],F);([],T)]`, `[T;~opposed]`] o REWRITE_RULE[fh_includes_def]) >>
  simp[fcp_common_cut] >> Cases_on `opposed` >> simp[]
QED
