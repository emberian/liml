Theory generativeDemandCut
Ancestors generativeDemand dependentFrameDemand list pair pred_set

(* Only a well-formed invocation of the installed read method consults
   a grant. Its site, key and warrant all come from the pending state. *)
Definition gd_required_def:
  gd_required (GDRead c parent env k w y n) (tag,raw,unit) =
    (if tag = 1n /\ raw = 0n /\ unit = 0n then [(c,k,w)] else []) /\
  gd_required _ _ = []
End

Definition gd_transcript_def:
  gd_transcript s [] = (s,[]) /\
  gd_transcript s (e::es) =
    let here = gd_required s e in
    let rest = gd_transcript (gd_step here s e) es in
      (FST rest, here ++ SND rest)
End

Definition gd_quote_def:
  gd_quote fs s es = df_missing fs (SND (gd_transcript s es))
End

Theorem gd_transcript_revoked[simp]:
  !es. gd_transcript GDRevoked es = (GDRevoked,[])
Proof Induct >> simp[gd_transcript_def,gd_required_def,LET_THM] >>
  gen_tac >> PairCases_on `h` >> simp[gd_step_def]
QED

Theorem gd_transcript_bad[simp]:
  !es. gd_transcript GDBad es = (GDBad,[])
Proof Induct >> simp[gd_transcript_def,gd_required_def,LET_THM] >>
  gen_tac >> PairCases_on `h` >> simp[gd_step_def]
QED

Theorem gd_required_read:
  MEM f (gd_required s e) <=>
  e = (1,0,0) /\
  ?c parent env k w y n. s = GDRead c parent env k w y n /\ f = (c,k,w)
Proof
  PairCases_on `e` >> Cases_on `s` >> rw[gd_required_def] >> gvs[]
QED

Triviality gd_step_covered:
  EVERY (λf. MEM f fs) (gd_required s e) ==>
  gd_step fs s e = gd_step (gd_required s e) s e
Proof
  PairCases_on `e` >> Cases_on `s` >> rw[gd_required_def,gd_step_def] >> gvs[]
QED

Triviality gd_step_uncovered:
  ~EVERY (λf. MEM f fs) (gd_required s e) ==> gd_step fs s e = GDRevoked
Proof
  PairCases_on `e` >> Cases_on `s` >> rw[gd_required_def,gd_step_def] >> gvs[]
QED

(* The fully paid traversal determines both the state and the exact
   history of read calls. A missing earlier grant absorbs every suffix,
   even if the suffix would eventually have been malformed. *)
Theorem gd_replay_transcript:
  !es s. gd_replay fs s es =
    if EVERY (λf. MEM f fs) (SND (gd_transcript s es))
    then FST (gd_transcript s es) else GDRevoked
Proof
  Induct >- simp[gd_replay_def,gd_transcript_def] >>
  rpt gen_tac >> Cases_on `EVERY (λf. MEM f fs) (gd_required s h)`
  >- (drule_then assume_tac gd_step_covered >>
      simp[gd_replay_def,gd_transcript_def,LET_THM,EVERY_APPEND]) >>
  drule_then assume_tac gd_step_uncovered >>
  simp[gd_replay_def,gd_transcript_def,LET_THM,EVERY_APPEND]
QED

Theorem gd_transcript_append:
  !es s. gd_transcript s (es ++ more) =
    (FST (gd_transcript (FST (gd_transcript s es)) more),
     SND (gd_transcript s es) ++ SND (gd_transcript (FST (gd_transcript s es)) more))
Proof Induct >> simp[gd_transcript_def,LET_THM,APPEND_ASSOC]
QED

Triviality gd_transcript_origin:
  !es s. MEM f (SND (gd_transcript s es)) ==>
    ?pre e post. es = pre ++ e::post /\
      MEM f (gd_required (FST (gd_transcript s pre)) e)
Proof
  Induct >- simp[gd_transcript_def] >>
  rpt gen_tac >> simp[gd_transcript_def,LET_THM,MEM_APPEND] >> strip_tac
  >- (qexists_tac `[]` >> simp[gd_transcript_def]) >>
  first_x_assum drule >> strip_tac >>
  qexists_tac `h::pre` >> simp[gd_transcript_def,LET_THM] >> metis_tac[]
QED

Theorem gd_transcript_reads:
  MEM f (SND (gd_transcript s es)) <=>
  ?pre post c parent env k w y n.
    es = pre ++ (1,0,0)::post /\
    FST (gd_transcript s pre) = GDRead c parent env k w y n /\ f = (c,k,w)
Proof
  eq_tac >- metis_tac[gd_transcript_origin,gd_required_read] >>
  strip_tac >> gvs[gd_transcript_append,gd_transcript_def,LET_THM,gd_required_def,MEM_APPEND]
QED

Theorem gd_quote_member:
  MEM f (gd_quote fs s es) <=> MEM f (SND (gd_transcript s es)) /\ ~MEM f fs
Proof simp[gd_quote_def,df_missing_mem]
QED

Theorem gd_quote_distinct:
  ALL_DISTINCT (gd_quote fs s es)
Proof simp[gd_quote_def,df_missing_distinct]
QED

Theorem gd_quote_empty:
  gd_quote fs s es = [] <=> EVERY (λf. MEM f fs) (SND (gd_transcript s es))
Proof simp[gd_quote_def,df_missing_empty,EVERY_MEM,SUBSET_DEF]
QED

Theorem gd_quote_least:
  gd_quote (extra ++ fs) s es = [] <=> set (gd_quote fs s es) SUBSET set extra
Proof simp[gd_quote_def,df_missing_least]
QED

Theorem gd_quote_append:
  set (gd_quote fs s (es ++ more)) =
  set (gd_quote fs s es) UNION set (gd_quote fs (FST (gd_transcript s es)) more)
Proof simp[EXTENSION,gd_quote_member,gd_transcript_append,MEM_APPEND] >> metis_tac[]
QED

Theorem gd_cut_recheck:
  gd_replay old s es <> GDRevoked ==>
  gd_replay fs s es =
    if gd_quote fs s es = [] then gd_replay old s es else GDRevoked
Proof
  simp[gd_replay_transcript,gd_quote_empty] >> rpt IF_CASES_TAC >> simp[]
QED

Definition gd_active_def:
  gd_active s <=> s <> GDBad /\ s <> GDRevoked
End

Theorem gd_active_cut:
  gd_active (gd_replay old s es) ==>
  ((gd_active (gd_replay fs s es) <=> gd_quote fs s es = []) /\
   (gd_replay fs s es = gd_replay old s es <=> gd_quote fs s es = []) /\
   (gd_replay fs s es = GDRevoked <=> gd_quote fs s es <> []))
Proof
  strip_tac >>
  `gd_replay fs s es =
    if gd_quote fs s es = [] then gd_replay old s es else GDRevoked`
    by metis_tac[gd_active_def,gd_cut_recheck] >>
  Cases_on `gd_quote fs s es = []` >> fs[gd_active_def]
QED

(* Every debt at a new cut names a grant the earlier accepting recipient
   actually held, regardless of its table's order or multiplicity. *)
Theorem gd_quote_previously_paid:
  gd_replay old s es <> GDRevoked ==>
  set (gd_quote fs s es) SUBSET set old
Proof
  Cases_on `EVERY (λf. MEM f old) (SND (gd_transcript s es))`
  >- (fs[EVERY_MEM,SUBSET_DEF,gd_quote_member] >> metis_tac[]) >>
  simp[gd_replay_transcript]
QED

Theorem gd_active_donation:
  gd_active (gd_replay old s es) ==>
  (gd_active (gd_replay (extra ++ fs) s es) <=> set (gd_quote fs s es) SUBSET set extra)
Proof metis_tac[gd_active_cut,gd_quote_least]
QED
