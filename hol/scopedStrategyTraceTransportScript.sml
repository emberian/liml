Theory scopedStrategyTraceTransport
Ancestors scopedStrategyQueries scopedOperationProgram rich_list list option pair combin

(* Recompute only the answer. The address contains the token ordinal, the
   typed query and its argument, which may depend on earlier answers. *)
Definition sst_entry_def:
  sst_entry view (SSQEntry i q arg old) =
    SSQEntry i q arg (ssq_answer view q arg)
End
Definition sst_matches_def:
  sst_matches view e <=> sst_entry view e = e
End
Definition sst_refresh_def:
  sst_refresh view SSQFault = SSQFault /\
  sst_refresh view (SSQGrade b k) = SSQGrade b k /\
  sst_refresh view (SSQAwait e saved ev tail) =
    SSQAwait (sst_entry view e) saved ev tail
End

Theorem sst_refresh_compose[simp]:
  sst_entry v (sst_entry u e) = sst_entry v e /\
  sst_refresh v (sst_refresh u st) = sst_refresh v st
Proof
  conj_tac >- (Cases_on `e` >> simp[sst_entry_def]) >>
  Cases_on `st` >> simp[sst_refresh_def] >> Cases_on `s` >> simp[sst_entry_def]
QED

Triviality sst_observe:
  ssq_observe aliases v owner result =
    sst_refresh v (ssq_observe aliases u owner result)
Proof
  Cases_on `result` >> simp[ssq_observe_def,sst_refresh_def] >>
  BasicProvers.every_case_tac >> simp[sst_refresh_def,sst_entry_def]
QED

Triviality sst_after_reply:
  ssq_advance aliases v owner e saved ev tail =
    sst_refresh v (ssq_advance aliases u owner e saved ev tail)
Proof Cases_on `e` >> simp[ssq_advance_def] >> metis_tac[sst_observe]
QED

Theorem sst_replay_transport:
  !h st out. ssq_replay aliases u owner h st = SOME out ==>
    ssq_replay aliases v owner h (sst_refresh v st) =
      if EVERY (sst_matches v) h then SOME (sst_refresh v out) else NONE
Proof
  Induct >> simp[ssq_replay_def] >> rpt gen_tac >> Cases_on `st` >>
  simp[ssq_replay_def,sst_refresh_def] >> strip_tac >>
  gvs[AllCaseEqs()] >> Cases_on `sst_matches v h'` >>
  gvs[sst_matches_def] >> metis_tac[sst_after_reply]
QED

Theorem sst_inspect_transport:
  ssq_inspect aliases u owner cells p h = SOME st ==>
    ssq_inspect aliases v owner cells p h =
      if EVERY (sst_matches v) h then SOME (sst_refresh v st) else NONE
Proof simp[ssq_inspect_def] >> metis_tac[sst_replay_transport,sst_observe]
QED

(* Only cells actually consulted by the strategy matter. The same source
   and lexical input cells are fixed; the unconsulted view can change freely. *)
Triviality sst_entries_agree:
  EVERY (sst_matches u) h ==>
  (EVERY (sst_matches v) h <=>
   !i q arg answer. MEM (SSQEntry i q arg answer) h ==>
                    ssq_answer v q arg = ssq_answer u q arg)
Proof
  Induct_on `h` >> simp[] >> Cases >> simp[sst_matches_def,sst_entry_def] >>
  metis_tac[]
QED

Theorem sst_consulted_exact:
  ssq_inspect aliases u owner cells p h = SOME st ==>
   (IS_SOME (ssq_inspect aliases v owner cells p h) <=>
     !i q arg answer. MEM (SSQEntry i q arg answer) h ==>
                      ssq_answer v q arg = ssq_answer u q arg)
Proof
  strip_tac >>
  `EVERY (sst_matches u) h` by
    (drule sst_inspect_transport >> disch_then (qspec_then `u` mp_tac) >>
     Cases_on `EVERY (sst_matches u) h` >> simp[]) >>
  irule EQ_TRANS >> qexists_tac `EVERY (sst_matches v) h` >> conj_tac
  >- (drule sst_inspect_transport >> disch_then (qspec_then `v` mp_tac) >>
      Cases_on `EVERY (sst_matches v) h` >> simp[]) >>
  irule sst_entries_agree >> simp[]
QED

Theorem sst_grade_transport:
  ssq_inspect aliases u owner cells p h = SOME (SSQGrade b k) /\
  EVERY (sst_matches v) h ==>
    ssq_inspect aliases v owner cells p h = SOME (SSQGrade b k) /\
    ssq_score aliases v owner cells p = SOME (b,k)
Proof metis_tac[sst_inspect_transport,sst_refresh_def,ssq_score_exact]
QED

Theorem sst_through_two_views:
  ssq_inspect aliases u owner cells p h = SOME st /\
  EVERY (sst_matches v) h /\ EVERY (sst_matches w) h ==>
    ssq_inspect aliases v owner cells p h = SOME (sst_refresh v st) /\
    ssq_inspect aliases w owner cells p h = SOME (sst_refresh w (sst_refresh v st)) /\
    sst_refresh w (sst_refresh v st) = sst_refresh w st
Proof metis_tac[sst_inspect_transport,sst_refresh_compose]
QED

Triviality sst_append:
  ssq_inspect aliases v owner cells p (kept ++ rest) =
    OPTION_BIND (ssq_inspect aliases v owner cells p kept)
                (ssq_replay aliases v owner rest)
Proof simp[ssq_inspect_def,ssq_replay_append]
QED

Triviality sst_prefix_request:
  IS_SOME (ssq_inspect aliases u owner cells p (kept ++ e::rest)) ==>
  ?saved ev tail. ssq_inspect aliases u owner cells p kept =
     SOME (SSQAwait e saved ev tail)
Proof
  simp[sst_append] >> Cases_on `ssq_inspect aliases u owner cells p kept` >> simp[] >>
  Cases_on `x` >> simp[ssq_replay_def] >> rw[]
QED

(* At the first stale read, the continuation and request survive. Replaying
   the old answer fails for every suffix. Supplying today's answer resumes
   from precisely the saved environment and captured body. *)
Theorem sst_first_changed:
  IS_SOME (ssq_inspect aliases u owner cells p (kept ++ e::rest)) /\
  EVERY (sst_matches v) kept /\ ~sst_matches v e ==>
  ?saved ev tail.
    ssq_inspect aliases u owner cells p kept = SOME (SSQAwait e saved ev tail) /\
    ssq_inspect aliases v owner cells p kept =
        SOME (SSQAwait (sst_entry v e) saved ev tail) /\
    (!suffix. ssq_inspect aliases v owner cells p (kept ++ e::suffix) = NONE) /\
    ssq_inspect aliases v owner cells p (kept ++ [sst_entry v e]) =
      SOME (ssq_advance aliases v owner (sst_entry v e) saved ev tail)
Proof
  strip_tac >> imp_res_tac sst_prefix_request >>
  qexistsl_tac [`saved`,`ev`,`tail`] >> simp[] >>
  `ssq_inspect aliases v owner cells p kept =
       SOME (SSQAwait (sst_entry v e) saved ev tail)` by
      metis_tac[sst_inspect_transport,sst_refresh_def] >>
  gvs[sst_append,ssq_replay_def,sst_matches_def]
QED

Definition sst_split_def:
  sst_split v h = SPLITP (λe. ~sst_matches v e) h
End

Theorem sst_split_changed:
  sst_split v h = (kept,e::rest) ==>
    h = kept ++ e::rest /\ EVERY (sst_matches v) kept /\ ~sst_matches v e
Proof
  simp[sst_split_def] >> strip_tac >> imp_res_tac SPLITP_IMP >>
  imp_res_tac SPLITP_JOIN >> gvs[o_DEF,EVERY_MEM]
QED

Theorem sst_split_clean:
  sst_split v h = (kept,[]) <=> kept = h /\ EVERY (sst_matches v) h
Proof simp[sst_split_def,SPLITP_NIL_SND_EVERY,o_DEF,EVERY_MEM]
QED
