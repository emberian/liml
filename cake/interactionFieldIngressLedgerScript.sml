Theory interactionFieldIngressLedger
Ancestors list option pair

(* Each request carries the cut at which its preparations must be tried.
   The receipt records what was observed even when no state was installed. *)
Definition ifl_run_def:
  ifl_run turn s [] = ([],s) /\
  ifl_run turn s (i::is) =
    let (r,next) = turn s i;
        (rows,t) = ifl_run turn (case next of NONE => s | SOME u => u) is
    in ((s,i,r,next)::rows,t)
End

Definition ifl_commits_def:
  ifl_commits [] = [] /\
  ifl_commits ((s,i,r,NONE)::rows) = ifl_commits rows /\
  ifl_commits ((s,i,r,SOME t)::rows) = (s,i,r,t)::ifl_commits rows
End

Theorem ifl_commits_append[simp]:
  !xs ys. ifl_commits (xs ++ ys) = ifl_commits xs ++ ifl_commits ys
Proof
  Induct >> simp[ifl_commits_def] >> gen_tac >> PairCases_on `h` >> Cases_on `h3` >>
  simp[ifl_commits_def]
QED

Theorem ifl_run_append:
  !xs s left mid ys right last.
    ifl_run turn s xs = (left,mid) /\ ifl_run turn mid ys = (right,last) ==>
    ifl_run turn s (xs ++ ys) = (left ++ right,last)
Proof
  Induct >- (simp[ifl_run_def] >> metis_tac[]) >>
  rpt gen_tac >> Cases_on `turn s h` >> simp[ifl_run_def,LET_THM] >>
  Cases_on `ifl_run turn (case r of NONE => s | SOME u => u) xs` >>
  simp[] >> rpt strip_tac >> gvs[] >> res_tac >> simp[]
QED

(* A held request can be retried with exactly the same control, offer and
   prior histories. The suffix may carry a different cut on its first input. *)
Theorem ifl_held_suffix:
  ifl_run turn initial prefix = (left,s) /\ turn s i = (r,NONE) /\
  ifl_run turn s suffix = (right,last) ==>
  ifl_run turn initial (prefix ++ (i::suffix)) =
    (left ++ (s,i,r,NONE)::right,last)
Proof
  strip_tac >> irule ifl_run_append >> qexists_tac `s` >> simp[ifl_run_def]
QED

(* Every occurrence of an input receives one row, including repeated inputs
   and refusals. A row records the actual preparation at its issuing state. *)
Theorem ifl_run_journal:
  !inputs s rows t. ifl_run turn s inputs = (rows,t) ==>
    MAP (λ(before,input,receipt,next). input) rows = inputs /\
    EVERY (λ(before,input,receipt,next). turn before input = (receipt,next)) rows
Proof
  Induct >- simp[ifl_run_def] >>
  rpt gen_tac >> Cases_on `turn s h` >> simp[ifl_run_def,LET_THM] >>
  Cases_on `ifl_run turn (case r of NONE => s | SOME u => u) inputs` >>
  simp[] >> rpt strip_tac >> gvs[] >> metis_tac[]
QED

(* The maps may project different views of a committed row. For instance
   one ledger may record the original message and its issuing PC while the
   other records the scalar drawn from that message. *)
Triviality ifl_one_ledger:
  (!s i r t. turn s i = (r,SOME t) ==>
       ledger t = ledger s ++ [entry (s,i,r,t)]) ==>
  !inputs s rows t. ifl_run turn s inputs = (rows,t) ==>
    ledger t = ledger s ++ MAP entry (ifl_commits rows)
Proof
  strip_tac >> Induct >- simp[ifl_run_def,ifl_commits_def] >>
  rpt gen_tac >> Cases_on `turn s h` >> Cases_on `r` >> simp[ifl_run_def,LET_THM] >>
  TRY (Cases_on `ifl_run turn s inputs`) >>
  TRY (Cases_on `ifl_run turn x inputs`) >> simp[] >>
  rpt strip_tac >> gvs[ifl_commits_def] >> metis_tac[APPEND_ASSOC]
QED

Theorem ifl_account:
  (!s i r t. turn s i = (r,SOME t) ==>
     ledgerL t = ledgerL s ++ [entryL (s,i,r,t)] /\
     ledgerR t = ledgerR s ++ [entryR (s,i,r,t)]) ==>
  !inputs s rows t. ifl_run turn s inputs = (rows,t) ==>
    ledgerL t = ledgerL s ++ MAP entryL (ifl_commits rows) /\
    ledgerR t = ledgerR s ++ MAP entryR (ifl_commits rows)
Proof metis_tac[ifl_one_ledger]
QED

(* Retain the whole request and receipt at both representations. A refused
   row retains its issuing control even though it has no successor. *)
Definition ifl_map_row_def:
  ifl_map_row pack (s,i,r,next) = (pack s,i,r,OPTION_MAP pack next)
End

Definition ifl_sim_def:
  ifl_sim good pack source native <=>
    !s i r next. good s /\ source s i = (r,next) ==>
      native (pack s) i = (r,OPTION_MAP pack next) /\
      !t. next = SOME t ==> good t
End

Theorem ifl_run_sim:
  ifl_sim good pack source native ==>
  !inputs s rows t. good s /\ ifl_run source s inputs = (rows,t) ==>
    ifl_run native (pack s) inputs = (MAP (ifl_map_row pack) rows,pack t) /\ good t
Proof
  strip_tac >> Induct >- simp[ifl_run_def] >>
  rpt gen_tac >> strip_tac >> Cases_on `source s h` >>
  `native (pack s) h = (q,OPTION_MAP pack r) /\ !u. r = SOME u ==> good u`
    by metis_tac[ifl_sim_def] >>
  Cases_on `r` >> fs[ifl_run_def,LET_THM]
  >- (Cases_on `ifl_run source s inputs` >> gvs[] >>
      first_x_assum (qspecl_then [`s`,`q'`,`r`] mp_tac) >>
      simp[ifl_map_row_def] >> rw[] >> simp[])
  >> Cases_on `ifl_run source x inputs` >> gvs[] >>
  first_x_assum (qspecl_then [`x`,`q'`,`r`] mp_tac) >>
  simp[ifl_map_row_def] >> rw[] >> simp[]
QED

Theorem ifl_commits_map:
  !rows. ifl_commits (MAP (ifl_map_row pack) rows) =
    MAP (λ(s,i,r,t). (pack s,i,r,pack t)) (ifl_commits rows)
Proof
  Induct >> simp[ifl_commits_def] >> gen_tac >> PairCases_on `h` >> Cases_on `h3` >>
  simp[ifl_map_row_def,ifl_commits_def]
QED
