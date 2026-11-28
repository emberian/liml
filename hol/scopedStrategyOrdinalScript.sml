Theory scopedStrategyOrdinal
Ancestors scopedStrategyQueries list option pair

(* An entry's owner identifies the candidate asking the question. The
   approved query, argument and answer remain in the sealed record. *)
Definition sso_entry_def:
  sso_entry f (SSQEntry i q x v) = SSQEntry (f i) q x v
End

Definition sso_status_def:
  sso_status f SSQFault = SSQFault /\
  sso_status f (SSQGrade b k) = SSQGrade b k /\
  sso_status f (SSQAwait e saved ev tail) = SSQAwait (sso_entry f e) saved ev tail
End

Theorem sso_compose:
  (!e. sso_entry g (sso_entry f e) = sso_entry (g o f) e) /\
  (!st. sso_status g (sso_status f st) = sso_status (g o f) st)
Proof
  conj_tac >- (Cases >> simp[sso_entry_def]) >>
  Cases >> simp[sso_status_def] >> Cases_on `s` >> simp[sso_entry_def]
QED

Triviality sso_observe:
  ssq_observe aliases view (f owner) res =
    sso_status f (ssq_observe aliases view owner res)
Proof
  Cases_on `res` >> simp[ssq_observe_def,sso_status_def] >>
  BasicProvers.every_case_tac >> simp[sso_status_def,sso_entry_def]
QED

Triviality sso_advance:
  ssq_advance aliases view (f owner) (sso_entry f e) saved ev tail =
    sso_status f (ssq_advance aliases view owner e saved ev tail)
Proof Cases_on `e` >> simp[sso_entry_def,ssq_advance_def] >> metis_tac[sso_observe]
QED

Theorem sso_replay:
  !h st out. ssq_replay aliases view owner h st = SOME out ==>
    ssq_replay aliases view (f owner) (MAP (sso_entry f) h) (sso_status f st) =
    SOME (sso_status f out)
Proof
  Induct >> simp[ssq_replay_def] >> rpt gen_tac >> Cases_on `st` >>
  simp[ssq_replay_def,sso_status_def] >> rw[] >> gvs[AllCaseEqs(),sso_advance]
QED

Theorem sso_inspect:
  ssq_inspect aliases view owner cells p h = SOME st ==>
  ssq_inspect aliases view (f owner) cells p (MAP (sso_entry f) h) = SOME (sso_status f st)
Proof simp[ssq_inspect_def] >> metis_tac[sso_replay,sso_observe]
QED

(* Swapping avoids treating a fabricated entry already bearing the target
   ordinal as a valid entry of the source. The full inspector is equivariant,
   including both rejection and faults, even on untrusted journals. *)
Definition sso_swap_def:
  sso_swap a b (i:num) = if i = a then b else if i = b then a else i
End

Theorem sso_swap_cancel[simp]:
  sso_swap a b (sso_swap a b i) = i /\ sso_swap a b a = b /\ sso_swap a b b = a
Proof simp[sso_swap_def] >> rw[]
QED

Triviality sso_strip[simp]:
  (!e. sso_entry (sso_swap a b) (sso_entry (sso_swap a b) e) = e) /\
  (!st. sso_status (sso_swap a b) (sso_status (sso_swap a b) st) = st) /\
  (!h. MAP (sso_entry (sso_swap a b)) (MAP (sso_entry (sso_swap a b)) h) = h)
Proof
  conj_tac >- (Cases >> simp[sso_entry_def]) >>
  conj_tac >- (Cases >> simp[sso_status_def] >> Cases_on `s` >> simp[sso_entry_def]) >>
  Induct >> simp[] >> Cases >> simp[sso_entry_def]
QED

Theorem sso_inspect_swap:
  ssq_inspect aliases view new cells p (MAP (sso_entry (sso_swap old new)) h) =
    OPTION_MAP (sso_status (sso_swap old new)) (ssq_inspect aliases view old cells p h)
Proof
  Cases_on `ssq_inspect aliases view old cells p h` >> simp[]
  >- (Cases_on `ssq_inspect aliases view new cells p (MAP (sso_entry (sso_swap old new)) h)` >>
      simp[] >>
      qpat_x_assum `ssq_inspect _ _ new _ _ _ = SOME _`
        (mp_tac o Q.INST [`f` |-> `sso_swap old new`] o MATCH_MP sso_inspect) >>
      simp[]) >>
  first_x_assum (mp_tac o Q.INST [`f` |-> `sso_swap old new`] o MATCH_MP sso_inspect) >> simp[]
QED

(* With the lexical cells fixed, changing the journal's owner preserves
   decisions and replies. A menu that also exposes the rank in a cell
   must independently justify transporting that particular program input. *)
Theorem sso_drive:
  !fuel st. ssq_drive fuel aliases view (f owner) (sso_status f st) =
    let (h,out) = ssq_drive fuel aliases view owner st in
      (MAP (sso_entry f) h,sso_status f out)
Proof
  Induct >- simp[ssq_drive_def] >> Cases >> simp[ssq_drive_def,sso_status_def,sso_advance] >>
  first_x_assum (qspec_then `ssq_advance aliases view owner s l l0 s0` mp_tac) >>
  Cases_on `ssq_drive fuel aliases view owner (ssq_advance aliases view owner s l l0 s0)` >> simp[]
QED

Theorem sso_run:
  ssq_run aliases view (f owner) cells p =
    let (h,out) = ssq_run aliases view owner cells p in
      (MAP (sso_entry f) h,sso_status f out)
Proof
  simp[ssq_run_def] >> metis_tac[sso_drive,sso_observe]
QED

Theorem sso_score:
  ssq_score aliases view new cells p = ssq_score aliases view old cells p
Proof
  mp_tac (Q.INST [`owner` |-> `old`,`f` |-> `sso_swap old new`] sso_run) >>
  Cases_on `ssq_run aliases view old cells p` >> Cases_on `r` >>
  simp[ssq_score_def,sso_status_def]
QED
