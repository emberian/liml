Theory presentedClockMergeReport
Ancestors list pair option arithmetic

(* Counts delimit the two lists. The five scalar fields and every paid
   triple are carried verbatim, in the order supplied by the merge. *)
Type pcmv_row = “:num # num # num”
Type pcmv_record = “:num # num # num # num # num # pcmv_row list”

Definition pcmv_put_paid_def:
  pcmv_put_paid ([]:pcmv_row list) (tail:num list) = tail /\
  pcmv_put_paid ((root,claim,ticket)::rows) tail =
    root :: claim :: ticket :: pcmv_put_paid rows tail
End

Definition pcmv_put_records_def:
  pcmv_put_records ([]:pcmv_record list) = [] /\
  pcmv_put_records ((c,visible,members,selected,truth,rows)::rs) =
    c :: visible :: members :: selected :: truth :: LENGTH rows ::
      pcmv_put_paid rows (pcmv_put_records rs)
End

Definition pcmv_report_def:
  pcmv_report records = 1n :: LENGTH records :: pcmv_put_records records
End

Definition pcmv_get_paid_def:
  pcmv_get_paid 0 ws = SOME ([]:pcmv_row list,ws) /\
  pcmv_get_paid (SUC n) (root::claim::ticket::ws) =
    (case pcmv_get_paid n ws of NONE => NONE
     | SOME (rows,tail) => SOME ((root,claim,ticket)::rows,tail)) /\
  pcmv_get_paid (SUC n) _ = NONE
End

Definition pcmv_get_records_def:
  pcmv_get_records 0 ws = SOME ([]:pcmv_record list,ws) /\
  pcmv_get_records (SUC n) (c::visible::members::selected::truth::count::ws) =
    (case pcmv_get_paid count ws of NONE => NONE | SOME (rows,more) =>
       case pcmv_get_records n more of NONE => NONE | SOME (rs,tail) =>
         SOME ((c,visible,members,selected,truth,rows)::rs,tail)) /\
  pcmv_get_records (SUC n) _ = NONE
End

Definition pcmv_read_report_def:
  pcmv_read_report (tag::count::ws) =
    (if tag <> 1n then NONE else
     case pcmv_get_records count ws of SOME (records,[]) => SOME records
                                      | _ => NONE) /\
  pcmv_read_report _ = NONE
End

Theorem pcmv_get_paid_put[simp]:
  !rows tail. pcmv_get_paid (LENGTH rows) (pcmv_put_paid rows tail) = SOME (rows,tail)
Proof Induct >> simp[pcmv_get_paid_def,pcmv_put_paid_def] >>
  PairCases >> simp[pcmv_get_paid_def,pcmv_put_paid_def]
QED

Theorem pcmv_put_paid_append:
  !rows xs ys. pcmv_put_paid rows (xs ++ ys) = pcmv_put_paid rows xs ++ ys
Proof Induct >> simp[pcmv_put_paid_def] >> PairCases >> simp[pcmv_put_paid_def]
QED

Theorem pcmv_get_records_put[simp]:
  !rs tail. pcmv_get_records (LENGTH rs) (pcmv_put_records rs ++ tail) = SOME (rs,tail)
Proof Induct >> simp[pcmv_get_records_def,pcmv_put_records_def] >>
  PairCases >> simp[pcmv_get_records_def,pcmv_put_records_def,GSYM pcmv_put_paid_append]
QED

Theorem pcmv_report_roundtrip[simp]:
  pcmv_read_report (pcmv_report rs) = SOME rs
Proof
  simp[pcmv_read_report_def,pcmv_report_def,
       REWRITE_RULE [APPEND_NIL] (Q.SPECL [`rs`,`[]`] pcmv_get_records_put)]
QED

Theorem pcmv_get_paid_sound:
  !n ws rows tail. pcmv_get_paid n ws = SOME (rows,tail) ==>
    n = LENGTH rows /\ ws = pcmv_put_paid rows tail
Proof
  Induct >- simp[pcmv_get_paid_def,pcmv_put_paid_def] >>
  Cases >> simp[pcmv_get_paid_def] >> Cases_on `t` >> simp[pcmv_get_paid_def] >>
  Cases_on `t'` >> simp[pcmv_get_paid_def,AllCaseEqs()] >>
  rw[] >> res_tac >> simp[pcmv_put_paid_def]
QED

Theorem pcmv_get_records_sound:
  !n ws rs tail. pcmv_get_records n ws = SOME (rs,tail) ==>
    n = LENGTH rs /\ ws = pcmv_put_records rs ++ tail
Proof
  Induct >- simp[pcmv_get_records_def,pcmv_put_records_def] >>
  Cases >> simp[pcmv_get_records_def] >>
  Cases_on `t` >> simp[pcmv_get_records_def] >>
  Cases_on `t'` >> simp[pcmv_get_records_def] >>
  Cases_on `t` >> simp[pcmv_get_records_def] >>
  Cases_on `t'` >> simp[pcmv_get_records_def] >>
  Cases_on `t` >> simp[pcmv_get_records_def,AllCaseEqs()] >>
  rw[] >> imp_res_tac pcmv_get_paid_sound >> res_tac >>
  simp[pcmv_put_records_def,GSYM pcmv_put_paid_append]
QED

Theorem pcmv_read_report_exact:
  pcmv_read_report words = SOME rs <=> words = pcmv_report rs
Proof
  reverse eq_tac >- simp[] >>
  Cases_on `words` >> simp[pcmv_read_report_def] >>
  Cases_on `t` >> simp[pcmv_read_report_def,AllCaseEqs()] >>
  rw[] >> imp_res_tac pcmv_get_records_sound >> simp[pcmv_report_def]
QED

Theorem pcmv_report_inj[simp]:
  pcmv_report xs = pcmv_report ys <=> xs = ys
Proof metis_tac[pcmv_report_roundtrip,optionTheory.SOME_11]
QED

Theorem pcmv_report_disjoint[simp]:
  pcmv_report rs <> [0] /\ pcmv_report rs <> [2;c;yes;no]
Proof simp[pcmv_report_def]
QED
