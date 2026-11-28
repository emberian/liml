Theory generativeDemandTransfer
Ancestors generativeDemandWire generativeDemandCut generativeDemandCodec generativeDemand generativeFrameWire
          dependentFrameDemand list pred_set pair

(* For a held image, replay has already established that the code parsed.
   This projection names the same missing receipt rows that a vat can quote. *)
Definition gdt_missing_def:
  gdt_missing fs (home,rows,events,code) =
    case gd_get_tree code of NONE => [] | SOME tree => gd_quote fs (gd_start rows home tree) events
End

Theorem gdt_pending_active:
  gdw_pending s ==> gd_active s
Proof Cases_on `s` >> simp[gdw_pending_def,gd_active_def]
QED

Theorem gdt_restore:
  gdw_pending (gdw_run old im) ==>
  gdw_run fs im =
    if gdt_missing fs im = [] then gdw_run old im else GDRevoked
Proof
  PairCases_on `im` >> simp[gdw_run_def,gdt_missing_def] >>
  CASE_TAC >> simp[gdw_pending_def] >>
  metis_tac[gdt_pending_active,gd_active_def,gd_cut_recheck]
QED

Theorem gdt_missing_distinct:
  ALL_DISTINCT (gdt_missing fs im)
Proof PairCases_on `im` >> simp[gdt_missing_def] >> CASE_TAC >> simp[gd_quote_distinct]
QED

Theorem gdt_extra_exact:
  gdt_missing (extra ++ fs) im = [] <=> set (gdt_missing fs im) SUBSET set extra
Proof PairCases_on `im` >> simp[gdt_missing_def] >> CASE_TAC >> simp[gd_quote_least]
QED

Theorem gdt_quote:
  gdw_pending (gdw_run old im) ==> gdw_debts fs im = 9::gfw_put_rows (gdt_missing fs im)
Proof
  PairCases_on `im` >> simp[gdw_run_def,gdw_debts_def,gdt_missing_def] >>
  CASE_TAC >> simp[gdw_pending_def,gd_quote_def,LET_THM] >>
  simp[gd_replay_transcript] >> IF_CASES_TAC >> simp[gdw_pending_def] >>
  CASE_TAC >> simp[gdw_pending_def]
QED

(* A successful payment restores the very same state, even after a fork in
   which two distinct warrants issued different ordinary or read requests. *)
Theorem gdt_next_event:
  gdw_pending (gdw_run old im) ==>
  gdw_wire (5::tag::raw::warrant::(gfw_put_rows (extra ++ fs) ++
    gdw_wire (4::(gfw_put_rows old ++ gdw_put_image im)))) =
  if set (gdt_missing fs im) SUBSET set extra then
    gdw_emit (gdw_append im (tag,raw,warrant))
             (gd_step (extra ++ fs) (gdw_run old im) (tag,raw,warrant))
  else [2]
Proof
  strip_tac >>
  mp_tac (Q.INST [`fs` |-> `extra ++ fs`] gdt_restore) >>
  asm_simp_tac (srw_ss()) [gdt_extra_exact] >>
  Cases_on `set (gdt_missing fs im) SUBSET set extra` >> simp[] >> strip_tac
  >- (mp_tac (Q.INST [`image` |-> `im`, `now` |-> `extra ++ fs`] gdw_resume_cut) >>
      asm_simp_tac (srw_ss()) [gdw_run_append]) >>
  irule gdw_revoke_cut >> simp[]
QED
