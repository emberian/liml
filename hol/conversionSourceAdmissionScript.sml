Theory conversionSourceAdmission
Ancestors
  conversionSourcePhase conversionSourceFrame openImage list option arithmetic

(* An importer may request a particular negative tag fact for a terminal.
   Its evidence is checked directly against the stored output. *)
Definition ctp_classify_at_def:
  ctp_classify_at ex f =
    case f.sdf_phase of
      SDFOpen => SOME CTPOpen
    | SDFCaptured n tape =>
        if LENGTH tape = n then SOME CTPCaptured else NONE
    | SDFIssued n tape =>
        if LENGTH tape = n + 6 /\ f.sdf_req.sdf_reply = 0
        then SOME CTPIssued else NONE
    | SDFTerminal out =>
        if ex = NONE \/ oi_fetch out 0 <> ex
        then SOME (CTPTerminal ex) else NONE
End

(* Select an available exclusion on a tag used in protocol guards. *)
Definition ctp_classify_def:
  ctp_classify f =
    ctp_classify_at (if sdf_read f 0 = SOME 5 then SOME 7 else SOME 5) f
End

Theorem ctp_classify_at_exact:
  ctp_classify_at ex f = SOME c <=>
  ctp_matches c f /\ (!d. c = CTPTerminal d ==> d = ex)
Proof
  Cases_on `f.sdf_phase` >> Cases_on `c` >> Cases_on `ex` >>
  simp[ctp_classify_at_def,ctp_matches_def] >> rw[] >> gvs[] >>
  Cases_on `o'` >> simp[] >> metis_tac[]
QED

Theorem ctp_classify_sound:
  ctp_classify f = SOME c ==> ctp_matches c f
Proof simp[ctp_classify_def,ctp_classify_at_exact]
QED

Theorem ctp_classify_complete:
  (?d. ctp_classify f = SOME d) <=> ?c. ctp_matches c f
Proof
  eq_tac >- metis_tac[ctp_classify_sound] >>
  strip_tac >> Cases_on `c` >> fs[ctp_matches_def] >>
  simp[ctp_classify_def,ctp_classify_at_def,sdf_read_def,sdf_words_def] >>
  rw[] >> gvs[]
QED

Definition ctp_context_def:
  ctp_context [] = SOME [] /\
  ctp_context (f::fs) =
    case ctp_classify f of NONE => NONE
    | SOME c => OPTION_MAP (CONS c) (ctp_context fs)
End

Theorem ctp_context_sound:
  !cs. ctp_context fs = SOME cs ==> LIST_REL ctp_matches cs fs
Proof
  Induct_on `fs` >> simp[ctp_context_def] >> gen_tac >>
  Cases_on `ctp_classify h` >> simp[] >>
  Cases_on `ctp_context fs` >> simp[] >> metis_tac[ctp_classify_sound]
QED

Theorem ctp_context_complete:
  (?cs. ctp_context fs = SOME cs) <=> ?ds. LIST_REL ctp_matches ds fs
Proof
  Induct_on `fs` >> simp[ctp_context_def] >>
  gen_tac >> Cases_on `ctp_classify h` >> Cases_on `ctp_context fs` >>
  gvs[LIST_REL_CONS2,PULL_EXISTS] >> metis_tac[ctp_classify_complete,NOT_SOME_NONE]
QED
