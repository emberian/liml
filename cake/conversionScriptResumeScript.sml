Theory conversionScriptResume
Ancestors
  conversionScriptWire conversionScriptPacket conversionScriptFrame conversionScriptMachine
  conversionSourceCode conversionSource list option pair sum arithmetic

Theorem csw_credit_admit[simp]:
  csw_admit pc code (st with cs_fuel := credit) = csw_admit pc code st
Proof simp[csw_admit_def,csw_state_ok_def]
QED

Triviality csw_step_state:
  csw_state_ok st /\ cs_step (csw_act fs) ph op st = (status,next) ==>
  csw_state_ok next
Proof
  rw[cs_step_def,LET_THM,AllCaseEqs()] >> gvs[csw_state_ok_def] >>
  imp_res_tac csw_act_valid_next >> imp_res_tac csw_act_valid_op >>
  simp[csw_path_ok_def]
QED

Triviality csw_row_state:
  csw_state_ok st /\ csc_step csw_read (csw_act fs) row st = (skip,status,next) ==>
  csw_state_ok next
Proof
  Cases_on `row` >> rw[csc_step_def,AllCaseEqs()] >> gvs[] >> metis_tac[csw_step_state]
QED

(* Only successful primitive calls add frames and path edges, and each
   newly recorded edge points to the phase selected before the call. *)
Triviality csw_drive_state_induction:
  !rd act code st status next rest.
    rd = csw_read /\ act = csw_act fs /\ csw_state_ok st /\
    csw_drive rd act code st = (status,next,rest) ==> csw_state_ok next
Proof
  recInduct csw_drive_ind >> rpt conj_tac >> rpt gen_tac >>
  simp[Once csw_drive_def] >> strip_tac >> rpt strip_tac >> gvs[] >>
  Cases_on `csc_step csw_read (csw_act fs) row st` >> Cases_on `r` >>
  imp_res_tac csw_row_state >> Cases_on `csw_ok q'` >> gvs[]
QED

Theorem csw_drive_state:
  csw_state_ok st /\ csw_drive csw_read (csw_act fs) code st = (status,next,rest) ==>
  csw_state_ok next
Proof metis_tac[csw_drive_state_induction]
QED

Theorem csw_checkpoint_preserved:
  csw_admit pc code st /\
  csw_drive csw_read (csw_act fs) (DROP pc code) st = (status,next,rest) ==>
  csw_admit (LENGTH code - LENGTH rest) code next
Proof
  rw[csw_admit_def] >> TRY decide_tac >> metis_tac[csw_drive_state]
QED

(* Both legs are byte services. The complete emitted checkpoint survives
   the second parser. At the receiving vat we execute the exact residual,
   using its own facts and credit, even after a refused action. *)
Theorem csw_deliver_residual:
  csw_parse input = SOME (fs,pc,code,st) /\ csw_admit pc code st /\
  csw_drive csw_read (csw_act fs) (DROP pc code) st = (status,next,rest) /\
  csw_drive csw_read (csw_act fresh) rest (next with cs_fuel := credit) =
    (out,final,left) ==>
  ?packet. csw_resubmit fresh credit (csw_wire input) = SOME packet /\
    csw_wire packet = csw_reply out (LENGTH code - LENGTH left) code final
Proof
  strip_tac >>
  `csw_admit (LENGTH code - LENGTH rest) code next` by metis_tac[csw_checkpoint_preserved] >>
  `DROP (LENGTH code - LENGTH rest) code = rest` by metis_tac[csw_absolute_pc] >>
  simp[csw_wire_def,csw_run_def]
QED
