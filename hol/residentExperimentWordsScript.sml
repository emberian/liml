Theory residentExperimentWords
Ancestors residentExperiment replyAdaptive replyProtocolObservation list option pair arithmetic

Definition rew_code_def:
  rew_code [] = [] /\
  rew_code ((s,n,(y,a),(z,b))::rows) = s::n::y::a::z::b::rew_code rows
End

Definition rew_read_def:
  rew_read ([]:num list) = SOME [] /\
  rew_read (s::n::y::a::z::b::rest) =
    (if s <= 8 /\ y <= 6 /\ z <= 6 then
       (case rew_read rest of NONE => NONE | SOME rs => SOME ((s,n,(y,a),(z,b))::rs))
     else NONE) /\
  rew_read _ = NONE
End

Definition rew_ok_def:
  rew_ok (s:num,n:num,(y:num,a:num),(z:num,b:num)) <=> s <= 8 /\ y <= 6 /\ z <= 6
End

Theorem rew_code_exact:
  !rows. rew_read (rew_code rows) = if EVERY rew_ok rows then SOME rows else NONE
Proof Induct >> simp[rew_code_def,rew_read_def] >> gen_tac >> PairCases_on `h` >>
  simp[rew_code_def,rew_read_def,rew_ok_def] >> rw[] >> gvs[]
QED

Definition rew_bank_def:
  rew_bank (t:num,r:num,k:num,v:num) <=>
    (t <= 3 /\ r = 0 /\ k = 0 /\ v = 0) \/ (t = 4 /\ v = 0) \/
    (t = 5 /\ r = 0 /\ k = 0) \/ t = 6
End

Theorem rew_screen_bank:
  rew_bank (reo_regs h)
Proof
  Cases_on `h` >> simp[reo_regs_def,rew_bank_def] >> Cases_on `r` >>
  Cases_on `o'` >> simp[reo_regs_def,rew_bank_def] >> PairCases_on `x` >> simp[reo_regs_def,rew_bank_def]
QED

(* Version one includes all code and the register bank. The caller chooses
   a local receiver, prefix, and fact table for each run. *)
Definition rew_save_def:
  rew_save code pc (t,r,k,v) = 1n::pc::t::r::k::v::rew_code code
End

Definition rew_restore_def:
  rew_restore (1::pc::t::r::k::v::ws) =
    (case rew_read ws of NONE => NONE | SOME code =>
       if pc <= LENGTH code /\ rew_bank (t,r,k,v) then SOME (code,pc,(t,r,k,v)) else NONE) /\
  rew_restore _ = NONE
End

Theorem rew_restore_save:
  rew_restore (rew_save rows pc bank) =
  if EVERY rew_ok rows /\ pc <= LENGTH rows /\ rew_bank bank then SOME (rows,pc,bank) else NONE
Proof PairCases_on `bank` >> simp[rew_save_def,rew_restore_def,rew_code_exact] >> rw[] >> gvs[]
QED

Triviality rew_read_canonical:
  !ws rows. rew_read ws = SOME rows ==> rew_code rows = ws
Proof ho_match_mp_tac rew_read_ind >> simp[rew_read_def,rew_code_def,AllCaseEqs()] >>
  rpt strip_tac >> gvs[rew_code_def]
QED

Theorem rew_restore_canonical:
  !ws rows pc bank. rew_restore ws = SOME (rows,pc,bank) ==> rew_save rows pc bank = ws
Proof ho_match_mp_tac rew_restore_ind >> simp[rew_restore_def,rew_save_def,AllCaseEqs()] >>
  rpt strip_tac >> gvs[rew_save_def] >> metis_tac[rew_read_canonical]
QED
