Theory conversionScriptWire
Ancestors
  conversionScriptPacket conversionScriptRows conversionScriptMachine
  conversionScriptFrame conversionSourceCode conversionSource openImage
  list pair sum option arithmetic

Definition csw_row_ok_def:
  csw_row_ok k (CSCAct ph op) = csw_valid_action op /\
  csw_row_ok k (CSCGuard ph ix v skip) = (skip <= k) /\
  csw_row_ok k (CSCJump skip) = (skip <= k)
End

(* The single length pass and countdown check every successor, including
   code off the chosen path. Exactly one past-the-last PC is a return. *)
Definition csw_code_ok_def:
  csw_code_ok n [] = T /\
  csw_code_ok n (row::rest) =
    (csw_row_ok (PRE n) row /\ csw_code_ok (PRE n) rest)
End

(* The historical input of event i is selected from the history before it
   ran. Imported seed frames may predate the recorded path. *)
Definition csw_path_ok_def:
  csw_path_ok hs [] = T /\
  csw_path_ok [] (e::es) = F /\
  csw_path_ok (newest::older) ((ph,op,origin,next)::es) =
    (next = newest /\ csw_valid_action op /\
     cs_at ph older = SOME origin /\ csw_path_ok older es)
End

Definition csw_state_ok_def:
  csw_state_ok st =
    (~NULL st.cs_history /\ EVERY csw_valid_frame st.cs_history /\
     csw_path_ok st.cs_history st.cs_path)
End

Definition csw_admit_def:
  csw_admit pc code st = (pc <= LENGTH code /\
    csw_code_ok (LENGTH code) code /\ csw_state_ok st)
End

Definition csw_run_def:
  csw_run fs pc code st =
    case csw_drive csw_read (csw_act fs) (DROP pc code) st of
      (status,next,rest) => csw_reply status (LENGTH code - LENGTH rest) code next
End

Definition csw_wire_def:
  csw_wire ws =
    case csw_parse ws of NONE => [2n] | SOME (fs,pc,code,st) =>
      if csw_admit pc code st then csw_run fs pc code st else [2]
End

Theorem csw_wire_packet:
  csw_admit pc code st ==>
  csw_wire (csw_packet fs pc code st) = csw_run fs pc code st
Proof simp[csw_wire_def]
QED

Theorem csw_wire_bad_checkpoint:
  ~csw_admit pc code st ==> csw_wire (csw_packet fs pc code st) = [2]
Proof simp[csw_wire_def]
QED

(* Source validity is independent of the receiving facts and lexical
   history. Forward offsets are assigned by the compiler itself. *)
Definition csw_source_ok_def:
  csw_source_ok CSId = T /\
  csw_source_ok (CSDo ph op) = csw_valid_action op /\
  csw_source_ok (CSSeq p q) = (csw_source_ok p /\ csw_source_ok q) /\
  csw_source_ok (CSIf ph i v p q) = (csw_source_ok p /\ csw_source_ok q)
End

Definition csw_program_ok_def:
  csw_program_ok code = csw_code_ok (LENGTH code) code
End

Theorem csw_program_ok_cons[simp]:
  csw_program_ok [] /\ (csw_program_ok (i::rest) <=>
    csw_row_ok (LENGTH rest) i /\ csw_program_ok rest)
Proof simp[csw_program_ok_def,csw_code_ok_def]
QED

Theorem csw_layout_ok:
  !p k. csw_program_ok (csc_layout p ++ k) <=>
         csw_source_ok p /\ csw_program_ok k
Proof
  Induct >> simp[csc_layout_def,csw_source_ok_def,csw_row_ok_def,
                 GSYM APPEND_ASSOC,Excl "APPEND_ASSOC",LET_THM,CONJ_ASSOC]
QED

Theorem csw_compiled_admit:
  csw_admit 0 (csc_compile p) st <=> csw_source_ok p /\ csw_state_ok st
Proof
  simp[csw_admit_def,GSYM csw_program_ok_def,csc_compile_layout] >>
  metis_tac[csw_layout_ok,APPEND_NIL,csw_program_ok_cons]
QED

(* The first-class reply contains a residual position as well as the exact
   state and status observable by either source evaluator. *)
Theorem csw_source_reply:
  csw_source_ok p /\ csw_state_ok st ==>
  ?status next rest.
    cs_eval csw_read (csw_act fs) p st = (status,next) /\
    cs_exec csw_read (csw_act fs) (cs_compile p) st = (status,next) /\
    csw_drive csw_read (csw_act fs) (csc_compile p) st = (status,next,rest) /\
    DROP (LENGTH (csc_compile p) - LENGTH rest) (csc_compile p) = rest /\
    csw_wire (csw_packet fs 0 (csc_compile p) st) =
      csw_reply status (LENGTH (csc_compile p) - LENGTH rest) (csc_compile p) next
Proof
  strip_tac >>
  Cases_on `csw_drive csw_read (csw_act fs) (csc_compile p) st` >> Cases_on `r` >>
  simp[csw_wire_packet,csw_compiled_admit,csw_run_def] >>
  qspecl_then [`csw_read`,`csw_act fs`,`csc_compile p`,`st`] mp_tac csw_drive_exact >>
  simp[csw_view_def,csc_compile_exact,cs_compile_exact] >>
  metis_tac[csw_absolute_pc,DROP_0]
QED

Theorem csw_admitted_response:
  out <> [2] ==>
  (csw_wire ws = out <=>
   ?fs pc code st. ws = csw_packet fs pc code st /\ csw_admit pc code st /\
                   csw_run fs pc code st = out)
Proof
  strip_tac >> reverse eq_tac >- (rw[] >> simp[csw_wire_packet]) >>
  simp[csw_wire_def,AllCaseEqs()] >> rw[] >> gvs[csw_parse_exact] >> metis_tac[]
QED
