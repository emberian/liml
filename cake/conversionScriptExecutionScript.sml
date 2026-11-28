Theory conversionScriptExecution
Ancestors
  requestMoveExecution vatTranslation vatWire conversionScriptWire
  conversionScriptPacket conversionScriptRows conversionScriptFrame
  conversionScriptMachine conversionScriptResume conversionSourceCode conversionSource

Theorem translated_csw_words:
  AppReturns (LIST_TYPE NUM (33::ws)) vat_wire_v (LIST_TYPE NUM out) <=>
  csw_wire ws = out
Proof simp[worker_returns_exact,vat_wire_def]
QED

Theorem translated_csw_packet:
  csw_admit pc code st ==>
  (AppReturns (LIST_TYPE NUM (33::csw_packet fs pc code st)) vat_wire_v
      (LIST_TYPE NUM out) <=> csw_run fs pc code st = out)
Proof simp[translated_csw_words,csw_wire_packet]
QED

(* Each routed action, including one addressed to a historical frame,
   consumes precisely the response of the public capture or flight worker. *)
Theorem translated_csw_action:
  csw_route fs origin op = SOME (flight,packet) /\
  AppReturns (LIST_TYPE NUM ((if flight then 29 else 28)::packet))
    vat_wire_v (LIST_TYPE NUM out) ==>
  csw_act fs live origin op = csw_classify out
Proof Cases_on `flight` >> simp[worker_returns_exact,vat_wire_def] >>
  strip_tac >> simp[csw_act_def]
QED

(* A receipt binds the address, whole program, remaining budget, complete
   history and events. The status is represented by its wire tag and detail;
   the checkpoint points to the outstanding instruction of a parked call. *)
Definition csw_unpack_reply_def:
  csw_unpack_reply (mark::tag::fuel::ws) =
    (if mark <> 1n then NONE else
     case csw_get_block ws of NONE => NONE | SOME (detail,body) =>
     case csw_get_checkpoint body of NONE => NONE | SOME (pc,code,hs,path) =>
       SOME ((tag,detail),pc,code,
         <| cs_history := hs; cs_path := path; cs_fuel := fuel |>)) /\
  csw_unpack_reply _ = NONE
End

Theorem csw_unpack_receipt[simp]:
  csw_unpack_reply (csw_reply status pc code st) =
  SOME (csw_outcome status,pc,code,st)
Proof Cases_on `status` >> Cases_on `st` >>
  simp[csw_reply_def,csw_outcome_def,csw_unpack_reply_def,cs_state_component_equality]
QED

Theorem csw_receipt_injective:
  csw_reply status pc code st = csw_reply status' pc' code' st' <=>
  csw_outcome status = csw_outcome status' /\ pc = pc' /\ code = code' /\ st = st'
Proof
  eq_tac
  >- (disch_then (mp_tac o AP_TERM “csw_unpack_reply”) >> simp[]) >>
  simp[csw_reply_def]
QED

Theorem translated_csw_result_exact:
  csw_admit pc code st ==>
  (AppReturns (LIST_TYPE NUM (33::csw_packet fs pc code st)) vat_wire_v
     (LIST_TYPE NUM out) <=>
   ?status next rest. csw_drive csw_read (csw_act fs) (DROP pc code) st =
      (status,next,rest) /\ out = csw_reply status (LENGTH code - LENGTH rest) code next)
Proof
  strip_tac >> simp[translated_csw_packet,csw_run_def] >>
  Cases_on `csw_drive csw_read (csw_act fs) (DROP pc code) st` >> Cases_on `r` >>
  simp[EQ_SYM_EQ]
QED

(* Compiled branches may return at different instruction offsets. The
   source state fixes every returned frame, event and remaining fuel. *)
Theorem translated_csw_source:
  csw_admit 0 (csc_compile p) st /\
  AppReturns (LIST_TYPE NUM (33::csw_packet fs 0 (csc_compile p) st)) vat_wire_v
    (LIST_TYPE NUM out) ==>
  ?status next pc. cs_eval csw_read (csw_act fs) p st = (status,next) /\
    csw_unpack_reply out = SOME (csw_outcome status,pc,csc_compile p,next)
Proof
  simp[translated_csw_words,csw_compiled_admit] >>
  metis_tac[csw_source_reply,csw_unpack_receipt]
QED

Theorem translated_csw_admission:
  out <> [2] ==>
  (AppReturns (LIST_TYPE NUM (33::input)) vat_wire_v (LIST_TYPE NUM out) <=>
   ?fs pc code st. input = csw_packet fs pc code st /\ csw_admit pc code st /\
                   csw_run fs pc code st = out)
Proof simp[translated_csw_words,csw_admitted_response]
QED

(* The second vat consumes the literal bytes returned by the first. It can
   supply different evidence and credit while preserving the residual code
   and every historical frame that a resumed branch may observe. *)
Theorem translated_csw_delivery:
  csw_parse input = SOME (fs,pc,code,st) /\ csw_admit pc code st /\
  csw_drive csw_read (csw_act fs) (DROP pc code) st = (status,next,rest) /\
  csw_drive csw_read (csw_act fresh) rest (next with cs_fuel := credit) =
    (out,final,left) ==>
  ?returned packet.
    AppReturns (LIST_TYPE NUM (33::input)) vat_wire_v (LIST_TYPE NUM returned) /\
    csw_resubmit fresh credit returned = SOME packet /\
    AppReturns (LIST_TYPE NUM (33::packet)) vat_wire_v
      (LIST_TYPE NUM (csw_reply out (LENGTH code - LENGTH left) code final))
Proof simp[translated_csw_words] >> metis_tac[csw_deliver_residual]
QED
