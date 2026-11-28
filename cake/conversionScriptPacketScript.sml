Theory conversionScriptPacket
Ancestors
  conversionScriptRows conversionSourceCode conversionSource calculusWire
  calculusPacketCanonical list pair option arithmetic

(* Events carry both ends of the actual transition. A resumed program keeps
   the full newest-first history, so an older phase can still select its cut. *)
Definition csw_put_event_def:
  csw_put_event (ph,action,origin,next) = csw_phase_num ph ::
    (csw_block action ++ csw_block origin ++ csw_block next)
End

Definition csw_get_event_def:
  csw_get_event [] = NONE /\
  csw_get_event (n::ws) =
    case csw_get_block ws of NONE => NONE | SOME (a,r1) =>
    case csw_get_block r1 of NONE => NONE | SOME (origin,r2) =>
    case csw_get_block r2 of SOME (next,[]) => SOME (csw_phase n,a,origin,next)
                           | _ => NONE
End

Definition csw_checkpoint_def:
  csw_checkpoint pc code hs events = pc ::
    (csw_batch (MAP csw_put_row code) ++ csw_batch hs ++
     csw_batch (MAP csw_put_event events))
End

Definition csw_get_checkpoint_def:
  csw_get_checkpoint [] = NONE /\
  csw_get_checkpoint (pc::ws) =
    case csw_get_batch ws of NONE => NONE | SOME (rows,r1) =>
    case csw_get_batch r1 of NONE => NONE | SOME (hs,r2) =>
    case csw_get_batch r2 of SOME (events,[]) =>
      (case csw_get_list csw_get_row rows of NONE => NONE | SOME code =>
       case csw_get_list csw_get_event events of NONE => NONE | SOME path =>
         SOME (pc,code,hs,path))
    | _ => NONE
End

Definition csw_packet_def:
  csw_packet fs pc code st = st.cs_fuel :: LENGTH fs ::
    (rc_write_facts fs ++ csw_checkpoint pc code st.cs_history st.cs_path)
End

Definition csw_parse_def:
  csw_parse (fuel::nf::ws) =
    (case rc_read_facts nf ws of NONE => NONE | SOME (fs,body) =>
     case csw_get_checkpoint body of NONE => NONE | SOME (pc,code,hs,path) =>
       SOME (fs,pc,code,<| cs_history := hs; cs_path := path; cs_fuel := fuel |>)) /\
  csw_parse _ = NONE
End

Definition csw_outcome_def:
  csw_outcome CSOK = (0n,[]:num list) /\
  csw_outcome (CSPaused ph op) = (1,[]) /\
  csw_outcome (CSNoCut ph) = (2,[]) /\
  csw_outcome (CSRefused ph op words) = (3,words)
End

Definition csw_reply_def:
  csw_reply status pc code st =
    let (tag,detail) = csw_outcome status in
      1n :: tag :: st.cs_fuel ::
        (csw_block detail ++ csw_checkpoint pc code st.cs_history st.cs_path)
End

Triviality csw_last_block[simp]:
  csw_get_block (csw_block xs) = SOME (xs,[])
Proof metis_tac[csw_block_round,APPEND_NIL]
QED

Triviality csw_last_batch[simp]:
  csw_get_batch (csw_batch rows) = SOME (rows,[])
Proof metis_tac[csw_batch_round,APPEND_NIL]
QED

Theorem csw_event_round[simp]:
  csw_get_event (csw_put_event ev) = SOME ev
Proof
  PairCases_on `ev` >> simp[csw_get_event_def,csw_put_event_def,GSYM APPEND_ASSOC,
    Excl "APPEND_ASSOC"]
QED

Theorem csw_checkpoint_round[simp]:
  csw_get_checkpoint (csw_checkpoint pc code hs path) = SOME (pc,code,hs,path)
Proof
  simp[csw_get_checkpoint_def,csw_checkpoint_def,GSYM APPEND_ASSOC,
       Excl "APPEND_ASSOC",csw_get_list_round]
QED

Theorem csw_parse_packet[simp]:
  csw_parse (csw_packet fs pc code st) = SOME (fs,pc,code,st)
Proof Cases_on `st` >> simp[csw_parse_def,csw_packet_def,cs_state_component_equality]
QED

(* Delivery copies the emitted checkpoint bytes. A receiving vat prepends
   only its budget and current facts before the ordinary admission pass. *)
Definition csw_resubmit_def:
  csw_resubmit fs credit (ok::tag::spent::ws) =
    (if ok <> 1 \/ 3 < tag then NONE else
     case csw_get_block ws of NONE => NONE | SOME (detail,body) =>
       if tag <> 3 /\ ~NULL detail then NONE
       else SOME (credit :: LENGTH fs :: (rc_write_facts fs ++ body))) /\
  csw_resubmit fs credit _ = NONE
End

Theorem csw_resubmit_reply[simp]:
  csw_resubmit fs credit (csw_reply status pc code st) =
    SOME (csw_packet fs pc code (st with cs_fuel := credit))
Proof
  Cases_on `status` >>
  simp[csw_resubmit_def,csw_reply_def,csw_outcome_def,csw_packet_def]
QED

Theorem csw_get_event_exact:
  csw_get_event ws = SOME ev <=> ws = csw_put_event ev
Proof
  reverse eq_tac >- simp[] >>
  Cases_on `ws` >> simp[csw_get_event_def,AllCaseEqs()] >>
  rw[] >> gvs[csw_get_block_exact,csw_put_event_def,APPEND_ASSOC]
QED

Theorem csw_get_rows_exact = MATCH_MP csw_get_list_exact
  (Q.GENL [`ws`,`ins`] csw_get_row_exact)

Theorem csw_get_events_exact = MATCH_MP csw_get_list_exact
  (Q.GENL [`ws`,`ev`] csw_get_event_exact)

Theorem csw_get_checkpoint_exact:
  csw_get_checkpoint ws = SOME (pc,code,hs,path) <=>
    ws = csw_checkpoint pc code hs path
Proof
  reverse eq_tac >- simp[] >>
  Cases_on `ws` >> simp[csw_get_checkpoint_def,AllCaseEqs()] >>
  rw[] >> gvs[csw_get_batch_exact,csw_get_rows_exact,csw_get_events_exact,csw_checkpoint_def,APPEND_ASSOC]
QED

Theorem csw_parse_exact:
  csw_parse ws = SOME (fs,pc,code,st) <=> ws = csw_packet fs pc code st
Proof
  reverse eq_tac >- simp[] >>
  Cases_on `ws` >> simp[csw_parse_def] >>
  Cases_on `t` >> simp[csw_parse_def,AllCaseEqs()] >>
  rw[] >> gvs[rc_read_facts_exact,csw_get_checkpoint_exact,csw_packet_def]
QED
