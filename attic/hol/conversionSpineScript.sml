Theory conversionSpine
Ancestors
  dependentFrameWarrant dependentFrameKey dependentFrameBranch requestTicketAction
  requestTransport residentCalculus list option pair

(* A stage describes one executable dependent conversion. Its cursor carries
   values from the previous stage, not a new caller-supplied origin. *)
Datatype:
  dsp_origin = <| ds_key : rc_term; ds_clock : bool list;
                  ds_warrant : num; ds_prior : num option |>
End

Datatype:
  dsp_edge = <| ds_name : num; ds_count : num; ds_witness : num list;
    ds_mode : num; ds_case : num;
    ds_old : (num # bool list # rc_term) list; ds_fresh : num list;
    ds_donors : (num # bool list # rc_term) list; ds_seams : (num # num) list;
    ds_post : bool list; ds_target : rc_term; ds_type : rc_ty |>
End

Datatype:
  dsp_cursor = DSPAt dsp_origin | DSPSent dsp_origin dsp_edge (num list)
End

Datatype:
  dsp_op = DSPIssue dsp_edge | DSPReturn dsp_edge num
End

Datatype:
  dsp_obs = DSPWire num num num (num list) | DSPWrongPhase
          | DSPWrongCase (num # num # num) (num # num # num) | DSPDisconnected num num (num list)
End

Definition dsp_call_def:
  dsp_call serve vs start fs action count witness p e a =
    serve action count witness e.ds_mode e.ds_case e.ds_old e.ds_fresh
      e.ds_donors e.ds_seams fs vs start p.ds_clock e.ds_post p.ds_key
      e.ds_target p.ds_warrant a e.ds_type
End

Definition dsp_row_def:
  dsp_row e = df_lookup e.ds_mode e.ds_case e.ds_old e.ds_donors
End

Definition dsp_marks_def:
  dsp_marks e (row:bool list # rc_term) = e.ds_post ++ FST row
End

Definition dsp_arrive_def:
  dsp_arrive p e row a =
    <| ds_key := e.ds_target; ds_clock := p.ds_clock ++ dsp_marks e row;
       ds_warrant := rq_ticket_move (dsp_marks e row) p.ds_warrant;
       ds_prior := SOME a |>
End

Definition dsp_link_def:
  dsp_link p path a <=>
    case p.ds_prior of NONE => T | SOME previous => rq_ticket_move path a = previous
End

Definition dsp_envelope_def:
  dsp_envelope e = (e.ds_name,e.ds_mode,e.ds_case)
End

Definition dsp_wire_def:
  dsp_wire e words = DSPWire e.ds_name e.ds_mode e.ds_case words
End

(* The exact observation on a successful send is fixed before any reply.
   A receiver may edit the selected row/target and supply a different cut.
   The saved key prefix and the actual outbound offer are rechecked, and the
   logical envelope keeps distinct cases apart even when their offers agree. *)
Definition dsp_step_def:
  dsp_step serve vs start fs (DSPAt p) (DSPIssue e) =
    (let reply = dsp_call serve vs start fs 2 e.ds_count e.ds_witness p e 0 in
     (dsp_wire e reply,
      case dsp_row e of NONE => DSPAt p | SOME row =>
        if reply = 7 :: df_offer vs start p.ds_clock e.ds_post p.ds_key p.ds_warrant row
        then DSPSent p e (TL reply) else DSPAt p)) /\
  dsp_step serve vs start fs (DSPSent p saved offer) (DSPReturn e a) =
    (if dsp_envelope saved <> dsp_envelope e
     then (DSPWrongCase (dsp_envelope saved) (dsp_envelope e),DSPSent p saved offer)
     else
       let reply = dsp_call serve vs start fs 3 saved.ds_count
                     (saved.ds_witness ++ offer) p e a in
       case dsp_row e of NONE => (dsp_wire e reply, DSPSent p saved offer)
       | SOME row =>
         if reply <> df_value vs start p.ds_clock e.ds_post p.ds_key p.ds_warrant a row
         then (dsp_wire e reply,DSPSent p saved offer)
         else if dsp_link p (dsp_marks e row) a
         then (dsp_wire e reply,DSPAt (dsp_arrive p e row a))
         else (DSPDisconnected (THE p.ds_prior) (rq_ticket_move (dsp_marks e row) a) reply,
               DSPSent p saved offer)) /\
  dsp_step serve vs start fs (DSPAt p) (DSPReturn e a) = (DSPWrongPhase,DSPAt p) /\
  dsp_step serve vs start fs (DSPSent p saved offer) (DSPIssue e) =
    (DSPWrongPhase,DSPSent p saved offer)
End

Theorem dsp_issued:
  (dsp_step serve vs start fs (DSPAt p) (DSPIssue e) = (obs,DSPSent u saved offer)) <=>
  ?row. dsp_row e = SOME row /\
    offer = df_offer vs start p.ds_clock e.ds_post p.ds_key p.ds_warrant row /\
    dsp_call serve vs start fs 2 e.ds_count e.ds_witness p e 0 = 7 :: offer /\
    obs = dsp_wire e (7 :: offer) /\ u = p /\ saved = e
Proof
  simp[dsp_step_def,LET_THM] >> Cases_on `dsp_row e` >> simp[] >>
  rw[] >> gvs[] >> metis_tac[]
QED

Theorem dsp_returned:
  (dsp_step serve vs start fs (DSPSent p saved offer) (DSPReturn e a) = (obs,DSPAt t)) <=>
  ?row. dsp_envelope saved = dsp_envelope e /\ dsp_row e = SOME row /\
    dsp_call serve vs start fs 3 saved.ds_count (saved.ds_witness ++ offer) p e a =
      df_value vs start p.ds_clock e.ds_post p.ds_key p.ds_warrant a row /\
    dsp_link p (dsp_marks e row) a /\ t = dsp_arrive p e row a /\
    obs = dsp_wire e (df_value vs start p.ds_clock e.ds_post p.ds_key p.ds_warrant a row)
Proof
  simp[dsp_step_def,LET_THM] >> Cases_on `dsp_row e` >> simp[] >>
  rw[] >> gvs[] >> metis_tac[]
QED
