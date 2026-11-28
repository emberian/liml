Theory conversionSourceFrame
Ancestors
  conversionSource dependentFrame dependentFrameKey dependentFrameWarrant
  residentCalculus openImage list option pair sum arithmetic

(* The archive contains the lexical telescope and the two shores of the
   branch table. Live facts belong to the cut where an action is performed. *)
Datatype:
  sdf_request = <| sdf_mode : num; sdf_selected : num;
    sdf_old : (num # bool list # rc_term) list;
    sdf_fresh : num list; sdf_donors : (num # bool list # rc_term) list;
    sdf_seams : (num # num) list; sdf_env : num list; sdf_start : bool;
    sdf_pre : bool list; sdf_post : bool list; sdf_lhs : rc_term;
    sdf_rhs : rc_term; sdf_warrant : num; sdf_reply : num; sdf_type : rc_ty |>
End

Datatype:
  sdf_phase = SDFOpen | SDFCaptured num (num list)
            | SDFIssued num (num list) | SDFTerminal (num list)
End

Datatype:
  sdf_frame = <| sdf_req : sdf_request; sdf_phase : sdf_phase;
                 sdf_facts : (num # num # num) list |>
End

Datatype:
  sdf_overlay = SDFKeep | SDFGrow num num (num list)
                    ((num # bool list # rc_term) list) ((num # num) list)
End

Datatype:
  sdf_action = SDFCapture num | SDFReload sdf_overlay
             | SDFIssue sdf_overlay | SDFReturn num
End

Datatype:
  sdf_error = SDFWrongPhase
End

Definition sdf_grow_def:
  sdf_grow SDFKeep q = q /\
  sdf_grow (SDFGrow m i fresh ds ss) q =
    q with <| sdf_mode := m; sdf_selected := i;
      sdf_fresh := q.sdf_fresh ++ fresh; sdf_donors := q.sdf_donors ++ ds;
      sdf_seams := q.sdf_seams ++ ss |>
End

Definition sdf_raw_def:
  sdf_raw action n tape fs q a =
    df_run action n tape q.sdf_mode q.sdf_selected q.sdf_old q.sdf_fresh
      q.sdf_donors q.sdf_seams fs q.sdf_env q.sdf_start q.sdf_pre q.sdf_post
      q.sdf_lhs q.sdf_rhs q.sdf_warrant a q.sdf_type
End

(* Preserve native response tags, including denials, conflicts, and holes.
   A return gets the original prefix followed by the entire issued offer.
   Zero is the transmitted provisional reply in a flight image. *)
Definition sdf_record_def:
  sdf_record q fs ph = <| sdf_req := q; sdf_phase := ph; sdf_facts := fs |>
End

Definition sdf_apply_def:
  sdf_apply action n tape fs q a =
    let out = sdf_raw action n tape fs q a in
      case out of [] => sdf_record q fs (SDFTerminal [])
      | h::rest =>
        if action = 0 /\ h = 5 then sdf_record q fs (SDFCaptured n rest)
        else if action = 2 /\ h = 7 then
          sdf_record (q with sdf_reply := 0) fs (SDFIssued n (tape ++ rest))
        else sdf_record q fs (SDFTerminal out)
End

Definition sdf_drive_def:
  sdf_drive fs q ph op =
    case (ph,op) of
      (SDFOpen,SDFCapture n) => INR (sdf_apply 0 n [] fs q q.sdf_reply)
    | (SDFCaptured n tape,SDFReload g) =>
        INR (sdf_apply 1 n tape fs (sdf_grow g q) q.sdf_reply)
    | (SDFCaptured n tape,SDFIssue g) =>
        INR (sdf_apply 2 n tape fs (sdf_grow g q) q.sdf_reply)
    | (SDFIssued n tape,SDFReturn a) =>
        if q.sdf_reply = 0 /\ LENGTH tape = n + 6 then
          INR (sdf_apply 3 n tape fs q a)
        else INL SDFWrongPhase
    | _ => INL SDFWrongPhase
End

Definition sdf_act_def:
  sdf_act live origin = sdf_drive live.sdf_facts origin.sdf_req origin.sdf_phase
End

(* A source guard reads decoded response fields. Captures expose their
   completed prefix. An issued offer exposes key, ports, clock and tickets.
   The archive still retains the complete tape used at the return boundary. *)
Definition sdf_words_def:
  sdf_words SDFOpen = [] /\
  sdf_words (SDFCaptured n tape) = 5 :: tape /\
  sdf_words (SDFIssued n tape) = 7 :: DROP n tape /\
  sdf_words (SDFTerminal out) = out
End

Definition sdf_read_def:
  sdf_read frame i = oi_fetch (sdf_words frame.sdf_phase) i
End

Theorem sdf_replay_live_cut:
  sdf_act live (origin with sdf_facts := historical) op =
  sdf_act live origin op
Proof simp[sdf_act_def]
QED

Theorem sdf_compile_exact:
  cs_exec sdf_read sdf_act (cs_compile p) st = cs_eval sdf_read sdf_act p st
Proof simp[cs_compile_exact]
QED

(* The prefix bound comes from the executed worker, not the wire decoder.
   A zero or out-of-telescope capture cannot fabricate a suspended cut. *)
Theorem sdf_invalid_capture:
  q.sdf_mode <= 2 /\ (n = 0 \/ SUC (LENGTH q.sdf_env) < n) ==>
    sdf_act live (sdf_record q historical SDFOpen) (SDFCapture n) =
      INR (sdf_record q live.sdf_facts (SDFTerminal [0]))
Proof
  strip_tac >> `~(2 < q.sdf_mode)` by decide_tac >>
  simp[sdf_act_def,sdf_drive_def,sdf_record_def,sdf_apply_def,sdf_raw_def,
       df_run_def,df_prepare_def,df_pending_def,LET_THM]
QED

Theorem sdf_return_split:
  LENGTH prefix = n /\ LENGTH sent = 6 /\ q.sdf_reply = 0 ==>
  sdf_act live (sdf_record q historical (SDFIssued n (prefix ++ sent)))
          (SDFReturn a) =
    INR (sdf_apply 3 n (prefix ++ sent) live.sdf_facts q a)
Proof simp[sdf_act_def,sdf_drive_def,sdf_record_def]
QED

(* This source selects a newly born callback, then reads the clock word
   sent by that callback and supplies the response for its chart. *)
Definition sdf_clock_program_def:
  sdf_clock_program grow clock on_match otherwise =
    CSSeq (CSDo (CSPast 0) (SDFIssue grow))
      (CSIf CSNow 0 7
        (CSIf CSNow 4 clock (CSDo CSNow (SDFReturn on_match))
                            (CSDo CSNow (SDFReturn otherwise))) CSId)
End

(* The reply has the dependent family indexed by the original port and
   the lexical key. Variable zero returns an inhabitant in that family. *)
Definition sdf_lexical_def:
  sdf_lexical =
    <| sdf_mode := 0; sdf_selected := 0; sdf_old := []; sdf_fresh := [];
       sdf_donors := []; sdf_seams := []; sdf_env := [7]; sdf_start := F;
       sdf_pre := []; sdf_post := []; sdf_lhs := RLet (RVar 0) (RVar 0);
       sdf_rhs := RVar 0; sdf_warrant := 12; sdf_reply := 19;
       sdf_type := RGround (RAdd (RLit 2) (RVar 3)) (RVar 4) |>
End

Definition sdf_birth_def:
  sdf_birth swapped = SDFGrow 2 42 [42] [(42,[swapped],RVar 0)] []
End

Definition sdf_grants_def:
  sdf_grants = [(0n,7n,12n); (1,7,13); (2,7,20); (3,7,21); (2,7,30)]
End

Definition sdf_saved_def:
  sdf_saved = sdf_apply 0 1 [] [] sdf_lexical sdf_lexical.sdf_reply
End

Definition sdf_enter_def:
  sdf_enter live saved fuel =
    <| cs_history := [live; saved]; cs_path := []; cs_fuel := fuel |>
End

Definition sdf_initial_def:
  sdf_initial fs saved fuel = sdf_enter (sdf_record sdf_lexical fs SDFOpen) saved fuel
End

Definition sdf_observation_def:
  sdf_observation (status,st) =
    (status, sdf_words (HD st.cs_history).sdf_phase, st.cs_fuel,
     MAP (λev. FST (SND ev)) st.cs_path)
End

Theorem sdf_issued_image:
  sdf_raw 2 n tape fs q a = 7::offer ==>
  sdf_apply 2 n tape fs q a =
    sdf_record (q with sdf_reply := 0) fs (SDFIssued n (tape ++ offer))
Proof simp[sdf_apply_def,LET_THM]
QED

Theorem sdf_terminal_words:
  sdf_words (sdf_apply 3 n tape fs q a).sdf_phase = sdf_raw 3 n tape fs q a
Proof
  Cases_on `sdf_raw 3 n tape fs q a` >>
  simp[sdf_apply_def,sdf_record_def,sdf_words_def,LET_THM]
QED

Theorem sdf_raw_provisional:
  sdf_raw ph n tape fs (q with sdf_reply := placeholder) a = sdf_raw ph n tape fs q a
Proof simp[sdf_raw_def]
QED

(* For every captured program and growth overlay, a successful six-word
   issue determines which actual reply this source will submit. The return
   is the full worker result, including refusals and current obligations. *)
Triviality sdf_fetch_fields:
  oi_fetch (x::xs) 1 = oi_fetch xs 0 /\ oi_fetch (x::xs) 4 = oi_fetch xs 3
Proof EVAL_TAC
QED

Theorem sdf_compiled_clock_exact:
  LENGTH tape = n /\ LENGTH offer = 6 /\
  sdf_raw 2 n tape live.sdf_facts (sdf_grow g q) q.sdf_reply = 7::offer ==>
  let a = if oi_fetch offer 3 = SOME clock then yes else no in
  sdf_observation (cs_exec sdf_read sdf_act
    (cs_compile (sdf_clock_program g clock yes no))
    (sdf_enter live (sdf_record q historical (SDFCaptured n tape)) (SUC (SUC fuel)))) =
    (CSOK, sdf_raw 3 n (tape ++ offer) live.sdf_facts (sdf_grow g q) a,
     fuel, [SDFReturn a; SDFIssue g])
Proof
  strip_tac >> drule sdf_issued_image >> strip_tac >>
  Cases_on `oi_fetch offer 3 = SOME clock` >>
  simp[LET_THM,cs_compile_exact,cs_eval_def,sdf_clock_program_def,sdf_enter_def,
       cs_step_def,cs_bind_def,cs_condition_def,cs_branch_def,cs_at_def,
       sdf_act_def,sdf_drive_def,sdf_observation_def,sdf_read_def,
       sdf_words_def,sdf_record_def,oi_fetch_def,sdf_fetch_fields,DROP_APPEND2,
       sdf_terminal_words,sdf_raw_provisional]
QED

Theorem sdf_capture_open_key:
  sdf_saved.sdf_phase = SDFCaptured 1 [0]
Proof EVAL_TAC
QED

Theorem sdf_compiled_clock_branch:
  !swapped.
  sdf_observation (cs_exec sdf_read sdf_act
    (cs_compile (sdf_clock_program (sdf_birth swapped) 3 21 30))
    (sdf_initial sdf_grants sdf_saved 2)) =
  (CSOK, if swapped then [1;7;0;1;3;12;13;20;21;20]
         else [1;7;0;0;2;12;12;30;30;30], 0,
   [SDFReturn (if swapped then 21 else 30); SDFIssue (sdf_birth swapped)])
Proof Cases >> EVAL_TAC
QED

Theorem sdf_revoked_in_flight:
  let issued = sdf_apply 2 1 [0] sdf_grants (sdf_grow (sdf_birth T) sdf_lexical) 19;
      now = FILTER (λf. f <> (1,7,13)) sdf_grants
  in sdf_observation (cs_exec sdf_read sdf_act
        (cs_compile (CSDo (CSPast 0) (SDFReturn 21))) (sdf_initial now issued 1)) =
     (CSOK, [6;1;1;7;13], 0, [SDFReturn 21])
Proof EVAL_TAC
QED
