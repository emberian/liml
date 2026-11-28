Theory residentExperimentWire
Ancestors residentExperimentWords residentExperiment replyExperimentMachine replyProtocolService
          framedFutureObservation framedAdaptive fieldRegraftArchive fieldRegraftFlight
          replyAdaptive replyProtocolObservation dependentFrameDemand calculusWire natFrames
          list rich_list option pair pred_set

Definition rew_view_def:
  rew_view receipt frame (xs,fs) =
   case ff_observe receipt (rp_wire (rp_packet fs xs frame)) of NONE => RPOInvalid | SOME h => h
End

Definition rew_show_def:
  rew_show RPOInvalid = [1n] /\
  rew_show (RPONeeds ds) = 2::LENGTH ds::rc_write_facts ds /\
  rew_show (RPOOpen (RPOField NONE)) = [3] /\
  rew_show (RPOOpen (RPOField (SOME (r,k)))) = [4;r;k] /\
  rew_show (RPOOpen (RPOResult NONE v)) = [5;v] /\
  rew_show (RPOOpen (RPOResult (SOME (r,k)) v)) = [6;r;k;v]
End

Definition rew_output_def:
  rew_output status cap xs fs seen =
    1n::LENGTH status::LENGTH cap::LENGTH xs::LENGTH fs::LENGTH seen::
      (status ++ cap ++ xs ++ rc_write_facts fs ++ FLAT (MAP rew_show seen))
End

Definition rew_run_def:
  rew_run fuel rows pc old xs fs receipt frame =
    let stages = TAKE fuel (DROP pc rows);
        (screens,n,bank,(ys,gs),err) = reo_run (rew_view receipt frame) stages old (xs,fs);
        next = pc+n;
        status = if NULL err then (if next = LENGTH rows then [0] else [1]) else err
    in rew_output status (rew_save rows next bank) ys gs screens
End

(* 0 is the outer rejection envelope. An accepted envelope starts with 1,
   even if a typed send was refused after several completed instructions. *)
Definition rew_serve_def:
  rew_serve fuel cap xs fs frame =
    case rew_restore cap of NONE => [0n;2] | SOME (rows,pc,old) =>
    case frg_read_archive frame of NONE => [0;6] | SOME (a,past,p,flight) =>
    case frg_flight flight a of NONE => [0;8] | SOME (G,env,orig,receipt,need) =>
    let missing = df_missing fs need in
      if NULL missing then rew_run fuel rows pc old xs fs receipt frame
      else 0::7::LENGTH missing::rc_write_facts missing
End

Definition rew_packet_def:
  rew_packet fuel cap xs fs frame =
    1n::fuel::LENGTH cap::LENGTH xs::LENGTH fs::(cap ++ xs ++ rc_write_facts fs ++ frame)
End

Definition rew_wire_def:
  rew_wire (1::fuel::nc::nx::nf::data) =
   (case take_fields nc data of NONE => [0n;2] | SOME (cap,rest) =>
    case take_fields nx rest of NONE => [0;2] | SOME (xs,rest') =>
    case rc_read_facts nf rest' of NONE => [0;2] | SOME (fs,frame) =>
      rew_serve fuel cap xs fs frame) /\
  rew_wire _ = [0;2]
End

Theorem rew_packet_run:
  rew_wire (rew_packet fuel cap xs fs frame) = rew_serve fuel cap xs fs frame
Proof simp[rew_wire_def,rew_packet_def,GSYM APPEND_ASSOC,Excl "APPEND_ASSOC",
           rc_read_write_facts,take_fields_append]
QED

Theorem rew_funded_run:
  rew_restore cap = SOME(rows,pc,old) /\ rem_read frame fs = SOME(G,env,p,past,r) ==>
  rew_wire (rew_packet fuel cap xs fs frame) = rew_run fuel rows pc old xs fs r frame
Proof
  simp[rew_packet_run,rem_read_def,AllCaseEqs()] >> rpt strip_tac >>
  gvs[rew_serve_def,LET_THM]
QED

Theorem rew_funded_view:
  rem_read frame fs = SOME(G,env,p,past,r) ==>
  rew_view r frame (xs,fs) = rpa_pin G env p past (xs,fs)
Proof
  simp[rem_read_exact] >> rpt strip_tac >> gvs[] >>
  `ff_observe r (rp_wire (rp_packet fs xs (rp_archive a past p flight))) =
   SOME (rpa_pin G env p past (xs,fs))` by metis_tac[ffa_wire_render,ff_observe_render] >>
  simp[rew_view_def]
QED

Theorem rew_feedback_play:
  reo_run (rew_view r frame) rows (reo_old init hist) (xs,fs) = (seen,n,bank,endst,err) /\
  err <> [3] /\ rem_read frame fs = SOME(G,env,p,past,r) ==>
  rem_play r frame (xs,fs) hist (MAP (reo_policy init) rows) seen
Proof
  strip_tac >>
  `!ys gift. rew_view r frame (ys,gift ++ fs) = rpa_pin G env p past (ys,gift ++ fs)` by
    (rpt gen_tac >> irule rew_funded_view >> fs[rem_read_exact,SUBSET_DEF] >> metis_tac[MEM_APPEND]) >>
  `rpa_same (rew_view r frame) (rpa_pin G env p past) (xs,fs)`
    by metis_tac[rpa_growing_congruence,APPEND] >>
  metis_tac[reo_policy_adequate,rpa_strategies,rem_read_play]
QED
