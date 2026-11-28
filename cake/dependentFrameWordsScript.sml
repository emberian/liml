Theory dependentFrameWords
Ancestors requestGrowthWire requestConversionWire calculusWire natFrames list option pair

(* A capture carries its own checked source programs, clock words and
   lexical values. A receiver supplies the evidence database for replay.
   An empty fact field inside the archived growth packet records this
   separation in the bytes handled by the native worker. *)
Definition df_frame_def:
  df_frame count witness m sel old fresh donors seams vs start pre post l r w a B =
    count :: LENGTH witness :: (witness ++
      rg_packet m sel old fresh donors seams [] vs start pre post l r w a B)
End

Definition df_parse_frame_def:
  df_parse_frame (count::n::ws) =
    (case take_fields n ws of NONE => NONE | SOME (witness,tape) =>
     case rg_parse tape of
       SOME (m,sel,old,fresh,donors,seams,[],vs,start,pre,post,l,r,w,a,B) =>
         SOME (count,witness,m,sel,old,fresh,donors,seams,vs,start,pre,post,l,r,w,a,B)
     | _ => NONE) /\
  df_parse_frame _ = NONE
End

Definition df_parse_capture_def:
  df_parse_capture (nread::ws) =
    (case rg_parse ws of NONE => NONE | SOME req => SOME (nread,req)) /\
  df_parse_capture [] = NONE
End

Definition df_parse_reopen_def:
  df_parse_reopen (nf::ws) =
    (case rc_read_facts nf ws of NONE => NONE | SOME (fs,archive) =>
     case df_parse_frame archive of NONE => NONE | SOME frame => SOME (fs,frame)) /\
  df_parse_reopen [] = NONE
End

(* The overlay has its own selector, births, donors, seams and current cut.
   Keep that proposal and the exact old frame available as distinct values. *)
Definition df_parse_grow_def:
  df_parse_grow (m::sel::nf::nd::ns::nc::ws) =
    (if 2 < m then NONE else
     case take_fields nf ws of NONE => NONE | SOME (fresh,r1) =>
     case rg_read_rows nd r1 of NONE => NONE | SOME (donors,r2) =>
     case take_pairs ns r2 of NONE => NONE | SOME (seams,r3) =>
     case rc_read_facts nc r3 of NONE => NONE | SOME (fs,archive) =>
     case df_parse_frame archive of NONE => NONE | SOME frame =>
       SOME (m,sel,fresh,donors,seams,fs,frame)) /\
  df_parse_grow _ = NONE
End

Definition df_capture_packet_def:
  df_capture_packet nread m sel old fresh donors seams fs vs start pre post l r w a B =
    0n :: nread :: rg_packet m sel old fresh donors seams fs vs start pre post l r w a B
End

Definition df_reopen_packet_def:
  df_reopen_packet fs archive = 1n :: LENGTH fs :: (rc_write_facts fs ++ archive)
End

Definition df_grow_packet_def:
  df_grow_packet m sel fresh donors seams fs archive =
    2n :: m :: sel :: LENGTH fresh :: LENGTH donors :: LENGTH seams :: LENGTH fs ::
    (fresh ++ rg_write_rows donors ++ pack_pairs seams ++ rc_write_facts fs ++ archive)
End

Definition df_wire_with_def:
  df_wire_with serve [] = [2n] /\
  df_wire_with serve (action::ws) =
    if action = 0 then
      (case df_parse_capture ws of
        NONE => [2] | SOME (nread,m,sel,old,fresh,donors,seams,fs,vs,s,pre,post,l,r,w,a,B) =>
        serve 0 nread [] m sel old fresh donors seams fs vs s pre post l r w a B)
    else if action = 1 then
      (case df_parse_reopen ws of
        NONE => [2] | SOME (fs,nread,wit,m,sel,old,fresh,donors,seams,vs,s,pre,post,l,r,w,a,B) =>
        serve 1 nread wit m sel old fresh donors seams fs vs s pre post l r w a B)
    else if action = 2 then
      (case df_parse_grow ws of
        NONE => [2] | SOME (m,sel,more,rows,rim,fs,nread,wit,archM,archSel,old,fresh,donors,seams,vs,s,pre,post,l,r,w,a,B) =>
        serve 1 nread wit m sel old (fresh ++ more) (donors ++ rows) (seams ++ rim) fs vs s pre post l r w a B)
    else [2]
End
