Theory dependentFlightWords
Ancestors dependentFrameWords list option pair

(* Issuing on a captured fiber uses the reopen or extension packet with a
   different action tag. A return carries a reply, current facts, and the
   issued frame. The transport, selected branch, and continuation all live
   inside that frame. *)
Definition df_issue_packet_def:
  df_issue_packet fs archive = 0n :: TL (df_reopen_packet fs archive)
End

Definition df_issue_growth_packet_def:
  df_issue_growth_packet m sel more rows rim fs archive =
    1n :: TL (df_grow_packet m sel more rows rim fs archive)
End

Definition df_return_packet_def:
  df_return_packet reply fs archive =
    2n :: reply :: TL (df_reopen_packet fs archive)
End

Definition df_flight_with_def:
  df_flight_with serve [] = [2n] /\
  df_flight_with serve (action::ws) =
    if action < 2 then
      df_wire_with (λignored. serve 2n) (SUC action::ws)
    else if action = 2 then
      (case ws of [] => [2] | reply::archive =>
       case df_parse_reopen archive of
         SOME (fs,nread,wit,m,sel,old,fresh,donors,seams,vs,s,pre,post,l,r,w,a,B) =>
           if a = 0 /\ LENGTH wit = nread + 6 then
             serve 3 nread wit m sel old fresh donors seams fs vs s pre post l r w reply B
           else [2]
       | NONE => [2])
    else [2]
End
