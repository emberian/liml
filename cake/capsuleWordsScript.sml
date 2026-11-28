Theory capsuleWords
Ancestors openImage requestConversionWire natFrames list option pair arithmetic

(* Every non-scalar field is length-delimited. The reader takes exactly
   the rows it declares and leaves a suffix for the next field. *)
Definition oi_read_ins_def:
  oi_read_ins [] = NONE /\
  oi_read_ins (opn::ws) =
    if opn = 0 then
      (case ws of b::l::c::rest => SOME (OIStop b l c,rest) | _ => NONE)
    else if opn = 1 then
      (case ws of k::d::n::xs =>
         (case take_pairs n xs of
            SOME (cases,rest) => SOME (OIAsk k cases d,rest) | NONE => NONE)
       | _ => NONE)
    else if opn = 2 then
      (case ws of g::b::l::c::rest => SOME (OIPut g b l c,rest) | _ => NONE)
    else NONE
End

Definition oi_write_ins_def:
  oi_write_ins (OIStop b l c) = [0n;b;l;c] /\
  oi_write_ins (OIAsk k cases d) = 1::k::d::LENGTH cases::pack_pairs cases /\
  oi_write_ins (OIPut g b l c) = [2;g;b;l;c]
End

Definition oi_read_event_def:
  oi_read_event (k::a::bit::ws) =
    (case rq_bool bit of SOME c => SOME ((k,a,c),ws) | NONE => NONE) /\
  oi_read_event _ = NONE
End

Definition oi_write_event_def:
  oi_write_event (k,a,c) = [k;a;rq_bit c]
End

Definition oi_pack_events_def:
  oi_pack_events events = FLAT (MAP oi_write_event events)
End

Definition oi_read_rows_def:
  oi_read_rows read 0 ws = SOME ([],ws) /\
  oi_read_rows read (SUC n) ws =
    case read ws of NONE => NONE | SOME (x,tail) =>
      case oi_read_rows read n tail of NONE => NONE | SOME (xs,rest) => SOME (x::xs,rest)
End

Definition oi_read_block_def:
  oi_read_block read [] = NONE /\
  oi_read_block read (n::ws) = oi_read_rows read n ws
End

Definition oi_write_block_def:
  oi_write_block emit xs = LENGTH xs :: FLAT (MAP emit xs)
End

Definition oi_read_grants_def:
  oi_read_grants [] = NONE /\
  oi_read_grants (n::ws) =
    (case take_fields n ws of SOME (grants,[]) => SOME grants | _ => NONE)
End

Definition oi_parse_def:
  oi_parse (entry::fuel::ws) =
    (case oi_read_block oi_read_ins ws of NONE => NONE | SOME (old,r1) =>
     case oi_read_block oi_read_ins r1 of NONE => NONE | SOME (new,r2) =>
     case oi_read_block oi_read_event r2 of NONE => NONE | SOME (tape,r3) =>
     case oi_read_block oi_read_event r3 of NONE => NONE | SOME (facts,r4) =>
     case oi_read_grants r4 of NONE => NONE | SOME grants =>
       SOME (old,new,entry,tape,facts,grants,fuel)) /\
  oi_parse _ = NONE
End

Definition oi_packet_def:
  oi_packet old new entry tape facts grants fuel =
    entry::fuel::(oi_write_block oi_write_ins old ++ oi_write_block oi_write_ins new ++
    oi_write_block oi_write_event tape ++ oi_write_block oi_write_event facts ++ LENGTH grants::grants)
End
