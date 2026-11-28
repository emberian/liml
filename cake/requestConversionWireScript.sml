Theory requestConversionWire
Ancestors
  requestTransport calculusWire calculusFrames natFrames list option pair

(* A clock is a word of idle/swap instructions. Reject unknown instructions
   before checking the request so an invalid word cannot alias a valid one. *)
Definition rq_bool_def:
  rq_bool n = if n = 0n then SOME F else if n = 1 then SOME T else NONE
End

Definition rq_read_bits_def:
  rq_read_bits 0 (xs:num list) = SOME ([],xs) /\
  rq_read_bits (SUC n) [] = NONE /\
  rq_read_bits (SUC n) (x::xs) =
    case rq_bool x of NONE => NONE | SOME b =>
      case rq_read_bits n xs of NONE => NONE | SOME (bs,rest) => SOME (b::bs,rest)
End

Theorem rq_bool_bit[simp]:
  rq_bool (rq_bit b) = SOME b
Proof
  Cases_on `b` >> simp[rq_bool_def,rq_bit_def]
QED

Theorem rq_read_mapped_bits[simp]:
  !bs rest. rq_read_bits (LENGTH bs) (MAP rq_bit bs ++ rest) = SOME (bs,rest)
Proof
  Induct >> simp[rq_read_bits_def]
QED

Definition rq_parse_def:
  rq_parse (nf::nv::s::np::nq::warrant::reply::ws) =
    (case rq_bool s of NONE => NONE | SOME start =>
     case rc_read_facts nf ws of NONE => NONE | SOME (fs,t0) =>
     case take_fields nv t0 of NONE => NONE | SOME (vals,t1) =>
     case rq_read_bits np t1 of NONE => NONE | SOME (prefix,t2) =>
     case rq_read_bits nq t2 of NONE => NONE | SOME (suffix,tape) =>
     case rc_unpack tape [] of
       SOME [FType B;FTerm body;FTerm rhs;FTerm lhs] =>
         SOME (fs,vals,start,prefix,suffix,lhs,rhs,warrant,reply,body,B)
     | _ => NONE) /\
  rq_parse _ = NONE
End

Definition rq_wire_with_def:
  rq_wire_with run ws =
    case rq_parse ws of NONE => [2n] |
      SOME (fs,vals,start,prefix,suffix,lhs,rhs,warrant,reply,body,B) =>
        run fs vals start prefix suffix lhs rhs warrant reply body B
End

Definition rq_packet_def:
  rq_packet fs vals start prefix suffix lhs rhs warrant reply body B =
    LENGTH fs :: LENGTH vals :: rq_bit start :: LENGTH prefix :: LENGTH suffix ::
    warrant :: reply :: (rc_write_facts fs ++ vals ++ MAP rq_bit prefix ++ MAP rq_bit suffix ++
    rc_pack_term lhs ++ rc_pack_term rhs ++ rc_pack_term body ++ rc_pack_type B)
End

Theorem rq_parse_packet[simp]:
  rq_parse (rq_packet fs vals start prefix suffix lhs rhs warrant reply body B) =
     SOME (fs,vals,start,prefix,suffix,lhs,rhs,warrant,reply,body,B)
Proof
  `!st. rc_unpack (rc_pack_type B) st = SOME (FType B::st)`
    by metis_tac[rc_unpack_type_prefix,APPEND_NIL,rc_unpack_def] >>
  simp[rq_parse_def,rq_packet_def,GSYM APPEND_ASSOC,Excl "APPEND_ASSOC",
       take_fields_append,rc_unpack_term_prefix]
QED

Theorem rq_packet_with:
  rq_wire_with run (rq_packet fs vals start prefix suffix lhs rhs warrant reply body B) =
    run fs vals start prefix suffix lhs rhs warrant reply body B
Proof
  simp[rq_wire_with_def]
QED
