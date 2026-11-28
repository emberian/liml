Theory requestGrowthWire
Ancestors
  requestConversionWire calculusWire calculusFrames natFrames list option pair

(* A branch is delimited by both clock length and source length. The
   postfix parser must return exactly one term inside its own frame. *)
Definition rg_read_row_def:
  rg_read_row (id::nc::nt::ws) =
    (case rq_read_bits nc ws of NONE => NONE | SOME (clock,t0) =>
     case take_fields nt t0 of NONE => NONE | SOME (tape,rest) =>
     case rc_unpack tape [] of
       SOME [FTerm body] => SOME ((id,clock,body),rest)
     | _ => NONE) /\
  rg_read_row _ = NONE
End

Definition rg_write_row_def:
  rg_write_row (id,clock,body) =
    id::LENGTH clock::LENGTH (rc_pack_term body)::
    (MAP rq_bit clock ++ rc_pack_term body)
End

Definition rg_read_rows_def:
  rg_read_rows 0 ws = SOME ([],ws) /\
  rg_read_rows (SUC n) ws =
    case rg_read_row ws of NONE => NONE | SOME (x,t0) =>
    case rg_read_rows n t0 of NONE => NONE | SOME (xs,rest) =>
      SOME (x::xs,rest)
End

Definition rg_write_rows_def:
  rg_write_rows [] = [] /\
  rg_write_rows (x::xs) = rg_write_row x ++ rg_write_rows xs
End

Theorem rg_unpack_one[simp]:
  rc_unpack (rc_pack_term t) [] = SOME [FTerm t]
Proof
  metis_tac[rc_unpack_term_prefix,APPEND_NIL,rc_unpack_def]
QED

Theorem rg_row_append[simp]:
  !x rest. rg_read_row (rg_write_row x ++ rest) = SOME (x,rest)
Proof
  rpt gen_tac >> PairCases_on `x` >>
  simp[rg_read_row_def,rg_write_row_def,GSYM APPEND_ASSOC,Excl "APPEND_ASSOC",take_fields_append]
QED

Theorem rg_rows_append[simp]:
  !xs rest. rg_read_rows (LENGTH xs) (rg_write_rows xs ++ rest) = SOME (xs,rest)
Proof
  Induct >> simp[rg_read_rows_def,rg_write_rows_def,GSYM APPEND_ASSOC,Excl "APPEND_ASSOC"]
QED

Definition rg_read_context_def:
  rg_read_context (nf::nv::s::np::nq::w::a::ws) =
    (case rq_bool s of NONE => NONE | SOME start =>
     case rc_read_facts nf ws of NONE => NONE | SOME (fs,t0) =>
     case take_fields nv t0 of NONE => NONE | SOME (vs,t1) =>
     case rq_read_bits np t1 of NONE => NONE | SOME (pre,t2) =>
     case rq_read_bits nq t2 of NONE => NONE | SOME (post,tape) =>
     case rc_unpack tape [] of
       SOME [FType B;FTerm r;FTerm l] => SOME (fs,vs,start,pre,post,l,r,w,a,B)
     | _ => NONE) /\
  rg_read_context _ = NONE
End

Definition rg_context_packet_def:
  rg_context_packet fs vs start pre post l r w a B =
    LENGTH fs::LENGTH vs::rq_bit start::LENGTH pre::LENGTH post::w::a::
    (rc_write_facts fs ++ vs ++ MAP rq_bit pre ++ MAP rq_bit post ++
     rc_pack_term l ++ rc_pack_term r ++ rc_pack_type B)
End

Theorem rg_context_inverse[simp]:
  rg_read_context (rg_context_packet fs vs start pre post l r w a B) =
    SOME (fs,vs,start,pre,post,l,r,w,a,B)
Proof
  `!st. rc_unpack (rc_pack_type B) st = SOME (FType B::st)`
    by metis_tac[rc_unpack_type_prefix,APPEND_NIL,rc_unpack_def] >>
  simp[rg_read_context_def,rg_context_packet_def,GSYM APPEND_ASSOC,Excl "APPEND_ASSOC",
       take_fields_append,rc_unpack_term_prefix]
QED

Definition rg_parse_def:
  rg_parse (mode::sel::no::nf::nd::ns::ws) =
    (if 2 < mode then NONE else
     case rg_read_rows no ws of NONE => NONE | SOME (old,t0) =>
     case take_fields nf t0 of NONE => NONE | SOME (fresh,t1) =>
     case rg_read_rows nd t1 of NONE => NONE | SOME (donors,t2) =>
     case take_pairs ns t2 of NONE => NONE | SOME (seams,t3) =>
     case rg_read_context t3 of NONE => NONE | SOME ctx =>
       SOME (mode,sel,old,fresh,donors,seams,ctx)) /\
  rg_parse _ = NONE
End

Definition rg_packet_def:
  rg_packet mode sel old fresh donors seams fs vs start pre post l r w a B =
    mode::sel::LENGTH old::LENGTH fresh::LENGTH donors::LENGTH seams::
    (rg_write_rows old ++ fresh ++ rg_write_rows donors ++ pack_pairs seams ++
     rg_context_packet fs vs start pre post l r w a B)
End

Theorem rg_parse_packet[simp]:
  mode <= 2 ==>
  rg_parse (rg_packet mode sel old fresh donors seams fs vs s pre post l r w a B) =
    SOME (mode,sel,old,fresh,donors,seams,fs,vs,s,pre,post,l,r,w,a,B)
Proof
  simp[rg_packet_def,rg_parse_def,GSYM APPEND_ASSOC,Excl "APPEND_ASSOC",
       take_fields_append,take_pairs_pack]
QED

Definition rg_wire_with_def:
  rg_wire_with run ws =
    case rg_parse ws of NONE => [2n]
    | SOME (mode,sel,old,fresh,donors,seams,fs,vs,s,pre,post,l,r,w,a,B) =>
        run mode sel old fresh donors seams fs vs s pre post l r w a B
End

Theorem rg_packet_with:
  mode <= 2 ==>
  rg_wire_with run (rg_packet mode sel old fresh donors seams fs vs s pre post l r w a B) =
    run mode sel old fresh donors seams fs vs s pre post l r w a B
Proof simp[rg_wire_with_def]
QED
