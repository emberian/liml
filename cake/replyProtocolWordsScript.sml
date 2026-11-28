Theory replyProtocolWords
Ancestors
  replyProtocolCut replyProtocol calculusCanonical calculusFrames natFrames list pair option

(* Each row contains one postfix instruction. Its arguments use the same
   typed term stack as ordinary resident code. Its children are programs
   already on the protocol stack. *)
Definition rp_rows_def:
  rp_rows (RPReturn A t) = [0n::(rc_pack_type A ++ rc_pack_term t)] /\
  rp_rows (RPRead A p) = rp_rows p ++ [1n::rc_pack_type A] /\
  rp_rows (RPIf a b p q) =
    rp_rows p ++ rp_rows q ++ [2n::(rc_pack_term a ++ rc_pack_term b)]
End

Definition rp_assemble_def:
  rp_assemble ([]:num list) st = NONE /\
  rp_assemble (tag::tape) st =
    if tag = 0 then
      (case rc_unpack tape [] of
         SOME [FTerm t;FType A] => SOME (RPReturn A t::st) | _ => NONE)
    else if tag = 1 then
      (case (rc_unpack tape [],st) of
         (SOME [FType A],p::rest) => SOME (RPRead A p::rest) | _ => NONE)
    else if tag = 2 then
      (case (rc_unpack tape [],st) of
         (SOME [FTerm b;FTerm a],q::p::rest) => SOME (RPIf a b p q::rest) | _ => NONE)
    else NONE
End

Definition rp_decode_def:
  rp_decode [] st = SOME st /\
  rp_decode (row::rows) st =
    case rp_assemble row st of NONE => NONE | SOME next => rp_decode rows next
End

Definition rp_flat_def:
  rp_flat [] = [] /\
  rp_flat ((row:num list)::rows) = LENGTH row :: (row ++ rp_flat rows)
End

Definition rp_read_rows_def:
  rp_read_rows 0 xs = SOME ([],xs) /\
  rp_read_rows (SUC n) [] = NONE /\
  rp_read_rows (SUC n) (len::xs) =
    case take_fields len xs of NONE => NONE | SOME (row,more) =>
      case rp_read_rows n more of NONE => NONE | SOME (rows,rest) => SOME (row::rows,rest)
End

Definition rp_encode_def:
  rp_encode p = let rows = rp_rows p in LENGTH rows :: rp_flat rows
End

Definition rp_parse_def:
  rp_parse [] = NONE /\
  rp_parse (n::xs) =
    case rp_read_rows n xs of NONE => NONE | SOME (rows,rest) =>
    case rp_decode rows [] of SOME [p] => SOME (p,rest) | _ => NONE
End

Theorem rp_decode_append:
  !xs ys st. rp_decode (xs ++ ys) st =
    case rp_decode xs st of NONE => NONE | SOME mid => rp_decode ys mid
Proof Induct >> simp[rp_decode_def] >> rpt gen_tac >> BasicProvers.every_case_tac >> gvs[]
QED

Triviality rp_unpack_term:
  rc_unpack (rc_pack_term t) st = SOME (FTerm t::st)
Proof metis_tac[rc_unpack_term_prefix,rc_unpack_def,APPEND_NIL]
QED

Triviality rp_unpack_type:
  rc_unpack (rc_pack_type A) st = SOME (FType A::st)
Proof metis_tac[rc_unpack_type_prefix,rc_unpack_def,APPEND_NIL]
QED

Theorem rp_decode_rows:
  !p st. rp_decode (rp_rows p) st = SOME (p::st)
Proof
  Induct >> simp[rp_rows_def,rp_decode_append,rp_decode_def,rp_assemble_def,
    rc_unpack_type_prefix,rc_unpack_term_prefix,rp_unpack_type,rp_unpack_term]
QED

Definition rp_stack_rows_def:
  rp_stack_rows [] = [] /\ rp_stack_rows (p::st) = rp_stack_rows st ++ rp_rows p
End

Theorem rp_assemble_conserves:
  rp_assemble row st = SOME next ==> rp_stack_rows next = rp_stack_rows st ++ [row]
Proof
  Cases_on `row` >> simp[rp_assemble_def,AllCaseEqs()] >>
  rpt strip_tac >> gvs[rp_stack_rows_def,rp_rows_def] >>
  drule rc_unpack_sound >>
  simp[rc_pack_frame_def,rc_pack_stack_def] >> metis_tac[]
QED

Theorem rp_decode_conserves:
  !rows st next. rp_decode rows st = SOME next ==>
    rp_stack_rows next = rp_stack_rows st ++ rows
Proof
  Induct >> simp[rp_decode_def,AllCaseEqs()] >> rpt strip_tac >>
  drule rp_assemble_conserves >> strip_tac >>
  first_x_assum drule >> simp[]
QED

Theorem rp_read_rows_write:
  !rows rest. rp_read_rows (LENGTH rows) (rp_flat rows ++ rest) = SOME (rows,rest)
Proof
  Induct >> simp[rp_read_rows_def,rp_flat_def,GSYM APPEND_ASSOC,Excl "APPEND_ASSOC",take_fields_append]
QED

Theorem rp_read_rows_conserves:
  !n xs rows rest. rp_read_rows n xs = SOME (rows,rest) ==>
    n = LENGTH rows /\ xs = rp_flat rows ++ rest
Proof
  Induct >- (simp[rp_read_rows_def,rp_flat_def] >> rw[] >> simp[rp_flat_def]) >>
  Cases >> simp[rp_read_rows_def,AllCaseEqs()] >> rpt strip_tac >> gvs[rp_flat_def] >>
  imp_res_tac take_fields_sound >> res_tac >> gvs[]
QED

Theorem rp_parse_exact:
  rp_parse input = SOME (p,rest) <=> input = rp_encode p ++ rest
Proof
  reverse eq_tac >- (rw[rp_encode_def,rp_parse_def,rp_read_rows_write,rp_decode_rows]) >>
  Cases_on `input` >> simp[rp_parse_def,AllCaseEqs()] >> rpt strip_tac >> gvs[] >>
  drule rp_decode_conserves >> simp[rp_stack_rows_def] >> strip_tac >>
  drule rp_read_rows_conserves >> simp[rp_encode_def] >> metis_tac[]
QED

Theorem rp_parse_encoded[simp]:
  rp_parse (rp_encode p ++ rest) = SOME (p,rest)
Proof simp[rp_parse_exact]
QED
