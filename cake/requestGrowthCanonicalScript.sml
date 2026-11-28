Theory requestGrowthCanonical
Ancestors
  requestGrowthWire requestConversionCanonical requestConversionWire residentCalculus
  calculusPacketCanonical calculusCanonical calculusFrames calculusWire natFrames list option pair

Triviality fields_exact:
  take_fields n ws = SOME (vs,rest) <=> n = LENGTH vs /\ ws = vs ++ rest
Proof metis_tac[take_fields_sound,take_fields_append]
QED

Triviality term_tape_exact:
  rc_unpack tape [] = SOME [FTerm body] <=> tape = rc_pack_term body
Proof
  eq_tac >> strip_tac
  >- (drule rc_unpack_sound >> simp[rc_pack_stack_def,rc_pack_frame_def]) >>
  gvs[]
QED

(* All frame lengths, each bit and every token of the callback are
   determined by the decoded row. This also identifies the unused suffix. *)
Theorem rg_read_row_exact:
  rg_read_row ws = SOME (row,rest) <=> ws = rg_write_row row ++ rest
Proof
  reverse eq_tac >- rw[] >>
  PairCases_on `row` >>
  Cases_on `ws` >> simp[rg_read_row_def] >>
  Cases_on `t` >> simp[rg_read_row_def] >>
  Cases_on `t'` >> simp[rg_read_row_def,AllCaseEqs()] >>
  strip_tac >> gvs[rq_read_bits_exact,fields_exact,term_tape_exact,rg_write_row_def]
QED

Theorem rg_read_rows_exact:
  !n ws rows rest. rg_read_rows n ws = SOME (rows,rest) <=>
    n = LENGTH rows /\ ws = rg_write_rows rows ++ rest
Proof
  rpt gen_tac >> reverse eq_tac >- (rw[] >> simp[]) >>
  map_every qid_spec_tac [`rest`,`rows`,`ws`,`n`] >> Induct
  >- (simp[rg_read_rows_def,rg_write_rows_def] >> metis_tac[]) >>
  rpt gen_tac >> simp[rg_read_rows_def,AllCaseEqs()] >>
  strip_tac >> gvs[rg_read_row_exact,rg_write_rows_def] >> res_tac >> gvs[]
QED

Theorem rg_read_context_exact:
  rg_read_context ws = SOME (fs,vs,start,pre,post,l,r,w,a,B) <=>
  ws = rg_context_packet fs vs start pre post l r w a B
Proof
  reverse eq_tac >- rw[] >>
  Cases_on `ws` >> simp[rg_read_context_def] >>
  Cases_on `t` >> simp[rg_read_context_def] >>
  Cases_on `t'` >> simp[rg_read_context_def] >>
  Cases_on `t` >> simp[rg_read_context_def] >>
  Cases_on `t'` >> simp[rg_read_context_def] >>
  Cases_on `t` >> simp[rg_read_context_def] >>
  Cases_on `t'` >> simp[rg_read_context_def,AllCaseEqs()] >>
  strip_tac >> gvs[rq_bool_exact,rc_read_facts_exact,rq_read_bits_exact,fields_exact] >>
  drule rc_unpack_sound >> simp[rc_pack_stack_def,rc_pack_frame_def,rg_context_packet_def]
QED

(* Parsing an arbitrary tape succeeds only on the canonical encoding of
   its complete growth request, including all branches and seam pairs. *)
Theorem rg_parse_exact:
  rg_parse ws = SOME (mode,selected,old,fresh,donors,seams,fs,vs,start,pre,post,l,r,w,a,B) <=>
    mode <= 2 /\ ws = rg_packet mode selected old fresh donors seams fs vs start pre post l r w a B
Proof
  reverse eq_tac >- (rw[] >> simp[]) >>
  Cases_on `ws` >> simp[rg_parse_def] >>
  Cases_on `t` >> simp[rg_parse_def] >>
  Cases_on `t'` >> simp[rg_parse_def] >>
  Cases_on `t` >> simp[rg_parse_def] >>
  Cases_on `t'` >> simp[rg_parse_def] >>
  Cases_on `t` >> simp[rg_parse_def,AllCaseEqs()] >>
  strip_tac >> gvs[rg_read_rows_exact,fields_exact,take_pairs_exact,rg_read_context_exact,rg_packet_def]
QED

Theorem rg_wire_exact:
  out <> [2] ==>
    (rg_wire_with run ws = out <=>
     ?m i old fresh donors seams fs vs s p q l r w a B.
       m <= 2 /\ ws = rg_packet m i old fresh donors seams fs vs s p q l r w a B /\
       run m i old fresh donors seams fs vs s p q l r w a B = out)
Proof
  strip_tac >> eq_tac
  >- (Cases_on `rg_parse ws` >- gvs[rg_wire_with_def] >>
      PairCases_on `x` >> gvs[rg_wire_with_def,rg_parse_exact] >> metis_tac[]) >>
  rw[] >> simp[rg_wire_with_def]
QED
