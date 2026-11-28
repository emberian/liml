Theory requestConversionCanonical
Ancestors
  requestConversionWire requestTransport calculusPacketCanonical calculusCanonical calculusWire
  calculusFrames natFrames rich_list list option pair

Theorem rq_bool_exact:
  rq_bool n = SOME b <=> n = rq_bit b
Proof
  Cases_on `b` >> rw[rq_bool_def,rq_bit_def]
QED

Theorem rq_read_bits_exact:
  !n data bs rest. rq_read_bits n data = SOME (bs,rest) <=>
    n = LENGTH bs /\ data = MAP rq_bit bs ++ rest
Proof
  rpt gen_tac >> reverse eq_tac >- (rw[] >> simp[]) >>
  map_every qid_spec_tac [`rest`,`bs`,`data`,`n`] >> Induct
  >- (simp[rq_read_bits_def] >> metis_tac[]) >>
  rpt gen_tac >> Cases_on `data` >> simp[rq_read_bits_def,AllCaseEqs()] >>
  strip_tac >> gvs[rq_bool_exact] >> metis_tac[]
QED

Triviality rq_take_fields_exact:
  take_fields n data = SOME (vals,rest) <=> n = LENGTH vals /\ data = vals ++ rest
Proof
  metis_tac[take_fields_sound,take_fields_append]
QED

Theorem rq_parse_exact:
  rq_parse ws = SOME (fs,vals,start,prefix,suffix,lhs,rhs,warrant,reply,body,B) <=>
    ws = rq_packet fs vals start prefix suffix lhs rhs warrant reply body B
Proof
  reverse eq_tac >- rw[] >>
  Cases_on `ws` >> simp[rq_parse_def] >>
  Cases_on `t` >> simp[rq_parse_def] >>
  Cases_on `t'` >> simp[rq_parse_def] >>
  Cases_on `t` >> simp[rq_parse_def] >>
  Cases_on `t'` >> simp[rq_parse_def] >>
  Cases_on `t` >> simp[rq_parse_def] >>
  Cases_on `t'` >> simp[rq_parse_def,AllCaseEqs()] >>
  strip_tac >> gvs[rq_bool_exact,rc_read_facts_exact,rq_read_bits_exact,rq_take_fields_exact] >>
  drule rc_unpack_sound >> simp[rc_pack_stack_def,rc_pack_frame_def,rq_packet_def]
QED

Theorem rq_wire_exact:
  out <> [2] ==>
    (rq_wire_with run ws = out <=>
     ?fs vals start prefix suffix lhs rhs warrant reply body B.
       ws = rq_packet fs vals start prefix suffix lhs rhs warrant reply body B /\
       run fs vals start prefix suffix lhs rhs warrant reply body B = out)
Proof
  strip_tac >> reverse eq_tac >- (strip_tac >> gvs[rq_packet_with]) >>
  Cases_on `rq_parse ws` >- gvs[rq_wire_with_def] >>
  PairCases_on `x` >> gvs[rq_parse_exact,rq_packet_with] >> metis_tac[]
QED

(* The postfix constructors consume only term frames. Once a type is on top
   of a completed request, every successful further operation must preserve
   that entire stack as a suffix. *)
Triviality rq_suffix_cons:
  IS_SUFFIX (h::ts) goal <=> h::ts = goal \/ IS_SUFFIX ts goal
Proof
  simp[IS_SUFFIX_APPEND] >> eq_tac >> rw[]
  >- (Cases_on `l` >> gvs[] >> metis_tac[]) >> metis_tac[APPEND]
QED

Triviality rq_type_suffix_preserved:
  !xs st. rc_unpack xs st = SOME final ==>
    IS_SUFFIX st (FType B::lo) ==> IS_SUFFIX final (FType B::lo)
Proof
  ho_match_mp_tac rc_unpack_ind >> conj_tac >- simp[Once rc_unpack_def] >>
  rpt gen_tac >> strip_tac >> simp[Once rc_unpack_def] >> rw[] >>
  gvs[AllCaseEqs(),rq_suffix_cons] >> metis_tac[]
QED

Triviality rq_type_suffix_same_length:
  rc_unpack extra (FType B::lo) = SOME final ==>
    LENGTH final = LENGTH (FType B::lo) ==> extra = []
Proof
  rpt strip_tac >> `IS_SUFFIX final (FType B::lo)` by
    metis_tac[rq_type_suffix_preserved,IS_SUFFIX_REFL] >>
  fs[IS_SUFFIX_APPEND] >> gvs[] >> imp_res_tac rc_unpack_sound >> gvs[] >>
  `LENGTH l = 0` by decide_tac >> gvs[rc_pack_stack_def]
QED

Theorem rq_packet_trailing_rejected:
  extra <> [] ==>
    rq_parse (rq_packet fs vals start prefix suffix lhs rhs warrant reply body B ++ extra) = NONE
Proof
  strip_tac >>
  Cases_on `rq_parse (rq_packet fs vals start prefix suffix lhs rhs warrant reply body B ++ extra)` >>
  gvs[rq_packet_def,rq_parse_def,GSYM APPEND_ASSOC,Excl "APPEND_ASSOC",
      take_fields_append,rc_unpack_term_prefix,rc_unpack_type_prefix,AllCaseEqs()] >>
  drule rq_type_suffix_same_length >> simp[]
QED
