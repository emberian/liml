Theory capsuleWire
Ancestors capsuleWords requestConversionCanonical requestConversionWire natFrames openImage list option pair arithmetic

Theorem oi_ins_exact:
  oi_read_ins ws = SOME (ins,rest) <=> ws = oi_write_ins ins ++ rest
Proof
  reverse eq_tac >- (rw[] >> Cases_on `ins` >>
    simp[oi_write_ins_def,oi_read_ins_def,take_pairs_pack]) >>
  Cases_on `ws` >> simp[oi_read_ins_def,AllCaseEqs()] >>
  strip_tac >> gvs[take_pairs_exact,oi_write_ins_def]
QED

Theorem oi_event_exact:
  oi_read_event ws = SOME (ev,rest) <=> ws = oi_write_event ev ++ rest
Proof
  reverse eq_tac >- (rw[] >> PairCases_on `ev` >> simp[oi_write_event_def,oi_read_event_def]) >>
  Cases_on `ws` >> simp[oi_read_event_def] >> Cases_on `t` >> simp[oi_read_event_def] >>
  Cases_on `t'` >> simp[oi_read_event_def,AllCaseEqs()] >>
  strip_tac >> gvs[rq_bool_exact,oi_write_event_def]
QED

Triviality oi_rows_emit:
  (!ws x rest. read ws = SOME (x,rest) <=> ws = emit x ++ rest) ==>
  !xs rest. oi_read_rows read (LENGTH xs) (FLAT (MAP emit xs) ++ rest) = SOME (xs,rest)
Proof
  strip_tac >> Induct >> simp_tac std_ss[LENGTH,MAP,FLAT,APPEND,oi_read_rows_def] >>
  rpt gen_tac >> REWRITE_TAC[GSYM APPEND_ASSOC] >>
  `read (emit h ++ (FLAT (MAP emit xs) ++ rest)) = SOME (h,FLAT (MAP emit xs) ++ rest)` by metis_tac[] >>
  asm_simp_tac std_ss[pairTheory.pair_case_thm,optionTheory.option_case_def]
QED

Triviality oi_rows_sound:
  (!ws x rest. read ws = SOME (x,rest) <=> ws = emit x ++ rest) ==>
  !n ws xs rest. oi_read_rows read n ws = SOME (xs,rest) ==>
                 n = LENGTH xs /\ ws = FLAT (MAP emit xs) ++ rest
Proof
  strip_tac >> Induct
  >- (rpt gen_tac >> simp_tac (srw_ss()) [Once oi_read_rows_def] >> rw[] >> simp[]) >>
  rpt gen_tac >> Cases_on `read ws` >- asm_simp_tac std_ss[Once oi_read_rows_def,optionTheory.option_case_def] >>
  PairCases_on `x` >> Cases_on `oi_read_rows read n x1` >-
    asm_simp_tac std_ss[Once oi_read_rows_def,pairTheory.pair_case_thm,optionTheory.option_case_def] >>
  PairCases_on `x` >> asm_simp_tac std_ss[Once oi_read_rows_def,pairTheory.pair_case_thm,optionTheory.option_case_def] >>
  strip_tac >>
  qpat_x_assum `!w xs r. oi_read_rows _ _ _ = _ ==> _`
    (fn th => qpat_x_assum `oi_read_rows _ _ _ = SOME _` (strip_assume_tac o MATCH_MP th)) >>
  qpat_x_assum `!w x r. read _ = _ <=> _`
    (fn th => qpat_x_assum `read ws = SOME _` (assume_tac o MATCH_MP (iffLR (SPEC_ALL th)))) >>
  qpat_x_assum `_::_ = xs` (SUBST1_TAC o SYM) >>
  asm_simp_tac std_ss[LENGTH,MAP,FLAT,APPEND_ASSOC]
QED

Theorem oi_rows_exact:
  (!ws x rest. read ws = SOME (x,rest) <=> ws = emit x ++ rest) ==>
  !n ws xs rest. (oi_read_rows read n ws = SOME (xs,rest) <=>
                  n = LENGTH xs /\ ws = FLAT (MAP emit xs) ++ rest)
Proof
  strip_tac >> rpt gen_tac >> eq_tac >- metis_tac[oi_rows_sound] >>
  strip_tac >> gvs[] >> metis_tac[oi_rows_emit]
QED

Theorem oi_block_exact:
  (!ws x rest. read ws = SOME (x,rest) <=> ws = emit x ++ rest) ==>
  (oi_read_block read ws = SOME (xs,rest) <=> ws = oi_write_block emit xs ++ rest)
Proof
  strip_tac >> drule oi_rows_exact >> Cases_on `ws` >> simp[oi_read_block_def,oi_write_block_def]
QED

Theorem oi_grants_exact:
  oi_read_grants ws = SOME grants <=> ws = LENGTH grants::grants
Proof
  reverse eq_tac >- (rw[] >>
    `take_fields (LENGTH grants) grants = SOME (grants,[])` by metis_tac[take_fields_append,APPEND_NIL] >>
    simp[oi_read_grants_def]) >>
  Cases_on `ws` >> simp[oi_read_grants_def,AllCaseEqs()] >>
  strip_tac >> imp_res_tac take_fields_sound >> gvs[]
QED

Triviality ins_block:
  oi_read_block oi_read_ins ws = SOME (xs,rest) <=> ws = oi_write_block oi_write_ins xs ++ rest
Proof irule oi_block_exact >> simp[oi_ins_exact]
QED

Triviality event_block:
  oi_read_block oi_read_event ws = SOME (xs,rest) <=> ws = oi_write_block oi_write_event xs ++ rest
Proof irule oi_block_exact >> simp[oi_event_exact]
QED

Triviality code_roundtrip:
  oi_read_block oi_read_ins (oi_write_block oi_write_ins xs ++ rest) = SOME (xs,rest)
Proof simp[ins_block]
QED

Triviality events_roundtrip:
  oi_read_block oi_read_event (oi_write_block oi_write_event xs ++ rest) = SOME (xs,rest)
Proof simp[event_block]
QED

Triviality grants_roundtrip:
  oi_read_grants (LENGTH grants::grants) = SOME grants
Proof simp[oi_grants_exact]
QED

Theorem oi_parse_exact:
  oi_parse ws = SOME (old,new,entry,tape,facts,grants,fuel) <=>
  ws = oi_packet old new entry tape facts grants fuel
Proof
  reverse eq_tac
  >- (rw[oi_packet_def] >> simp[oi_parse_def,GSYM APPEND_ASSOC,Excl "APPEND_ASSOC",
                               code_roundtrip,events_roundtrip,grants_roundtrip]) >>
  Cases_on `ws` >> simp[oi_parse_def] >> Cases_on `t` >> simp[oi_parse_def,AllCaseEqs()] >>
  strip_tac >> gvs[ins_block,event_block,oi_grants_exact,oi_packet_def,APPEND_ASSOC]
QED

Theorem oi_parse_packet[simp]:
  oi_parse (oi_packet old new entry tape facts grants fuel) =
    SOME (old,new,entry,tape,facts,grants,fuel)
Proof simp[oi_parse_exact]
QED

Theorem oi_parse_failure:
  oi_parse ws = NONE <=>
    !old new entry tape facts grants fuel. ws <> oi_packet old new entry tape facts grants fuel
Proof
  Cases_on `oi_parse ws` >> simp[GSYM oi_parse_exact] >>
  PairCases_on `x` >> simp[]
QED
