Theory calculusPacketCanonical
Ancestors
  calculusCanonical calculusFrames calculusWire residentChecker residentConvertedTyping
  residentCalculus list pair option

(* A successful count-prefixed read consumes exactly the advertised sequence of
   triples. The suffix is the entire tape delegated to the typed decoder. *)
Theorem rc_read_facts_exact:
  !n data fs rest. rc_read_facts n data = SOME (fs,rest) <=>
    n = LENGTH fs /\ data = rc_write_facts fs ++ rest
Proof
  rpt gen_tac >> reverse eq_tac >- (rw[] >> simp[]) >>
  map_every qid_spec_tac [`rest`,`fs`,`data`,`n`] >> Induct
  >- (simp[rc_read_facts_def,rc_write_facts_def] >> metis_tac[]) >>
  rpt gen_tac >> Cases_on `data` >> simp[rc_read_facts_def] >>
  Cases_on `t` >> simp[rc_read_facts_def] >>
  Cases_on `t'` >> simp[rc_read_facts_def,AllCaseEqs()] >>
  strip_tac >> gvs[rc_write_facts_def] >> metis_tac[]
QED

Theorem rc_answer_distinct[simp]:
  rc_answer b <> [2] /\ [2] <> rc_answer b /\
  (rc_answer b = rc_answer c <=> b = c)
Proof
  Cases_on `b` >> Cases_on `c` >> simp[rc_answer_def]
QED

Theorem rc_check_wire_exact:
  rc_check_wire_with decide ws = rc_answer b <=>
    ?fs G t A. ws = rc_check_packet fs G t A /\ decide fs G t A = b
Proof
  reverse eq_tac >- (strip_tac >> gvs[rc_check_packet_with]) >>
  Cases_on `ws` >> simp[rc_check_wire_with_def,AllCaseEqs()] >>
  strip_tac >> gvs[rc_context_of_exact,rc_unpack_judgement_exact,rc_read_facts_exact] >>
  map_every qexists_tac [`fs`,`G`,`t'`,`A`] >> simp[rc_check_packet_def]
QED

Theorem rc_read_types_exact:
  !n st G rest. rc_read_types n st = SOME (G,rest) <=>
    n = LENGTH G /\ st = MAP FType G ++ rest
Proof
  rpt gen_tac >> reverse eq_tac >- (rw[] >> simp[]) >>
  map_every qid_spec_tac [`rest`,`G`,`st`,`n`] >> Induct
  >- (simp[rc_read_types_def] >> metis_tac[]) >>
  rpt gen_tac >> Cases_on `st` >> simp[rc_read_types_def] >>
  Cases_on `h` >> simp[rc_read_types_def,AllCaseEqs()] >>
  strip_tac >> gvs[] >> metis_tac[]
QED

Theorem rc_read_terms_exact:
  !n st args rest. rc_read_terms n st = SOME (args,rest) <=>
    n = LENGTH args /\ st = MAP FTerm args ++ rest
Proof
  rpt gen_tac >> reverse eq_tac >- (rw[] >> simp[]) >>
  map_every qid_spec_tac [`rest`,`args`,`st`,`n`] >> Induct
  >- (simp[rc_read_terms_def] >> metis_tac[]) >>
  rpt gen_tac >> Cases_on `st` >> simp[rc_read_terms_def] >>
  Cases_on `h` >> simp[rc_read_terms_def,AllCaseEqs()] >>
  strip_tac >> gvs[] >> metis_tac[]
QED

Theorem rc_pack_stack_append[simp]:
  !pre post. rc_pack_stack (pre ++ post) = rc_pack_stack post ++ rc_pack_stack pre
Proof
  Induct >> simp[rc_pack_stack_def]
QED

Theorem rc_pack_stack_args[simp]:
  !args. rc_pack_stack (MAP FTerm args) = rc_pack_args args
Proof
  Induct >> simp[rc_pack_stack_def,rc_pack_frame_def,rc_pack_args_def]
QED

Theorem rc_inst_wire_exact:
  out <> [2] ==>
  (rc_inst_wire_with run ws = out <=>
    ?fs D G args t A B. ws = rc_inst_packet fs D G args t A B /\
                        run fs D G args t A B = out)
Proof
  strip_tac >> reverse eq_tac >- (strip_tac >> gvs[rc_inst_packet_with]) >>
  Cases_on `ws` >> simp[rc_inst_wire_with_def] >>
  Cases_on `t` >> simp[rc_inst_wire_with_def] >>
  Cases_on `t'` >> simp[rc_inst_wire_with_def,AllCaseEqs()] >>
  strip_tac >> gvs[rc_context_of_exact,rc_read_types_exact,rc_read_terms_exact,
                   rc_read_facts_exact] >>
  drule rc_unpack_sound >> simp[rc_pack_stack_def,rc_pack_frame_def] >>
  strip_tac >> gvs[] >>
  map_every qexists_tac [`fs`,`D`,`G`,`args`,`t'`,`A`,`B`] >>
  simp[rc_inst_packet_def]
QED

(* These specialize the generic decoder to the actual worker callbacks.
   Ground admissions are relative to fs, which the calling vat must supply. *)
Theorem rc_strict_accepts_exact:
  rc_check_wire ws = [1] <=>
    ?fs G t A. ws = rc_check_packet fs G t A /\
      rc_wfctx (rc_admits fs) G /\ rc_wft (rc_admits fs) G A /\
      rc_has (rc_admits fs) G t A
Proof
  mp_tac (Q.INST [`decide` |-> `rc_decide`, `b` |-> `T`] rc_check_wire_exact) >>
  simp[rc_check_wire_def,rc_answer_def,rc_decide_exact]
QED

Theorem rc_converted_accepts_exact:
  rc_check_wire_with cv_decide ws = [1] <=>
    ?fs G t A. ws = rc_check_packet fs G t A /\ cv_has (rc_admits fs) G t A
Proof
  mp_tac (Q.INST [`decide` |-> `cv_decide`, `b` |-> `T`] rc_check_wire_exact) >>
  simp[rc_answer_def,cv_finite_profile_decision]
QED

Theorem rc_run_returns_exact:
  rc_inst_wire_with rc_run_inst ws = [1;v] <=>
    ?fs G args t A B. ws = rc_inst_packet fs [] G args t A B /\
      rc_inst_check fs [] G args t A B /\
      rc_eval (K 0) (rc_sub (rc_list_sub args) t) = v
Proof
  simp[rc_inst_wire_exact,rc_run_inst_exact] >> metis_tac[]
QED
