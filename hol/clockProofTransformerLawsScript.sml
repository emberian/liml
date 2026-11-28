Theory clockProofTransformerLaws
Ancestors clockProofTransformer clockProofDegree circleTransportWarrant circleTransport integer arithmetic list
Libs Cooper

Triviality cpt_scan_binary:
  cpt_scan (cpt_words p ++ (cpt_words q ++ suffix)) = SOME (p::q::stack) ==>
  cpt_scan (cpt_words (CPTThen p q) ++ suffix) = SOME (CPTThen p q::stack)
Proof
  strip_tac >>
  PURE_REWRITE_TAC[cpt_words_def,APPEND,GSYM APPEND_ASSOC,cpt_scan_def] >>
  asm_simp_tac (srw_ss()) [cpt_step_def]
QED

Theorem cpt_scan_emit:
  !p suffix stack. cpt_scan suffix = SOME stack ==>
    cpt_scan (cpt_words p ++ suffix) = SOME (p::stack)
Proof
  Induct >> rpt gen_tac >> strip_tac
  >- simp[cpt_words_def,cpt_scan_def,cpt_step_def]
  >- simp[cpt_words_def,cpt_scan_def,cpt_step_def]
  >- (last_x_assum (mp_tac o Q.SPECL [`suffix`,`stack`]) >>
      simp[cpt_words_def,cpt_scan_def,cpt_step_def]) >>
  irule cpt_scan_binary >> last_x_assum irule >> last_x_assum irule >>
  first_assum ACCEPT_TAC
QED

Theorem cpt_step_reconstruct:
  cpt_step tag inputs = SOME outputs ==> cpt_flat outputs = tag::cpt_flat inputs
Proof
  rw[cpt_step_def] >> gvs[cpt_flat_def,cpt_words_def] >>
  BasicProvers.every_case_tac >> gvs[cpt_flat_def,cpt_words_def,APPEND_ASSOC]
QED

Theorem cpt_scan_reconstruct:
  !ws stack. cpt_scan ws = SOME stack ==> cpt_flat stack = ws
Proof
  Induct >> simp[cpt_scan_def,cpt_flat_def] >>
  BasicProvers.every_case_tac >> simp[] >> metis_tac[cpt_step_reconstruct]
QED

Theorem cpt_read_exact:
  cpt_read ws = SOME p <=> ws = cpt_words p
Proof
  eq_tac >> strip_tac
  >- (fs[cpt_read_def] >> BasicProvers.every_case_tac >> gvs[] >>
      drule cpt_scan_reconstruct >> simp[cpt_flat_def]) >>
  gvs[] >> mp_tac (Q.SPECL [`p`,`[]`,`[]`] cpt_scan_emit) >>
  simp[cpt_scan_def,cpt_read_def]
QED

Theorem cpt_read_words[simp]:
  cpt_read (cpt_words p) = SOME p
Proof simp[cpt_read_exact]
QED

Theorem cpt_frame_put[simp]:
  cpt_frame (cpt_put p k ++ rest) = SOME ((p,k),rest)
Proof
  PURE_REWRITE_TAC[cpt_put_def,APPEND,GSYM APPEND_ASSOC,cpt_frame_def] >>
  simp[TAKE_APPEND1,DROP_APPEND2]
QED

Theorem cpt_frame_single[simp]:
  cpt_frame (cpt_put p k) = SOME ((p,k),[])
Proof metis_tac[cpt_frame_put, APPEND_NIL]
QED

Theorem cpt_frame_exact:
  cpt_frame ws = SOME ((p,k),rest) <=> ws = cpt_put p k ++ rest
Proof
  eq_tac >> strip_tac >> gvs[] >>
  Cases_on `ws` >> gvs[cpt_frame_def] >>
  BasicProvers.every_case_tac >> gvs[cpt_read_exact] >>
  simp[cpt_put_def] >>
  conj_tac >- metis_tac[LENGTH_TAKE,LESS_IMP_LESS_OR_EQ] >>
  mp_tac (Q.ISPECL [`h:num`,`t:num list`] TAKE_DROP) >>
  PURE_ASM_REWRITE_TAC[GSYM APPEND_ASSOC,APPEND] >> metis_tac[]
QED

Theorem cpt_run_packet:
  cpt_execute (0::cpt_put p k) = cpt_run p k
Proof
  `cpt_put p k <> []` by simp[cpt_put_def] >>
  simp[cpt_execute_def]
QED

Theorem cpt_compare_packet:
  cpt_execute (1::(cpt_put p k ++ cpt_put q l)) = cpt_compare p k q l
Proof
  simp[cpt_execute_def]
QED

Theorem cpt_packets_exact:
  (cpt_execute ws <> [0]) <=>
  ws = [0] \/ (?p k. ws = 0::cpt_put p k) \/
              (?p k q l. ws = 1::(cpt_put p k ++ cpt_put q l))
Proof
  reverse eq_tac
  >- (strip_tac >> gvs[cpt_run_packet,cpt_compare_packet,cpt_run_def,cpt_compare_def] >>
      simp[cpt_execute_def]) >>
  Cases_on `ws = [0]` >> simp[] >>
  Cases_on `ws` >> simp[cpt_execute_def] >>
  BasicProvers.every_case_tac >> gvs[cpt_frame_exact,NULL_EQ] >>
  metis_tac[APPEND_NIL]
QED
