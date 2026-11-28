Theory clockProofChartWireLaws
Ancestors clockProofChartWire clockProofChart clockProofTransformerLaws clockProofTransformer clockProofDegree circleTransport arithmetic list
Libs Cooper

Theorem cpc_prefix_put:
  cpc_prefix read (LENGTH ws :: (ws ++ rest)) = OPTION_MAP (λx. (x,rest)) (read ws)
Proof Cases_on `read ws` >> simp[cpc_prefix_def,TAKE_APPEND1,DROP_APPEND2]
QED

Theorem cpc_prefix_take:
  cpc_prefix read packet = SOME (x,rest) ==>
  ?ws. read ws = SOME x /\ packet = LENGTH ws::(ws ++ rest)
Proof
  Cases_on `packet` >> simp[cpc_prefix_def] >>
  BasicProvers.every_case_tac >> gvs[] >>
  strip_tac >> qexists_tac `TAKE h t` >> gvs[]
QED

Theorem cpc_parse_emit:
  !c fuel rest. LENGTH (cpc_words c) <= fuel ==>
    cpc_parse fuel (cpc_words c ++ rest) = SOME (c,rest)
Proof
  Induct >> rpt gen_tac >> Cases_on `fuel` >>
  PURE_REWRITE_TAC[cpc_words_def,APPEND,GSYM APPEND_ASSOC] >>
  simp[cpc_parse_def,cpc_prefix_put,cpc_pair_def] >>
  rpt strip_tac >>
  fs[] >> asm_simp_tac (srw_ss() ++ numSimps.ARITH_ss) []
QED

Theorem cpc_read_words[simp]:
  cpc_read (cpc_words c) = SOME c
Proof
  mp_tac (Q.SPECL [`c`,`LENGTH (cpc_words c)`,`[]`] cpc_parse_emit) >>
  simp[cpc_read_def]
QED

Theorem cpc_frame_put[simp]:
  cpc_frame (cpc_put c k ++ rest) = SOME ((c,k),rest)
Proof
  PURE_REWRITE_TAC[cpc_put_def,APPEND,GSYM APPEND_ASSOC,cpc_frame_def] >>
  simp[cpc_prefix_put]
QED

Theorem cpc_frame_single[simp]:
  cpc_frame (cpc_put c k) = SOME ((c,k),[])
Proof metis_tac[cpc_frame_put,APPEND_NIL]
QED

Theorem cpc_run_packet:
  cpc_execute (2::cpc_put c k) = [3;cpt_zig (cpc_apply c k)]
Proof simp[cpc_execute_def]
QED

Theorem cpc_compare_packet:
  cpc_execute (3::(cpc_put a k ++ cpc_put b l)) = cpc_compare a k b l
Proof simp[cpc_execute_def]
QED

Theorem cpc_descent_packet:
  cpc_execute (4::LENGTH (cpt_words p)::(cpt_words p ++ [m;n])) = cpc_descent p m n
Proof simp[cpc_execute_def,cpc_prefix_put]
QED
