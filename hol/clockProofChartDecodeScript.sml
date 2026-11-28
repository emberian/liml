Theory clockProofChartDecode
Ancestors clockProofChartWireLaws clockProofChartWire clockProofChart
          clockProofTransformerLaws clockProofTransformer clockProofDegree list

Theorem cpc_linear_prefix:
  cpc_prefix cpt_read ws = SOME (p,rest) <=>
  ws = LENGTH (cpt_words p) :: (cpt_words p ++ rest)
Proof
  eq_tac >> strip_tac >> gvs[cpc_prefix_put] >>
  drule cpc_prefix_take >> simp[cpt_read_exact]
QED

Triviality cpc_pair_parts:
  (!w c r. next w = SOME (c,r) ==> w = cpc_words c ++ r) /\
  cpc_pair build next ws = SOME (c,tail) ==>
  ?a b. c = build a b /\ ws = cpc_words a ++ (cpc_words b ++ tail)
Proof
  simp[cpc_pair_def] >> BasicProvers.every_case_tac >> gvs[] >>
  strip_tac >> qexistsl_tac [`q`,`q'`] >>
  qpat_assum `!w c r. _` (qspecl_then [`ws`,`q`,`r`] mp_tac) >>
  qpat_x_assum `!w c r. _` (qspecl_then [`r`,`q'`,`r'`] mp_tac) >> simp[]
QED

Theorem cpc_parse_exact:
  !fuel ws c tail. cpc_parse fuel ws = SOME (c,tail) ==> ws = cpc_words c ++ tail
Proof
  Induct >> simp[cpc_parse_def] >> rpt gen_tac >>
  Cases_on `ws` >> simp[cpc_parse_def] >>
  Cases_on `h = 0` >> simp[] >-
    (BasicProvers.every_case_tac >> gvs[cpc_linear_prefix] >> strip_tac >> gvs[cpc_words_def]) >>
  Cases_on `h = 1` >> simp[] >-
    (BasicProvers.every_case_tac >> gvs[] >> strip_tac >> gvs[cpc_words_def]) >>
  Cases_on `h = 2` >> simp[] >-
    (Cases_on `t` >> simp[] >> strip_tac >>
     imp_res_tac cpc_pair_parts >> gvs[cpc_words_def,APPEND_ASSOC]) >>
  Cases_on `h = 3` >> simp[] >> strip_tac >>
  imp_res_tac cpc_pair_parts >> gvs[cpc_words_def,APPEND_ASSOC]
QED

Theorem cpc_read_exact:
  cpc_read ws = SOME c <=> ws = cpc_words c
Proof
  eq_tac >> strip_tac >> gvs[] >> fs[cpc_read_def] >>
  BasicProvers.every_case_tac >> gvs[] >> drule cpc_parse_exact >> simp[]
QED

Theorem cpc_chart_prefix:
  cpc_prefix cpc_read ws = SOME (c,rest) <=>
  ws = LENGTH (cpc_words c) :: (cpc_words c ++ rest)
Proof
  eq_tac >> strip_tac >> gvs[cpc_prefix_put] >>
  drule cpc_prefix_take >> simp[cpc_read_exact]
QED

Theorem cpc_frame_exact:
  cpc_frame ws = SOME ((c,k),rest) <=> ws = cpc_put c k ++ rest
Proof
  eq_tac >> strip_tac >> gvs[] >> fs[cpc_frame_def] >>
  BasicProvers.every_case_tac >> gvs[cpc_chart_prefix,cpc_put_def,APPEND_ASSOC]
QED
