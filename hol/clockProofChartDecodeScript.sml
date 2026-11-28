Theory clockProofChartDecode
Ancestors clockProofChartEquality clockProofChartWireLaws clockProofChartWire clockProofChart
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

(* A parsed chart determines its boundary even when the saved suffix is
   arbitrary. A subsequent decode can resume at exactly that suffix. *)
Theorem cpc_words_unique:
  (cpc_words a ++ u = cpc_words b ++ v) <=> a = b /\ u = v
Proof
  reverse eq_tac >- (strip_tac >> gvs[]) >>
  strip_tac >>
  qabbrev_tac `fuel = LENGTH (cpc_words a) + LENGTH (cpc_words b)` >>
  `LENGTH (cpc_words a) <= fuel /\ LENGTH (cpc_words b) <= fuel`
    by simp[Abbr `fuel`] >>
  mp_tac (Q.SPECL [`a`,`fuel`,`u`] cpc_parse_emit) >>
  mp_tac (Q.SPECL [`b`,`fuel`,`v`] cpc_parse_emit) >>
  asm_simp_tac (srw_ss()) [] >> metis_tac[]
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

Triviality cpc_run_exact:
  (cpc_execute (2::ws) <> [0]) <=> ?a k. ws = cpc_put a k
Proof
  reverse eq_tac >- (strip_tac >> gvs[cpc_run_packet]) >>
  simp[cpc_execute_def] >> BasicProvers.every_case_tac >> gvs[cpc_frame_exact] >>
  metis_tac[]
QED

Triviality cpc_compare_exact:
  (cpc_execute (3::ws) <> [0]) <=> ?a k b l. ws = cpc_put a k ++ cpc_put b l
Proof
  reverse eq_tac >- (strip_tac >> gvs[cpc_compare_packet,cpc_compare_def]) >>
  simp[cpc_execute_def] >> BasicProvers.every_case_tac >> gvs[cpc_frame_exact] >>
  metis_tac[]
QED

Triviality cpc_descent_exact:
  (cpc_execute (4::ws) <> [0]) <=>
  ?p m n. ws = LENGTH (cpt_words p) :: (cpt_words p ++ [m;n])
Proof
  reverse eq_tac >- (strip_tac >> gvs[cpc_descent_packet,cpc_descent_def]) >>
  simp[cpc_execute_def] >> BasicProvers.every_case_tac >> gvs[cpc_linear_prefix] >>
  metis_tac[]
QED

Triviality cpe_check_ne_error:
  cpe_check a b <> [0]
Proof rw[cpe_check_def] >> BasicProvers.every_case_tac >> simp[]
QED

Theorem cpe_check_packet:
  cpe_execute (5::LENGTH (cpc_words a)::
              (cpc_words a ++ (LENGTH (cpc_words b)::cpc_words b))) = cpe_check a b
Proof
  `cpc_prefix cpc_read (LENGTH (cpc_words a)::(cpc_words a ++ (LENGTH (cpc_words b)::cpc_words b))) =
   SOME (a,LENGTH (cpc_words b)::cpc_words b)` by simp[cpc_chart_prefix] >>
  `cpc_prefix cpc_read (LENGTH (cpc_words b)::cpc_words b) = SOME (b,[])`
    by simp[cpc_chart_prefix] >>
  PURE_ASM_REWRITE_TAC[cpe_execute_def] >> simp[]
QED

Triviality cpe_compare_exact:
  (cpe_execute (5::ws) <> [0]) <=>
  ?a b. ws = LENGTH (cpc_words a) ::
             (cpc_words a ++ (LENGTH (cpc_words b) :: cpc_words b))
Proof
  reverse eq_tac >-
    (strip_tac >> pop_assum SUBST1_TAC >> PURE_REWRITE_TAC[cpe_check_packet] >> ACCEPT_TAC cpe_check_ne_error) >>
  simp[cpe_execute_def] >> BasicProvers.every_case_tac >> gvs[cpc_chart_prefix] >>
  metis_tac[]
QED

(* Exact wire language at the natural-word boundary, including the bare
   handshake and two independently framed source programs for opcode five. *)
Theorem cpe_packets_exact:
  (cpe_execute ws <> [0]) <=>
  ws = [0] \/
  (?p k. ws = 0::cpt_put p k) \/
  (?p k q l. ws = 1::(cpt_put p k ++ cpt_put q l)) \/
  (?a k. ws = 2::cpc_put a k) \/
  (?a k b l. ws = 3::(cpc_put a k ++ cpc_put b l)) \/
  (?p m n. ws = 4::LENGTH (cpt_words p)::(cpt_words p ++ [m;n])) \/
  (?a b. ws = 5::LENGTH (cpc_words a)::
              (cpc_words a ++ (LENGTH (cpc_words b)::cpc_words b)))
Proof
  Cases_on `ws` >- simp[cpe_execute_def,cpc_execute_def,cpt_execute_def] >>
  Cases_on `h = 5` >- simp[cpe_compare_exact] >>
  simp[cpe_execute_def] >> Cases_on `h = 4` >- simp[cpc_descent_exact] >>
  Cases_on `h = 3` >- simp[cpc_compare_exact] >>
  Cases_on `h = 2` >- simp[cpc_run_exact] >>
  simp[cpc_execute_def,cpt_packets_exact]
QED
