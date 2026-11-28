Theory presentedClockDiagonal
Ancestors presentedClockGeneratedRows presentedClockGraphWitness presentedClockPermutation
          presentedClockStreaming presentedClockObservation list pair arithmetic

(* A product point orders its receiving coordinate first. The two rows
   with the same generator ordinal act simultaneously on their own rosters. *)
Definition pcd_move_def:
  pcd_move m os ns p j x =
    pcg_step ns p j (x DIV m) * m + pcg_step os p j (x MOD m)
End
Definition pcd_tables_def:
  pcd_tables n m os ns = pwt_rows (n*m) (LENGTH os) (pcd_move m os ns)
End
Theorem pcd_index_bound:
  d < n /\ s < m ==> d*m+s < n*m
Proof
  strip_tac >> `SUC d * m <= n * m` by simp[LE_MULT_RCANCEL] >>
  pop_assum (mp_tac o PURE_REWRITE_RULE [MULT_CLAUSES]) >> simp[]
QED
Theorem pcd_split:
  x < n*m ==> ?d s. d < n /\ s < m /\ x = d*m+s
Proof
  strip_tac >> Cases_on `m = 0` >> gvs[] >>
  qexistsl_tac [`x DIV m`,`x MOD m`] >>
  `0 < m` by decide_tac >>
  mp_tac (Q.SPEC `x` (MATCH_MP DIVISION (ASSUME “0 < m”))) >> simp[DIV_LT_X]
QED
Theorem pcd_decode:
  s < m ==> (d*m+s) DIV m = d /\ (d*m+s) MOD m = s
Proof strip_tac >> asm_simp_tac bool_ss [DIV_MULT,MOD_MULT]
QED
Theorem pcd_chart_wf:
  pcw_actions n ts ==>
  pcr_chart (GENLIST I n) (GENLIST I (LENGTH ts)) (pcw_forward ts,pcw_backward ts)
Proof simp[pcr_chart_def,pco_wf_def,MEM_GENLIST] >> metis_tac[pcw_actions_wf]
QED
Theorem pcd_move_index:
  s < m ==> pcd_move m os ns p j (d*m+s) = pcg_step ns p j d * m + pcg_step os p j s
Proof strip_tac >> asm_simp_tac bool_ss [pcd_move_def,DIV_MULT,MOD_MULT]
QED
Theorem pcd_inverse:
  pcw_actions m os /\ pcw_actions n ns /\ LENGTH os = LENGTH ns ==>
  pwt_inverse (n*m) (LENGTH os) (pcd_move m os ns)
Proof
  strip_tac >> pure_rewrite_tac [pwt_inverse_def] >> rpt strip_tac >>
  drule pcd_split >> disch_then (qx_choose_then `d` (qx_choose_then `s` strip_assume_tac)) >>
  qpat_x_assum `x = _` SUBST_ALL_TAC >>
  `j < LENGTH ns` by metis_tac[] >>
  `pcg_step ns p j d < n /\ pcg_step ns (~p) j (pcg_step ns p j d) = d`
    by metis_tac[pcg_step_wf] >>
  `pcg_step os p j s < m /\ pcg_step os (~p) j (pcg_step os p j s) = s`
    by metis_tac[pcg_step_wf] >>
  asm_simp_tac bool_ss [pcd_move_index,pcd_index_bound]
QED
Theorem pcd_tables_length[simp]:
  LENGTH (pcd_tables n m os ns) = LENGTH os
Proof simp[pcd_tables_def,pwt_rows_def]
QED
Theorem pcd_tables_actions:
  pcw_actions m os /\ pcw_actions n ns /\ LENGTH os = LENGTH ns ==>
  pcw_actions (n*m) (pcd_tables n m os ns)
Proof strip_tac >> pure_rewrite_tac[pcd_tables_def] >> irule pwt_actions >> irule pcd_inverse >> asm_rewrite_tac[]
QED
Theorem pcd_letter:
  pcw_actions m os /\ pcw_actions n ns /\ LENGTH os = LENGTH ns /\
  j < LENGTH os /\ d < n /\ s < m ==>
  pcg_step (pcd_tables n m os ns) p j (d*m+s) =
    pcg_step ns p j d * m + pcg_step os p j s
Proof
  strip_tac >> `d*m+s < n*m` by metis_tac[pcd_index_bound] >>
  `pwt_inverse (n*m) (LENGTH os) (pcd_move m os ns)` by metis_tac[pcd_inverse] >>
  qpat_x_assum `LENGTH os = LENGTH ns` kall_tac >>
  asm_simp_tac bool_ss [pcd_tables_def,pcg_step_def,pwt_letter,pcd_move_index]
QED
Triviality pcd_word_cons:
  pcg_word ts ((p,j)::w) x = pcg_word ts w (pcg_step ts p j x)
Proof simp[pcg_word_def,pcg_step_def,pco_word_def]
QED
Theorem pcd_word:
  pcw_actions m os /\ pcw_actions n ns /\ LENGTH os = LENGTH ns ==>
  !w d s. pco_legal (GENLIST I (LENGTH os)) w /\ d < n /\ s < m ==>
    pcg_word (pcd_tables n m os ns) w (d*m+s) =
      pcg_word ns w d * m + pcg_word os w s
Proof
  strip_tac >> Induct >- simp[pcg_word_def,pco_word_def] >>
  PairCases >>
  `pco_legal (GENLIST I (LENGTH os)) ((h0,h1)::w) <=>
    h1 < LENGTH os /\ pco_legal (GENLIST I (LENGTH os)) w`
    by simp[pco_legal_def,MEM_GENLIST] >>
  asm_simp_tac bool_ss [pcd_word_cons] >> rpt strip_tac >>
  `h1 < LENGTH ns` by metis_tac[] >>
  asm_simp_tac bool_ss [pcd_letter,pcg_step_wf]
QED
Theorem pcd_eval:
  pcw_actions m os /\ pcw_actions n ns /\ LENGTH os = LENGTH ns /\
  pco_legal (GENLIST I (LENGTH os)) w /\ d < n /\ s < m ==>
  pcr_eval (pcw_forward (pcd_tables n m os ns),pcw_backward (pcd_tables n m os ns)) w (d*m+s) =
    pcr_eval (pcw_forward ns,pcw_backward ns) w d * m +
    pcr_eval (pcw_forward os,pcw_backward os) w s
Proof strip_tac >> simp_tac bool_ss [pcr_eval_def,FST,SND,GSYM pcg_word_def] >>
  irule pcd_word >> asm_rewrite_tac[]
QED
