Theory presentedClockExplanationMotion
Ancestors presentedClockObservationClasses presentedClockObservationOrbit
          presentedClockStreamGuardNative presentedClockComparisonMemory presentedClockStreamGuards
          presentedClockStreaming presentedClockObservationSquares presentedClockObservation
          presentedClockDiagonal presentedClockPermutation list pair option arithmetic

(* A checked equation cell identifies two routes out of one pivot. Run
   the first backwards and the second forwards to realize that particular
   cell as physical motion. The value at an invalid index is unused. *)
Definition pom_cell_def:
  pom_cell rs (PCOStep i pivot suffix rev) =
    if i < LENGTH rs then
      let p = FST (EL i rs) ++ suffix; q = SND (EL i rs) ++ suffix in
      if rev then pcs_inverse q ++ p else pcs_inverse p ++ q
    else []
End
Definition pom_word_def:
  pom_word rs cells = FLAT (MAP (pom_cell rs) cells)
End

Triviality pom_sides:
  pcr_chart ps ns chart /\ MEM pivot ps /\ pco_legal ns p /\ pco_legal ns q ==>
  pco_legal ns (pcs_inverse p ++ q) /\
  pcr_eval chart (pcs_inverse p ++ q) (pcr_eval chart p pivot) = pcr_eval chart q pivot
Proof
  strip_tac >> `pco_legal ns (pcs_inverse p)` by fs[pcs_inverse_legal] >>
  conj_tac >- fs[pco_legal_def] >>
  `pcr_eval chart (pcs_inverse p) (pcr_eval chart p pivot) = pivot` by metis_tac[pcr_cancel] >>
  full_simp_tac bool_ss [pcr_eval_def,pco_word_append]
QED

Theorem pom_cell_sound:
  pcr_chart ps ns chart /\ pco_endpoints ps ns (FST chart) (SND chart) rs s = SOME (x,y) ==>
  pco_legal ns (pom_cell rs s) /\ pcr_eval chart (pom_cell rs s) x = y
Proof
  Cases_on `s` >> rename1 `PCOStep i pivot suffix rev` >> Cases_on `EL i rs` >>
  Cases_on `rev` >>
  simp[pco_endpoints_def,pom_cell_def,LET_THM,AllCaseEqs(),GSYM pcr_eval_def] >>
  rpt strip_tac >> gvs[] >> 
  metis_tac[pom_sides,pco_legal_def,EVERY_APPEND]
QED

Theorem pom_explanation_motion:
  pcr_chart ps ns chart ==>
  !cells x y. pco_check ps ns (FST chart) (SND chart) rs x cells = SOME y ==>
  pco_legal ns (pom_word rs cells) /\ pcr_eval chart (pom_word rs cells) x = y
Proof
  strip_tac >> Induct >- simp[pco_check_def,pom_word_def,pco_legal_def,pcr_eval_def,pco_word_def] >>
  simp[pco_cons,pom_word_def] >> rpt gen_tac >> strip_tac >>
  `pco_legal ns (pom_cell rs h) /\ pcr_eval chart (pom_cell rs h) x = z`
    by metis_tac[pom_cell_sound] >>
  `pco_legal ns (pom_word rs cells) /\ pcr_eval chart (pom_word rs cells) z = y`
    by metis_tac[] >>
  full_simp_tac bool_ss [pom_word_def,pcr_eval_def,pco_word_append,pco_legal_def,EVERY_APPEND]
QED

(* This is the formula used by the finite reader for the equations
   [signed generator] = []. No new generator is introduced. *)
Theorem pom_signed_cell:
  i < LENGTH rs /\ EL i rs = ([s],[]) ==>
  pom_cell rs (PCOStep i pivot suffix rev) =
    pcs_inverse suffix ++ [if rev then s else pcs_turn s] ++ suffix
Proof
  simp[pom_cell_def,LET_THM] >> strip_tac >> Cases_on `rev` >>
  simp[pom_cell_def,LET_THM,pcs_inverse_append,pcs_inverse_def]
QED

Theorem pom_pair_motion:
  pcw_actions n ts /\ x<n /\ y<n /\ a<n /\ b<n /\
  pco_check (GENLIST I (n*n)) (GENLIST I (LENGTH ts))
    (pcw_forward (pcd_tables n n ts ts)) (pcw_backward (pcd_tables n n ts ts))
    rs (x*n+y) cells = SOME (a*n+b) ==>
  let w = pom_word rs cells in
    pco_legal (GENLIST I (LENGTH ts)) w /\
    pcr_eval (psq_chart ts) w x = a /\ pcr_eval (psq_chart ts) w y = b
Proof
  strip_tac >>
  `pcw_actions (n*n) (pcd_tables n n ts ts)` by metis_tac[pcd_tables_actions] >>
  `pcr_chart (GENLIST I (n*n)) (GENLIST I (LENGTH ts)) (psq_chart (pcd_tables n n ts ts))`
    by metis_tac[psq_chart_valid,pcd_tables_length] >>
  `pco_legal (GENLIST I (LENGTH ts)) (pom_word rs cells) /\
    pcr_eval (psq_chart (pcd_tables n n ts ts)) (pom_word rs cells) (x*n+y) = a*n+b`
    by (irule pom_explanation_motion >> simp[psq_chart_def] >> metis_tac[psq_chart_def]) >>
  `pcr_eval (psq_chart ts) (pom_word rs cells) x*n +
    pcr_eval (psq_chart ts) (pom_word rs cells) y = a*n+b`
    by (full_simp_tac bool_ss [psq_chart_def] >> metis_tac[pcd_eval]) >>
  `pcr_eval (psq_chart ts) (pom_word rs cells) y < n` by metis_tac[psq_word_bound] >>
  asm_simp_tac bool_ss [LET_THM] >> metis_tac[pcd_decode]
QED
