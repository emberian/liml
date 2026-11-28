Theory demandFrustumDiagnostic
Ancestors demandFrustum generativeDemandCutEquivalence generativeDemandEquivalence
          generativeFrameWire interactionResidentParts list pair option

(* The two observations are included so a receiving vat can reproduce the
   exact disagreement by applying the witness events to both validated images. *)
Definition gdv_put_hint_def:
  gdv_put_hint = iwr_pair gfw_put_rows (iwr_pair gfw_put_rows
    (iwr_pair (iwr_list iwr_word) (iwr_list iwr_word)))
End
Definition gdv_get_hint_def:
  gdv_get_hint = ird_pair gfw_get_rows (ird_pair gfw_get_rows
    (ird_pair (ird_list ird_word) (ird_list ird_word)))
End
Theorem gdv_hint_exact:
  ird_exact gdv_get_hint gdv_put_hint
Proof
  rw[gdv_get_hint_def,gdv_put_hint_def] >>
  rpt (irule ird_pair_exact >> conj_tac) >> simp[gfw_rows_exact,ird_list_exact,ird_word_exact]
QED
Definition gdv_hint_def:
  gdv_hint (11::words) =
    (case gdv_get_hint words of SOME (row,[]) => SOME row | _ => NONE) /\
  gdv_hint _ = NONE
End

Theorem gdv_decode_hint:
  gdv_hint out = SOME hint <=> out = 11::gdv_put_hint hint
Proof
  Cases_on `out` >> simp[gdv_hint_def] >> Cases_on `h = 11` >>
  gvs[gdv_hint_def,AllCaseEqs(),REWRITE_RULE [ird_exact_def] gdv_hint_exact]
QED
Theorem gdv_put_hint_oneone:
  gdv_put_hint a = gdv_put_hint b <=> a = b
Proof
  `gdv_hint (11::gdv_put_hint a) = SOME a` by simp[gdv_decode_hint] >>
  `gdv_hint (11::gdv_put_hint b) = SOME b` by simp[gdv_decode_hint] >>
  metis_tac[optionTheory.SOME_11]
QED

Theorem gdv_yes:
  gdv_compare mode l r = [10] <=> gdv_valid l /\ gdv_valid r /\ gdv_same mode l r
Proof
  simp[gdv_compare_def,gdv_same_def] >>
  BasicProvers.every_case_tac >> simp[] >> metis_tac[]
QED

Theorem gdv_hint_fields:
  gdv_hint (gdv_compare mode l r) = SOME (fs,es,u,v) ==>
  gdv_separate mode l r = SOME (fs,es) /\
  u = gdv_visible fs l es /\ v = gdv_visible fs r es
Proof
  Cases_on `gdv_valid l` >> Cases_on `gdv_valid r` >> simp[gdv_compare_def,gdv_decode_hint] >>
  Cases_on `gdv_separate mode l r` >> simp[] >> PairCases_on `x` >> simp[] >>
  `gfw_put_rows x0 ++ gfw_put_rows x1 ++
   iwr_list iwr_word (gdv_visible x0 l x1) ++ iwr_list iwr_word (gdv_visible x0 r x1) =
   gdv_put_hint (x0,x1,gdv_visible x0 l x1,gdv_visible x0 r x1)`
    by simp[gdv_put_hint_def,iwr_pair_def,APPEND_ASSOC] >>
  simp[gdv_put_hint_oneone] >> metis_tac[]
QED

Theorem gdv_witness_minimum:
  gdv_separate mode l r = SOME (fs,es) /\ gdv_visible fs l ws <> gdv_visible fs r ws ==>
  LENGTH es <= LENGTH ws
Proof
  Cases_on `mode` >> simp[gdv_separate_def,gdv_visible_def,optionTheory.OPTION_MAP_EQ_SOME] >>
  metis_tac[gdce_shortest_at_witness,gde_distinguish_shortest]
QED
