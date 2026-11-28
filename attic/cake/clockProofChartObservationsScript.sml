Theory clockProofChartObservations
Ancestors clockProofChartClosure clockProofChartLaws clockProofChart
          clockProofHandlerObservations clockProofDegreeTranslation clockProofDegree
          circleTransport ml_translator
Libs preamble

(* Positive probes suffice to classify these pointed, reversal-equivariant
   programs. A single generator suffices only in the uniform sublanguage. *)
Theorem cpc_chart_observations:
  (CT_INT_TYPE --> CT_INT_TYPE) (cpc_apply a) f /\
  (CT_INT_TYPE --> CT_INT_TYPE) (cpc_apply b) g ==>
  ((!k out. AppReturns (CT_INT_TYPE k) f (CT_INT_TYPE out) <=>
            AppReturns (CT_INT_TYPE k) g (CT_INT_TYPE out)) <=>
   !n. cpc_apply a (CPos (SUC n)) = cpc_apply b (CPos (SUC n)))
Proof
  strip_tac >>
  `(!k out. AppReturns (CT_INT_TYPE k) f (CT_INT_TYPE out) <=>
            AppReturns (CT_INT_TYPE k) g (CT_INT_TYPE out)) <=>
    !k. cpc_apply a k = cpc_apply b k` by metis_tac[cpt_signed_handler_exact] >>
  asm_rewrite_tac[] >> eq_tac >- simp[] >>
  strip_tac >> gen_tac >> Cases_on `k` >- (Cases_on `n` >> simp[cpc_pointed]) >>
  `CNeg n = ct_neg (CPos (SUC n))` by simp[ct_neg_def] >>
  metis_tac[cpc_odd]
QED

Theorem cpc_cannot_flatten:
  (CT_INT_TYPE --> CT_INT_TYPE)
    (cpc_apply (CPCAt 1 (CPCSet (CPos 3)) (CPCLinear CPTIncoming))) cl ==>
  !p f. (CT_INT_TYPE --> CT_INT_TYPE) (cpt_apply p) f ==>
    ?k out. AppReturns (CT_INT_TYPE k) cl (CT_INT_TYPE out) /\
            ~AppReturns (CT_INT_TYPE k) f (CT_INT_TYPE out)
Proof
  rpt strip_tac >>
  `?k. cpc_apply (CPCAt 1 (CPCSet (CPos 3)) (CPCLinear CPTIncoming)) k <> cpt_apply p k`
    by metis_tac[cpc_nonuniform] >>
  metis_tac[cpt_signed_handler_exact]
QED
