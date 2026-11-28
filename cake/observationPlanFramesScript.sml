Theory observationPlanFrames
Ancestors interactionResidentWords interactionResidentParts list pair option

(* Count prefixes include empty admission rows. Partial requests also carry
   physical world ordinals, distinguishing an absent world from a refusal. *)
Definition opp_get_rows_def:
  opp_get_rows =
    ird_list (ird_list ird_word)
End
Definition opp_put_rows_def:
  opp_put_rows =
    iwr_list (iwr_list iwr_word)
End
Definition opp_get_upper_def:
  opp_get_upper get =
    ird_pair ird_word (ird_pair opp_get_rows (ird_pair get (ird_pair ird_word (ird_word))))
End
Definition opp_put_upper_def:
  opp_put_upper put =
    iwr_pair iwr_word (iwr_pair opp_put_rows (iwr_pair put (iwr_pair iwr_word (iwr_word))))
End
Definition opp_get_partial_def:
  opp_get_partial get =
    ird_pair ird_word (ird_pair opp_get_rows (ird_pair (ird_list ird_word) (ird_pair get (ird_pair ird_word (ird_word)))))
End
Definition opp_put_partial_def:
  opp_put_partial put =
    iwr_pair iwr_word (iwr_pair opp_put_rows (iwr_pair (iwr_list iwr_word) (iwr_pair put (iwr_pair iwr_word (iwr_word)))))
End
Definition opp_get_lower_def:
  opp_get_lower =
    ird_pair ird_word (ird_pair opp_get_rows (ird_pair ird_word (opp_get_rows)))
End
Definition opp_put_lower_def:
  opp_put_lower =
    iwr_pair iwr_word (iwr_pair opp_put_rows (iwr_pair iwr_word (opp_put_rows)))
End
Definition opp_get_partial_lower_def:
  opp_get_partial_lower =
    ird_pair ird_word (ird_pair opp_get_rows (ird_pair (ird_list ird_word) (ird_pair ird_word (opp_get_rows))))
End
Definition opp_put_partial_lower_def:
  opp_put_partial_lower =
    iwr_pair iwr_word (iwr_pair opp_put_rows (iwr_pair (iwr_list iwr_word) (iwr_pair iwr_word (opp_put_rows))))
End

Theorem opp_rows_exact:
  ird_exact opp_get_rows opp_put_rows
Proof
  simp[opp_get_rows_def,opp_put_rows_def] >> rpt strip_tac >>
  rpt (irule ird_list_exact ORELSE (irule ird_pair_exact >> conj_tac)) >>
  simp[ird_word_exact]
QED

Theorem opp_upper_exact:
  ird_exact get put ==> ird_exact (opp_get_upper get) (opp_put_upper put)
Proof
  simp[opp_get_upper_def,opp_put_upper_def] >> rpt strip_tac >>
  rpt (irule ird_list_exact ORELSE (irule ird_pair_exact >> conj_tac)) >>
  simp[ird_word_exact,opp_rows_exact]
QED

Theorem opp_partial_exact:
  ird_exact get put ==> ird_exact (opp_get_partial get) (opp_put_partial put)
Proof
  simp[opp_get_partial_def,opp_put_partial_def] >> rpt strip_tac >>
  rpt (irule ird_list_exact ORELSE (irule ird_pair_exact >> conj_tac)) >>
  simp[ird_word_exact,opp_rows_exact]
QED

Theorem opp_lower_exact:
  ird_exact opp_get_lower opp_put_lower
Proof
  simp[opp_get_lower_def,opp_put_lower_def] >> rpt strip_tac >>
  rpt (irule ird_list_exact ORELSE (irule ird_pair_exact >> conj_tac)) >>
  simp[ird_word_exact,opp_rows_exact]
QED

Theorem opp_partial_lower_exact:
  ird_exact opp_get_partial_lower opp_put_partial_lower
Proof
  simp[opp_get_partial_lower_def,opp_put_partial_lower_def] >> rpt strip_tac >>
  rpt (irule ird_list_exact ORELSE (irule ird_pair_exact >> conj_tac)) >>
  simp[ird_word_exact,opp_rows_exact]
QED

Definition opp_request_def:
  opp_request get serve ws =
    case get ws of SOME (q,[]) => serve q | _ => ([]:num list)
End

Theorem opp_request_packet:
  ird_exact get put ==> opp_request get serve (put q) = serve q
Proof
  strip_tac >> `get (put q) = SOME (q,[])` by fs[ird_exact_def] >>
  simp[opp_request_def]
QED
Theorem opp_request_result:
  ird_exact get put /\ out <> [] ==>
    (opp_request get serve ws = out <=> ?q. ws = put q /\ serve q = out)
Proof
  strip_tac >> reverse eq_tac >- (rw[] >> metis_tac[opp_request_packet]) >>
  simp[opp_request_def,AllCaseEqs(),EXISTS_PROD] >> fs[ird_exact_def] >> metis_tac[]
QED

Definition opp_report_def:
  opp_report NONE = [0n] /\
  opp_report (SOME rows) = 1 :: iwr_list (iwr_pair iwr_word iwr_word) rows
End
Definition opp_trace_def:
  opp_trace NONE = [0n] /\
  opp_trace (SOME (leaf,path)) = 1 :: leaf :: iwr_list (iwr_pair iwr_word iwr_bit) path
End

Triviality opp_injective:
  ird_exact get put ==> (put x = put y <=> x = y)
Proof simp[ird_exact_def] >> metis_tac[APPEND_NIL,SOME_11,PAIR_EQ]
QED

val row_inj = fn right => MATCH_MP opp_injective
  (MATCH_MP ird_list_exact (MATCH_MP ird_pair_exact (CONJ ird_word_exact right)));
Theorem opp_report_readback:
  opp_report result = 1 :: iwr_list (iwr_pair iwr_word iwr_word) pairs <=> result = SOME pairs
Proof Cases_on `result` >> simp[opp_report_def,row_inj ird_word_exact]
QED
Theorem opp_trace_readback:
  opp_trace result = 1 :: leaf :: iwr_list (iwr_pair iwr_word iwr_bit) path <=> result = SOME (leaf,path)
Proof
  Cases_on `result` >> simp[opp_trace_def] >> PairCases_on `x` >>
  simp[opp_trace_def,row_inj ird_bit_exact]
QED
