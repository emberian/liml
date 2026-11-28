Theory coordinateHistoryPrograms
Ancestors
  continuationHistoryProbe dependentCoordinateDescent dependentCoordinate
  dependentCoordinateProgram dependentFrameWarrant conversionSpinePath
  list alist option pair

(* A named return row is its logical edge name followed by the ten words
   actually returned by the worker. The current coordinate context reuses
   the dispatched key prefix and offer of the newest completed edge. *)
Definition chc_named_def:
  chc_named h = h.ds_received.ds_name :: h.ds_receipt
End

Definition chc_rows_def:
  chc_rows vs [] = [] /\
  chc_rows vs (h::earlier) =
    dc_context h.ds_issued.ds_count (h.ds_issued.ds_witness ++ h.ds_offer)
      h.ds_received.ds_mode h.ds_received.ds_case vs (MAP chc_named (h::earlier))
      h.ds_answer
End

Definition chc_document_def:
  chc_document body = chc_rows [] (REVERSE (FST (chp_run body)))
End

(* Rows zero through two contain the actual reply and offer, the consumed
   key coordinates, and the lexical environment respectively. The first
   completed return is row four, immediately behind the latest at row three. *)
Theorem chc_document_exact:
  !v. chc_document v =
    [[2;5;0;0;1;1;1;1;0];[5];[];
     [8;1;5;0;0;1;1;1;2;2;99];[7;1;5;0;0;1;1;1;2;2;v]]
Proof gen_tac >> EVAL_TAC
QED

Definition chc_channels_def:
  chc_channels =
    GENLIST (λi. (i,DCPField 0 i)) 9 ++ [(9,DCPField 1 0)] ++
    GENLIST (λi. (10+i,DCPField 3 i)) 11 ++ [(21,DCPField 4 10)]
End

(* The short view reports the complete current row, the normalized key
   coordinate, and every word of the latest named receipt. Its extension
   reports the preceding callback result at channel 21. *)
Definition chc_view_def:
  chc_view n v = dcc_view chc_channels (GENLIST I n) (chc_document v)
End

Theorem chc_public_collision:
  !x y. chp_chart x = chp_chart y /\ chc_view 21 x = chc_view 21 y
Proof
  rpt gen_tac >> simp[chp_hidden_by_chart,chc_view_def,chc_document_exact] >>
  EVAL_TAC
QED

Theorem chc_operands:
  !v. dcp_eval (DCPField 0 6) (chc_document v) =
          OPTION_MAP (λh. LAST h.ds_offer) (oHD (REVERSE (FST (chp_run v)))) /\
      dcp_eval (DCPField 6 1) (chc_view 21 v) =
          dcp_eval (DCPField 0 6) (chc_document v) /\
      dcp_eval (DCPField 4 10) (chc_document v) = chp_read v 1 /\
      dcp_eval (DCPField 21 1) (chc_view 22 v) = chp_read v 1
Proof gen_tac >> simp[chc_view_def,chc_document_exact,chp_hidden_by_chart] >> EVAL_TAC
QED

Theorem chc_forward_descent:
  dcc_descends roster (chc_view 21)
    (λv. OPTION_MAP (λh. LAST h.ds_offer) (oHD (REVERSE (FST (chp_run v)))))
Proof
  irule (iffLR dcc_exists_iff) >> qexists_tac `DCPField 6 1` >>
  simp[chc_operands]
QED

(* The continuation first reconstructs the old callback output, then
   executes an authored table on it. Unregistered results yield NONE. *)
Definition chc_callback_def:
  chc_callback field table =
    DCPThen field (DCPLookup table (DCPField 0 0))
End

Theorem chc_callback_apply:
  dcp_eval (chc_callback field table) rows =
    OPTION_BIND (dcp_eval field rows) (ALOOKUP table)
Proof Cases_on `dcp_eval field rows` >> simp[chc_callback_def,dcp_eval_def,dcp_focus_value]
QED

Theorem chc_callback_value:
  dcp_eval (chc_callback (DCPField 4 10) table) (chc_document v) = ALOOKUP table v /\
  dcp_eval (chc_callback (DCPField 21 1) table) (chc_view 22 v) = ALOOKUP table v
Proof
  simp[chc_callback_apply,chc_operands,chp_hidden_by_chart]
QED

Theorem chc_backwards_exact:
  (?program. !v. MEM v roster ==>
    dcp_eval program (chc_view 21 v) =
      dcp_eval (chc_callback (DCPField 4 10) table) (chc_document v)) <=>
  !x y. MEM x roster /\ MEM y roster ==> ALOOKUP table x = ALOOKUP table y
Proof
  simp[chc_callback_value,dcc_exists_iff,dcc_descends_def,chc_public_collision]
QED

Theorem chc_penultimate_obstruction:
  (?program. !v. MEM v roster ==>
     dcp_eval program (chc_view 21 v) = dcp_eval (DCPField 4 10) (chc_document v)) <=>
  !x y. MEM x roster /\ MEM y roster ==> x = y
Proof
  simp[chc_operands,chp_hidden_by_chart,dcc_exists_iff,dcc_descends_def,chc_public_collision]
QED

(* An arbitrary proposed replacement channel is sufficient exactly when
   its actual partial observations distinguish the historical values in
   this roster. The absent-channel observation also counts as a label. *)
Definition chc_extra_def:
  chc_extra channel v =
    chc_view 21 v ++ [dcc_row 21 (dcp_eval channel (chc_document v))]
End

Theorem chc_repair_criterion:
  (?decoder. !v. MEM v roster ==>
    dcp_eval decoder (chc_extra channel v) = SOME v) <=>
  !x y. MEM x roster /\ MEM y roster /\
    dcp_eval channel (chc_document x) = dcp_eval channel (chc_document y) ==> x = y
Proof
  `!x y. chc_extra channel x = chc_extra channel y <=>
      dcp_eval channel (chc_document x) = dcp_eval channel (chc_document y)` by
    (rpt gen_tac >> qspecl_then [`x`,`y`] strip_assume_tac chc_public_collision >>
     simp[chc_extra_def]) >>
  simp[dcc_exists_iff,dcc_descends_def]
QED
