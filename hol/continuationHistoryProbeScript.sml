Theory continuationHistoryProbe
Ancestors continuationProbe conversionSpinePath conversionSpineEquivalence
          dependentFrame residentCalculus continuationDiscriminator pred_set list option pair

(* An old and revised provider answer the same two requests, transporting the
   same warrants and replies. The callback on the first leg is editable. *)
Definition chp_edge_def:
  chp_edge name body =
    <| ds_name := name; ds_count := 1; ds_witness := [5]; ds_mode := 1;
       ds_case := 0; ds_old := [(0,[],RLit body)]; ds_fresh := []; ds_donors := [];
       ds_seams := []; ds_post := []; ds_target := RLit 5; ds_type := RNat |>
End

Definition chp_run_def:
  chp_run body =
    dsp_record df_run [] F (K [(0,5,1);(2,5,2)]) 0
      (DSPAt <| ds_key := RLit 5; ds_clock := []; ds_warrant := 1; ds_prior := NONE |>)
      [DSPIssue (chp_edge 7 body); DSPReturn (chp_edge 7 body) 2;
       DSPIssue (chp_edge 8 99); DSPReturn (chp_edge 8 99) 2]
End

(* This chart sees the resident's entire current public cut AND the entire
   most-recent receipt. A continuation may request a field of an earlier
   checked hop by age, counted from the newest one. *)
Definition chp_chart_def:
  chp_chart body = (dse_cut [] F (SND (chp_run body)),
    OPTION_MAP (λh. h.ds_receipt) (oHD (REVERSE (FST (chp_run body)))))
End

Definition chp_read_def:
  chp_read body age =
    OPTION_MAP (λh. LAST h.ds_receipt) (oEL age (REVERSE (FST (chp_run body))))
End

Theorem chp_actual_history:
  !v. MAP (λh. (h.ds_received.ds_name,h.ds_answer,LAST h.ds_receipt))
          (FST (chp_run v)) = [(7,2,v); (8,2,99)]
Proof gen_tac >> EVAL_TAC
QED

Theorem chp_hidden_by_chart:
  !a b. chp_chart a = chp_chart b /\ chp_read a 0 = SOME 99 /\ chp_read a 1 = SOME a
Proof rpt gen_tac >> EVAL_TAC
QED

Theorem chp_concrete_collision:
  cdp_conflict [17;31] chp_chart chp_read [0;1] = SOME (17,31,1)
Proof EVAL_TAC
QED

(* Varying only that first callback gives arbitrarily many genuinely
   different continuations in ONE public endpoint fiber. There is a sharp
   lower bound even though the most recent receipt is literally identical. *)
Theorem chp_signature[simp]:
  cdp_signature [1] chp_read x = [SOME x]
Proof simp[cdp_signature_def,chp_hidden_by_chart]
QED

Theorem chp_minimum:
  (?key. cdi_adequate rows chp_chart (cdp_signature [1] chp_read) key /\
         !x. MEM x rows ==> key x < n) <=>
  CARD (set rows) <= n
Proof
  `set (cdi_values rows chp_chart (cdp_signature [1] chp_read) (chp_chart 0)) =
   IMAGE (λx. [SOME x]) (set rows)` by
    (simp[EXTENSION,cdi_member,IN_IMAGE] >> metis_tac[chp_hidden_by_chart]) >>
  `CARD (IMAGE (λx. [SOME x]) (set rows)) = CARD (set rows)` by
    (match_mp_tac CARD_INJ_IMAGE >> simp[]) >>
  `LENGTH (cdi_values rows chp_chart (cdp_signature [1] chp_read) (chp_chart 0)) =
    CARD (set rows)` by metis_tac[cdi_size] >>
  qspecl_then [`rows`,`chp_chart`,`cdp_signature [1] chp_read`,`chp_chart 0`,`n`] mp_tac
    (Q.GENL [`rows`,`chart`,`sigof`,`here`,`n`] cdi_fits) >>
  simp[chp_hidden_by_chart]
QED
