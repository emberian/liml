Theory presentedClockGraphExecution
Ancestors presentedClockPartitionExecution presentedClockGraphWitness presentedClockStreaming
  presentedClockObservation presentedClockPermutation presentedClockPartitionClosure

(* Application of the translated partition function to the framed table
   packet returns [1] exactly for a correct transported readback. *)
Theorem pcg_native_transport =
  REWRITE_RULE [GSYM pcp_native_packet_accept] pcg_check_transport

Definition pcg_chart_def:
  pcg_chart ts = (pcw_forward ts,pcw_backward ts)
End
Triviality pcg_chart_wf:
  pcw_actions n ts ==>
  pcr_chart (GENLIST I n) (GENLIST I (LENGTH ts)) (pcg_chart ts)
Proof simp[pcr_chart_def,pcg_chart_def,pco_wf_def] >> metis_tac[pcw_actions_wf]
QED
Triviality pcg_chart_word:
  pcr_eval (pcg_chart ts) w x = pcg_word ts w x
Proof simp[pcr_eval_def,pcg_chart_def,pcg_word_def]
QED

(* On the receiving roster, the accepted candidate is the unique map
   obtained by pulling back the receiving word and applying the source word. *)
Theorem pcg_native_carry:
  pcw_actions m os /\ pcw_actions n ns /\ pcg_legal os u /\ pcg_legal ns v /\
  (!d. d < n ==> f d < m) ==>
  (AppReturns
    (LIST_TYPE NUM (pcp_packet (n*m*2) (pcg_tables n m os ns f f')
       (pcg_rel (LENGTH os) (LENGTH ns) u v) (GENLIST I (n*m*2)) []))
    pcp_wire_v (LIST_TYPE NUM [1]) <=>
   pcr_equal (GENLIST I n) f' (pcr_carry (pcg_chart os) (pcg_chart ns) f u v))
Proof
  strip_tac >> asm_simp_tac bool_ss [pcg_native_transport] >>
  PURE_REWRITE_TAC [GSYM pcp_point,GSYM pcg_chart_word] >>
  irule pcr_unique >> qexists_tac `GENLIST I (LENGTH ns)` >>
  fs[pcg_chart_wf,pcg_legal_def]
QED
