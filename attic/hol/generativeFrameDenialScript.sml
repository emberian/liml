Theory generativeFrameDenial
Ancestors generativeFrameAdmission generativeFrameWire generativeFrame list

(* After a validated issue the only outcomes on an independent answer are
   completed delivery and a current-cut refusal. A malformed envelope is a
   separate outcome at the raw word boundary. *)
Theorem gf_typed_delivery_cases:
  gf_run (SOME a) later env home path (GFPlan key permit dest action) = [2] \/
  gf_run (SOME a) later env home path (GFPlan key permit dest action) =
   [3;key;dest;a;rq_ticket_move path a;gf_answer action (rq_ticket_move path a);rq_clock_code path]
Proof simp[gf_run_def,LET_THM] >> rpt IF_CASES_TAC >> simp[]
QED

Theorem gfw_refusal_exact:
  gf_scope rows [] = SOME env /\ gf_compile env k p d c = SOME (GFPlan key permit dest action) /\
  gf_run NONE issued env home path (GFPlan key permit dest action) = [1] ==>
  (gfw_wire (1::a::(gfw_put_rows (current ++ extra) ++
     gfw_wire (0::(gfw_put_rows issued ++ gfw_put_image (k,p,d,c,home,path,rows))))) = [2] <=>
   ?f. MEM f (df_missing current (gf_debts env home path key permit a)) /\ ~MEM f extra)
Proof
  strip_tac >>
  mp_tac (Q.INST [`fs` |-> `issued`, `h` |-> `home`, `later` |-> `current ++ extra`,
    `plan` |-> `GFPlan key permit dest action`] gfw_issue_resume) >> simp[] >>
  disch_then assume_tac >>
  mp_tac (Q.INST [`later` |-> `current ++ extra`] gf_typed_delivery_cases) >>
  mp_tac gfw_resume_at_cut >> simp[EVERY_MEM] >> metis_tac[CONS_11,DECIDE ``2 <> 3``]
QED
