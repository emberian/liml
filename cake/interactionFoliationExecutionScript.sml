Theory interactionFoliationExecution
Ancestors interactionFoliationMachine interactionResidentAdequacy interactionResidentCodec
          interactionResidentMount interactionResidentLaws interactionResidentWords interactionResident
          interactionFoliationProbe list pair option

(* The closure in these statements is the shipped resident worker. The result
   includes the new program counter and the complete ordered accepted schema. *)
Theorem ife_show:
  ifm_closed g index states /\ MEM live states ==>
    (ira_call (2::index live::iwr_code (ifm_code g name index states)) out <=>
     out = 1::iwr_port (ifm_port name live))
Proof
  strip_tac >>
  `rr_valid (ifm_code g name index states)` by metis_tac[ifm_admitted_code] >>
  `oEL (index live) (ifm_code g name index states) = SOME (ifm_node g name index live)`
    by metis_tac[ifm_compiled_node] >>
  simp[ira_show,rrc_show_def,rr_offer_def,ifm_signature,EQ_SYM_EQ]
QED

Theorem ife_run:
  ifm_closed g index states /\ MEM live states ==>
    (ira_call (3::index live::(iwr_code (ifm_code g name index states) ++ iwr_msg msg)) out <=>
     out = case ifm_send g name live msg of NONE => [] | SOME later =>
       1::index later::iwr_port (ifm_port name later))
Proof
  strip_tac >>
  `rr_valid (ifm_code g name index states)` by (irule ifm_admitted_code >> simp[]) >>
  `oEL (index live) (ifm_code g name index states) = SOME (ifm_node g name index live)`
    by (irule ifm_compiled_node >> simp[]) >>
  simp[ira_step,rrc_step_def,rr_advance_def,ifm_reply] >>
  Cases_on `ifm_send g name live msg` >> simp[] >>
  `MEM x states` by
    (Cases_on `msg` >> fs[ifm_closed_def,ifm_send_def,AllCaseEqs()] >> metis_tac[]) >>
  `oEL (index x) (ifm_code g name index states) = SOME (ifm_node g name index x)`
    by (irule ifm_compiled_node >> simp[]) >>
  simp[rr_offer_def,ifm_signature,EQ_SYM_EQ]
QED

Theorem ife_fire:
  ifm_closed g index states /\ MEM live states /\ MEM a live ==>
    (ira_call (3::index live::(iwr_code (ifm_code g name index states) ++
      iwr_msg (RRMsg (ifm_port name live) a []))) out <=>
      out = 1::index (ifm_after g live a)::iwr_port (ifm_port name (ifm_after g live a)))
Proof rw[ife_run,ifm_send_def]
QED
