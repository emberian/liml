Theory scopedInteractionResidualExecution
Ancestors scopedInteractionResidual scopedFamilyExecution scopedReplyFamily
          scopedDebtAdmission list

(* This is the read made by reopen-scoped with residual=true: replay
   establishes the previously reached slots, then one opcode-17 call
   decides each distinct current ground. *)
Theorem sire_reopen:
  sfe_report old ed q row j = SFWait slots debt ==>
    let required = sf_holes [] slots; missing = sfe_missing now slots in
      ALL_DISTINCT required /\ ALL_DISTINCT missing /\
      (!g. MEM g required ==> (MEM g missing <=> ~sfe_ground now g)) /\
      sfe_report now ed q row j = if missing = [] then SFPaid slots else SFWait slots missing
Proof
  simp[sfe_report_exact,sfe_missing_exact,sfe_ground_exact,sf_holes_distinct,
       LET_THM,sf_holes_mem] >>
  strip_tac >> drule sdp_reached >> simp[sdp_view_def]
QED

Theorem sire_reopen_after_cut_change:
  sfe_report old ed q row j = SFWait slots debt ==>
    let next = sir_cut old withdrawn supplied;
        delta = sir_update (sf_holes [] slots) debt withdrawn supplied in
      sfe_missing next slots = delta /\
      sfe_report next ed q row j = if delta = [] then SFPaid slots else SFWait slots delta
Proof
  simp[sfe_report_exact,sfe_missing_exact,LET_THM] >>
  strip_tac >> drule sdp_reached >> strip_tac >>
  simp[sir_update_exact,sdp_view_def]
QED
