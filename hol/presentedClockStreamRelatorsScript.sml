Theory presentedClockStreamRelators
Ancestors presentedClockStreamProduct presentedClockStreamGuards
          presentedClockStreaming presentedClockObservationSquares
          presentedClockObservation frontierClosure list pair pred_set arithmetic

(* Pull the two sides of the proposed relator back from every physical
   product point; close these pairs under all signed chart moves. *)
Definition psr_starts_def:
  psr_starts roster chart u v =
    MAP (λz. (pcr_eval chart (pcs_inverse u) z,pcr_eval chart (pcs_inverse v) z)) roster
End
Definition psr_guard_def:
  psr_guard ds ss ns old fresh f u v =
    let roster = psr_roster ds ss; chart = psr_chart old fresh in
      pcsb_memory roster ns chart (psr_starts roster chart u v) (psr_graph f)
End

Theorem psr_starts_valid:
  pcr_chart roster ns chart /\ pco_legal ns u /\ pco_legal ns v ==>
  EVERY (λ(x,y). MEM x roster /\ MEM y roster) (psr_starts roster chart u v)
Proof
  simp[psr_starts_def,EVERY_MEM,MEM_MAP,FORALL_PROD] >>
  metis_tac[pcr_members,pcs_inverse_legal]
QED

Definition psr_agree_def:
  psr_agree roster chart read u v t <=>
    !z. MEM z roster ==>
      read (pcr_eval chart t (pcr_eval chart (pcs_inverse u) z)) =
      read (pcr_eval chart t (pcr_eval chart (pcs_inverse v) z))
End

Theorem psr_seed_reads:
  ((!x y. MEM (x,y) (psr_starts roster chart u v) ==> pcsb_indist ns chart read x y) <=>
   !t. pco_legal ns t ==> psr_agree roster chart read u v t)
Proof simp[psr_starts_def,MEM_MAP,pcsb_indist_def,psr_agree_def] >> metis_tac[]
QED

Theorem psr_guard_reads:
  pcr_chart ds ns fresh /\ pcr_chart ss ns old /\ pco_legal ns u /\ pco_legal ns v ==>
  (psr_guard ds ss ns old fresh f u v <=>
   !t. pco_legal ns t ==>
     psr_agree (psr_roster ds ss) (psr_chart old fresh) (psr_graph f) u v t)
Proof
  strip_tac >> simp[psr_guard_def,LET_THM] >>
  `pcr_chart (psr_roster ds ss) ns (psr_chart old fresh)` by metis_tac[psr_wf] >>
  `EVERY (λ(x,y). MEM x (psr_roster ds ss) /\ MEM y (psr_roster ds ss))
    (psr_starts (psr_roster ds ss) (psr_chart old fresh) u v)` by metis_tac[psr_starts_valid] >>
  asm_simp_tac bool_ss [pcsb_memory_exact,psr_seed_reads]
QED

(* All legal prefixes biject with all legal inverse suffixes. Prefixes
   may be arbitrarily long and need not fix the opening comparison. *)
Theorem psr_guard_exact:
  pcr_chart ds ns fresh /\ pcr_chart ss ns old /\ psr_maps ds ss f /\
  pco_legal ns u /\ pco_legal ns v ==>
  (psr_guard ds ss ns old fresh f u v <=>
   !w. pco_legal ns w ==>
     pcr_equal ds (pcr_carry old fresh f (w ++ u) (w ++ u))
                  (pcr_carry old fresh f (w ++ v) (w ++ v)))
Proof
  strip_tac >>
  `!w. pco_legal ns w ==>
    (pcr_equal ds (pcr_carry old fresh f (w ++ u) (w ++ u))
                  (pcr_carry old fresh f (w ++ v) (w ++ v)) <=>
     psr_agree (psr_roster ds ss) (psr_chart old fresh) (psr_graph f) u v (pcs_inverse w))`
    by (rpt strip_tac >> pure_rewrite_tac[psr_agree_def] >> irule psr_open_defn >> metis_tac[]) >>
  asm_simp_tac bool_ss [psr_guard_reads] >>
  metis_tac[pcs_inverse_inverse,pcs_inverse_legal]
QED

Theorem psr_guard_refuted:
  pcr_chart ds ns fresh /\ pcr_chart ss ns old /\ psr_maps ds ss f /\
  pco_legal ns u /\ pco_legal ns v ==>
  (~psr_guard ds ss ns old fresh f u v <=>
   ?w d. pco_legal ns w /\ MEM d ds /\
     pcr_carry old fresh f (w ++ u) (w ++ u) d <>
     pcr_carry old fresh f (w ++ v) (w ++ v) d)
Proof rw[psr_guard_exact,pcr_equal_def,EVERY_MEM] >> metis_tac[]
QED

(* fc_close may list the same state through several rules. Count its
   distinct synchronized point-pairs, independently of generator count. *)
Theorem psr_state_bound:
  pcr_chart roster ns chart /\ pco_legal ns u /\ pco_legal ns v ==>
  CARD (set (fc_close (pcsb_rules roster ns chart) (psr_starts roster chart u v))) <=
  CARD (set roster) * CARD (set roster)
Proof
  strip_tac >>
  qabbrev_tac `seeds = psr_starts roster chart u v` >>
  `EVERY (λ(x,y). MEM x roster /\ MEM y roster) seeds`
    by (rw[Abbr`seeds`] >> metis_tac[psr_starts_valid]) >>
  `set (fc_close (pcsb_rules roster ns chart) seeds) SUBSET (set roster CROSS set roster)`
    by (simp[SUBSET_DEF,FORALL_PROD,pcsb_reaches] >>
        fs[EVERY_MEM,FORALL_PROD] >> metis_tac[pcr_members]) >>
  metis_tac[CARD_SUBSET,FINITE_LIST_TO_SET,FINITE_CROSS,CARD_CROSS]
QED
