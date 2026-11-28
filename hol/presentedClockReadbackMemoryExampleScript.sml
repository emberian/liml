Theory presentedClockReadbackMemoryExample
Ancestors presentedClockComparisonWiden presentedClockComparisonMemory presentedClockStreamClients presentedClockStreamGuards presentedClockStreaming
          presentedClockObservation list pair option

(* Two cranes exchange adjacent berths and leave the anchor alone. Each
   physical site also carries a concealed bit. The old public method says
   only whether the site currently occupies berth A. *)
Datatype:
  pme_berth = PMEAnchor | PMEA | PMEB | PMEC
End

Definition pme_ab_def:
  pme_ab PMEA = PMEB /\ pme_ab PMEB = PMEA /\
  pme_ab PMEC = PMEC /\ pme_ab PMEAnchor = PMEAnchor
End
Definition pme_bc_def:
  pme_bc PMEB = PMEC /\ pme_bc PMEC = PMEB /\
  pme_bc PMEA = PMEA /\ pme_bc PMEAnchor = PMEAnchor
End
Definition pme_crane_def:
  pme_crane j = if j = 0n then pme_ab else pme_bc
End
Definition pme_move_def:
  pme_move j (x,b:bool) = (pme_crane j x,b)
End
Definition pme_chart_def:
  pme_chart = (pme_move,pme_move)
End
Definition pme_sites_def:
  pme_sites = FLAT (MAP (λx. [(x,F);(x,T)]) [PMEAnchor;PMEA;PMEB;PMEC])
End
Definition pme_at_a_def:
  pme_at_a (x,b:bool) <=> x = PMEA
End
Definition pme_at_b_def:
  pme_at_b (x,b:bool) <=> x = PMEB
End
Definition pme_alarm_def:
  pme_alarm (x,b:bool) <=> x = PMEA /\ b
End
Definition pme_extended_def:
  pme_extended site = (pme_at_a site,pme_alarm site)
End

Theorem pme_site[simp]:
  MEM x pme_sites
Proof PairCases_on `x` >> Cases_on `x0` >> Cases_on `x1` >> EVAL_TAC
QED
Theorem pme_chart_wf:
  pcr_chart pme_sites [0;1] pme_chart
Proof
  simp[pcr_chart_def,pco_wf_def,pme_chart_def,FORALL_PROD] >>
  rpt gen_tac >> Cases_on `p_1` >> EVAL_TAC >> rw[] >> gvs[pme_ab_def,pme_bc_def]
QED

Theorem pme_coordinates:
  !w x b. pcr_eval pme_chart w (x,b) = (pco_word pme_crane pme_crane w x,b)
Proof
  Induct >- simp[pcr_eval_def,pco_word_def,pme_chart_def] >>
  PairCases >> Cases_on `h0` >>
  fs[pcr_eval_def,pco_word_def,pme_chart_def,pco_letter_def,pme_move_def]
QED
Triviality pme_anchor:
  !w. pco_word pme_crane pme_crane w PMEAnchor = PMEAnchor
Proof
  Induct >> simp[pco_word_def] >> PairCases >> Cases_on `h0` >>
  simp[pco_letter_def,pme_crane_def] >> rw[] >> simp[pme_ab_def,pme_bc_def]
QED

(* A route to the A reader distinguishes each moving berth. The signed
   C route also witnesses the noncommuting order of the two cranes. *)
Definition pme_probe_def:
  pme_probe PMEA = [] /\ pme_probe PMEB = [(T,0)] /\
  pme_probe PMEC = [(F,1);(T,0)] /\ pme_probe PMEAnchor = []
End
Theorem pme_probe_legal[simp]:
  pco_legal [0;1] (pme_probe x)
Proof Cases_on `x` >> EVAL_TAC
QED
Theorem pme_probe_site:
  x <> PMEAnchor ==>
  (pme_at_a (pcr_eval pme_chart (pme_probe x) (y,b)) <=> x = y)
Proof Cases_on `x` >> Cases_on `y` >> EVAL_TAC
QED
Theorem pme_order:
  pcr_eval pme_chart [(F,1);(T,0)] (PMEC,b) = (PMEA,b) /\
  pcr_eval pme_chart [(T,0);(F,1)] (PMEC,b) = (PMEB,b)
Proof EVAL_TAC
QED

Triviality pme_old_separates:
  pcsb_indist [0;1] pme_chart pme_at_a (x,b) (y,c) ==> x = y
Proof
  simp[pcsb_indist_def] >> strip_tac >>
  first_assum (qspec_then `pme_probe x` mp_tac) >>
  first_assum (qspec_then `pme_probe y` mp_tac) >>
  Cases_on `x = PMEAnchor` >> Cases_on `y = PMEAnchor` >>
  simp[pme_probe_site] >> metis_tac[]
QED
Theorem pme_old_memory:
  pcsb_indist [0;1] pme_chart pme_at_a (x,b) (y,c) <=> x = y
Proof
  eq_tac >- metis_tac[pme_old_separates] >>
  rw[pcsb_indist_def,pme_coordinates,pme_at_a_def]
QED

(* Even when the immediate old answer is false, a saved old key can
   supply the new “at B” method by one more legal A/B exchange. *)
Theorem pme_b_from_old:
  pme_at_b (pcr_eval pme_chart w (x,b)) =
  pme_at_a (pcr_eval pme_chart (w ++ [(T,0)]) (x,b))
Proof
  simp[pme_coordinates,pco_word_append,pco_word_def,pco_letter_def,pme_crane_def,
       pme_at_a_def,pme_at_b_def] >>
  Cases_on `pco_word pme_crane pme_crane w x` >> simp[pme_ab_def]
QED

Theorem pme_alarm_memory:
  pcsb_indist [0;1] pme_chart pme_extended (x,b) (y,c) <=>
  x = y /\ (x = PMEAnchor \/ b = c)
Proof
  eq_tac
  >- (strip_tac >>
      `pcsb_indist [0;1] pme_chart pme_at_a (x,b) (y,c)` by
        fs[pcsb_indist_def,pme_extended_def] >>
      `x = y` by metis_tac[pme_old_memory] >> gvs[] >>
      Cases_on `x = PMEAnchor` >> simp[] >>
      fs[pcsb_indist_def] >>
      qpat_x_assum `!w. _ ==> pme_extended _ = _` (qspec_then `pme_probe x` mp_tac) >>
      Cases_on `x` >> EVAL_TAC >> gvs[]) >>
  strip_tac >> gvs[pcsb_indist_def,pme_extended_def,pme_coordinates,pme_anchor,
                    pme_at_a_def,pme_alarm_def]
QED

Definition pme_two_berths_def:
  pme_two_berths z = (pme_at_a z,pme_at_b z)
End
Theorem pme_two_berths_memory:
  pcsb_indist [0;1] pme_chart pme_two_berths (x,b) (y,c) <=> x = y
Proof
  eq_tac
  >- (strip_tac >> irule pme_old_separates >>
      qexistsl_tac [`b`,`c`] >> fs[pcsb_indist_def,pme_two_berths_def]) >>
  rw[pcsb_indist_def,pme_two_berths_def,pme_coordinates,pme_at_a_def,pme_at_b_def]
QED

(* The same old C record admits either alarm reply to the signed request.
   A previous clear reading of precisely that route is usable evidence. *)
Definition pme_saved_clear_def:
  pme_saved_clear site <=> ~pme_alarm (pcr_eval pme_chart (pme_probe PMEC) site)
End
Theorem pme_saved_clear:
  pme_saved_clear (x,b) <=> x <> PMEC \/ ~b
Proof Cases_on `x` >> EVAL_TAC
QED
Theorem pme_request:
  pme_alarm (PMEC,b) = F /\
  pme_alarm (pcr_eval pme_chart [(F,1);(T,0)] (PMEC,b)) = b /\
  pme_alarm (pcr_eval pme_chart [(T,0);(F,1)] (PMEC,b)) = F /\
  pme_alarm (pcr_eval pme_chart w (PMEAnchor,b)) = F
Proof simp[pme_order,pme_coordinates,pme_anchor,pme_alarm_def] >> EVAL_TAC
QED

Theorem pme_guards:
  psc_guard pme_sites [0;1] pme_chart [()] (K (PMEC,F)) (K (PMEC,T)) pme_at_a /\
  psc_guard pme_sites [0;1] pme_chart [()] (K (PMEC,F)) (K (PMEC,T)) pme_two_berths /\
  ~psc_guard pme_sites [0;1] pme_chart [()] (K (PMEC,F)) (K (PMEC,T)) pme_extended /\
  psc_guard pme_sites [0;1] pme_chart [()] (K (PMEAnchor,F)) (K (PMEAnchor,T)) pme_extended
Proof
  simp[psc_guard_exact,pme_chart_wf,pme_old_memory,pme_two_berths_memory,pme_alarm_memory]
QED

Definition pme_swapped_clear_def:
  pme_swapped_clear site <=> ~pme_alarm (pcr_eval pme_chart [(T,0);(F,1)] site)
End
Theorem pme_swapped_clear:
  pme_swapped_clear (x,b) <=> x <> PMEB \/ ~b
Proof Cases_on `x` >> EVAL_TAC
QED

Triviality pme_rep_tests:
  pcsk_same pme_sites [0;1] pme_chart pme_at_a (x,b) = (λ(y,c). x = y) /\
  pcsk_same pme_sites [0;1] pme_chart pme_two_berths (x,b) = (λ(y,c). x = y) /\
  pcsk_same pme_sites [0;1] pme_chart pme_extended (x,b) =
    (λ(y,c). x = y /\ (x = PMEAnchor \/ b = c))
Proof
  simp[FUN_EQ_THM,FORALL_PROD,pcsk_same_exact,pme_chart_wf,pme_old_memory,
       pme_two_berths_memory,pme_alarm_memory]
QED
Theorem pme_keys:
  pcsk_rep pme_sites [0;1] pme_chart pme_at_a (x,b) = (x,F) /\
  pcsk_rep pme_sites [0;1] pme_chart pme_two_berths (x,b) = (x,F) /\
  pcsk_rep pme_sites [0;1] pme_chart pme_extended (x,b) = (x,if x = PMEAnchor then F else b)
Proof
  simp_tac bool_ss [pcsk_rep_def,pme_rep_tests] >> Cases_on `x` >> Cases_on `b` >> EVAL_TAC
QED

Triviality pme_key_functions:
  pcsk_rep pme_sites [0;1] pme_chart pme_at_a = (λ(x,b). (x,F)) /\
  pcsk_rep pme_sites [0;1] pme_chart pme_two_berths = (λ(x,b). (x,F)) /\
  pcsk_rep pme_sites [0;1] pme_chart pme_extended = (λ(x,b). (x,if x = PMEAnchor then F else b))
Proof simp[FUN_EQ_THM,FORALL_PROD,pme_keys]
QED

Definition pme_install_def:
  pme_install expanded x eligible =
    pcsk_widen pme_sites [0;1] pme_chart pme_at_a expanded (x,F) eligible
End

Theorem pme_derived_install:
  pme_install pme_two_berths x (K T) = PCSKReady (x,F)
Proof
  simp_tac bool_ss [pme_install_def,pcsk_widen_def,pcsk_cases_def,pme_key_functions] >>
  Cases_on `x` >> EVAL_TAC
QED

(* Anchored origins still differ physically, yet either origin pays for
   the same widened key. At C, the clear receipt discharges the split
   only when it names the correct order of the two cranes. *)
Theorem pme_alarm_install:
  pme_install pme_extended PMEAnchor (K T) = PCSKReady (PMEAnchor,F) /\
  pme_install pme_extended PMEC (K T) = PCSKAsk (PMEC,F) (PMEC,T) /\
  pme_install pme_extended PMEC pme_saved_clear = PCSKReady (PMEC,F) /\
  pme_install pme_extended PMEC pme_swapped_clear = PCSKAsk (PMEC,F) (PMEC,T)
Proof
  simp_tac bool_ss [pme_install_def,pcsk_widen_def,pcsk_cases_def,pme_key_functions] >>
  EVAL_TAC
QED
