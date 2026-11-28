Theory presentedClockGrownRosterExample
Ancestors presentedClockRosterGrowth presentedClockComparisonWiden presentedClockComparisonMemory
          presentedClockReadbackMemoryExample presentedClockStreaming presentedClockObservation
          list pair arithmetic

(* Port 3 was added to the old roster 0..2. Command 17 is an old
   rearrangement. Command 23 is new and exchanges ports 1 and 3. *)
Definition pgr_swap_def:
  pgr_swap (a:num) b y = if y=a then b else if y=b then a else y
End
Definition pgr_large_def:
  pgr_large =
    let move = λg. if g=17n then pgr_swap 0 1 else pgr_swap 1 3 in (move,move)
End
Definition pgr_old_def:
  pgr_old = (K (pgr_swap 0 1),K (pgr_swap 0 1))
End
Definition pgr_image_def:
  pgr_image hidden y =
    if y=0n then (PMEAnchor,F) else if y=1 then (PMEA,F) else if y=2 then (PMEB,F)
    else (PMEC,hidden)
End

Theorem pgr_retained:
  pcr_chart [0;1;2] [17] pgr_old /\
  pcr_chart [0;1;2;3] [17;23] pgr_large /\ pcsg_lift [0;1;2] [17] pgr_old pgr_large I /\
  !y. MEM y [0;1;2] ==> pgr_image T y = pgr_image F y
Proof
  simp[pcsg_lift_def,pcr_chart_def,pco_wf_def,pgr_old_def,pgr_large_def,
       FORALL_PROD,pcr_eval_def,pco_word_def,pco_letter_def] >> rpt strip_tac >>
  gvs[] >> EVAL_TAC >> rw[] >> gvs[]
QED

Definition pgr_frontier_def:
  pgr_frontier read worlds path =
    pcsg_frontier pme_sites [0;1] pme_chart read pgr_large worlds pgr_image path [0;1;2;3]
End

(* With the old public reader the extra physical choice at 3 costs nothing.
   Register the alarm: the original unpaid site moves through the enlarged
   receiving clock. Reversing the order sends the obligation to port 0. *)
Theorem pgr_permuted_debt:
  let a=(T,17); b=(T,23); rs=[F;T] in
  pgr_frontier pme_at_a rs [a;b] = [] /\
  pgr_frontier pme_extended rs [] = [3] /\
  pgr_frontier pme_extended rs [a;b] = [1] /\ pgr_frontier pme_extended rs [b;a] = [0] /\
  pgr_frontier pme_extended [F] [a;b] = []
Proof
  simp_tac bool_ss [pgr_frontier_def,pcsg_frontier_def,pcsg_gate_def,LET_THM] >>
  simp[pcsk_classify_def,pgr_image_def,pme_keys,pgr_large_def,pgr_swap_def,pcr_eval_def,
       pco_word_def,pco_letter_def,presentedClockObservationSquaresTheory.pcs_inverse_def,presentedClockObservationSquaresTheory.pcs_turn_def,FIND_thm]
QED

Theorem pgr_paid_empty_distinction:
  pcsg_gate pme_sites [0;1] pme_chart pme_extended pgr_large [] pgr_image [(T,17);(T,23)] 1 =
      PCSKEmpty /\
  pcsg_gate pme_sites [0;1] pme_chart pme_extended pgr_large [F] pgr_image [(T,17);(T,23)] 1 =
      PCSKReady (PMEC,F) /\
  pcsg_gate pme_sites [0;1] pme_chart pme_extended pgr_large [F;T] pgr_image [(T,17);(T,23)] 1 =
      PCSKAsk F T
Proof
  simp[pcsg_gate_def,pcsk_classify_def,pgr_image_def,pme_keys,pgr_large_def,pgr_swap_def,
       pcr_eval_def,pco_word_def,pco_letter_def,presentedClockObservationSquaresTheory.pcs_inverse_def,presentedClockObservationSquaresTheory.pcs_turn_def,FIND_thm]
QED
