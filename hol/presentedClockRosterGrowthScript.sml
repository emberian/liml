Theory presentedClockRosterGrowth
Ancestors presentedClockComparisonWiden presentedClockComparisonMemory presentedClockStreamGuards
          presentedClockStreaming presentedClockObservationSquares presentedClockObservation
          alist list pair option

(* Old physical charts can embed into larger ones. Extension along old
   command names requires a square at each signed generator. *)
Definition pcsg_lift_def:
  pcsg_lift xs ns small large embed <=>
    !s x. MEM (SND s) ns /\ MEM x xs ==>
      pcr_eval large [s] (embed x) = embed (pcr_eval small [s] x)
End

Theorem pcsg_lift_word:
  pcr_chart xs ns small /\ pcsg_lift xs ns small large embed ==>
  !w x. pco_legal ns w /\ MEM x xs ==>
    pcr_eval large w (embed x) = embed (pcr_eval small w x)
Proof
  strip_tac >> Induct >- simp[pcr_eval_def,pco_word_def] >>
  rpt strip_tac >>
  `pco_legal ns [h] /\ MEM (SND h) ns /\ pco_legal ns w` by fs[pco_legal_def] >>
  `MEM (pcr_eval small [h] x) xs` by metis_tac[pcr_members] >>
  `pcr_eval large [h] (embed x) = embed (pcr_eval small [h] x)` by metis_tac[pcsg_lift_def] >>
  fs[pcr_eval_def,pco_word_def]
QED

Theorem pcsg_embedded_carry:
  pcr_chart xs ns old /\ pcr_chart ys ms fresh /\
  pcsg_lift xs ns old grownOld i /\ pcsg_lift ys ms fresh grownFresh j /\
  (!d. MEM d ys ==> MEM (f d) xs /\ grownF (j d) = i (f d)) /\
  pco_legal ns u /\ pco_legal ms v /\ MEM y ys ==>
  pcr_carry grownOld grownFresh grownF u v (j y) = i (pcr_carry old fresh f u v y)
Proof
  strip_tac >>
  `pco_legal ms (pcs_inverse v) /\ MEM (pcr_eval fresh (pcs_inverse v) y) ys`
    by metis_tac[pcs_inverse_legal,pcr_members] >>
  simp[pcr_carry_def] >> metis_tac[pcsg_lift_word]
QED

Theorem pcsg_restricted_reads:
  pcr_chart xs ns small /\ pcsg_lift xs ns small large embed /\
  (!x. MEM x xs ==> newRead (embed x) = read x) /\ MEM x xs /\ MEM y xs ==>
  (pcsb_indist ns large newRead (embed x) (embed y) <=> pcsb_indist ns small read x y)
Proof
  strip_tac >> simp[pcsb_indist_def] >> metis_tac[pcsg_lift_word,pcr_members]
QED

(* Under invertible old legs the open-observation quotient moves by
   permutations, even when an individual comparison is many-to-one. *)
Theorem pcsg_word_reflects:
  pcr_chart xs ns old /\ pco_legal ns u /\ MEM a xs /\ MEM b xs ==>
  (pcsb_indist ns old read (pcr_eval old u a) (pcr_eval old u b) <=>
   pcsb_indist ns old read a b)
Proof
  strip_tac >> reverse eq_tac >- metis_tac[pcsk_action_cong] >>
  strip_tac >>
  `pcsb_indist ns old read
    (pcr_eval old (pcs_inverse u) (pcr_eval old u a))
    (pcr_eval old (pcs_inverse u) (pcr_eval old u b))`
      by metis_tac[pcsk_action_cong,pcs_inverse_legal] >>
  metis_tac[pcr_cancel]
QED

(* A candidate world chooses one complete physical comparison. A gate
   may couple arbitrary rows and observations before supplying this list.
   At a receiving site the query owes a guard exactly at its inverse-image
   row; previous archived sites and new ones use the same lookup. *)
Definition pcsg_gate_def:
  pcsg_gate xs ns old read fresh worlds image v y =
    pcsk_classify
      (λworld. pcsk_rep xs ns old read (image world (pcr_eval fresh (pcs_inverse v) y))) worlds
End

Definition pcsg_disagrees_def:
  pcsg_disagrees ns old read fresh worlds image u v y <=>
    ?a b w. MEM a worlds /\ MEM b worlds /\ pco_legal ns w /\
      read (pcr_eval old w (pcr_carry old fresh (image a) u v y)) <>
      read (pcr_eval old w (pcr_carry old fresh (image b) u v y))
End

Triviality pcsg_distinguishes:
  pcr_chart xs ns old /\ pco_legal ns u /\ MEM a xs /\ MEM b xs ==>
  ((pcsk_rep xs ns old read a <> pcsk_rep xs ns old read b) <=>
   ?w. pco_legal ns w /\ read (pcr_eval old w (pcr_eval old u a)) <>
                         read (pcr_eval old w (pcr_eval old u b)))
Proof
  strip_tac >> simp[pcsk_rep_exact] >>
  `pcsb_indist ns old read a b <=>
    pcsb_indist ns old read (pcr_eval old u a) (pcr_eval old u b)`
    by metis_tac[pcsg_word_reflects] >>
  pop_assum (fn th => once_rewrite_tac[th]) >>
  pure_rewrite_tac[pcsb_indist_def] >> metis_tac[]
QED

Theorem pcsg_obligation_exact:
  pcr_chart xs ns old /\ pco_legal ns u /\
  (!a. MEM a worlds ==> MEM (image a (pcr_eval fresh (pcs_inverse v) y)) xs) ==>
  ((?a b. pcsg_gate xs ns old read fresh worlds image v y = PCSKAsk a b) <=>
   pcsg_disagrees ns old read fresh worlds image u v y)
Proof
  strip_tac >> simp[pcsg_gate_def,pcsk_ask_exists,pcsg_disagrees_def,pcr_carry_def] >>
  metis_tac[pcsg_distinguishes]
QED

Theorem pcsg_ready_value:
  pcr_chart xs ns old /\ pco_legal ns u /\ MEM a worlds /\
  (!a. MEM a worlds ==> MEM (image a (pcr_eval fresh (pcs_inverse v) y)) xs) /\
  pcsg_gate xs ns old read fresh worlds image v y = PCSKReady paid ==>
  pcsk_rep xs ns old read (pcr_eval old u paid) =
    pcsk_rep xs ns old read (pcr_carry old fresh (image a) u v y)
Proof simp[pcsg_gate_def,pcsk_ready,pcr_carry_def] >> metis_tac[pcsk_rep_update]
QED

Definition pcsg_frontier_def:
  pcsg_frontier xs ns old read fresh worlds image v queries =
    FILTER (λy. case pcsg_gate xs ns old read fresh worlds image v y of
                  PCSKAsk a b => T | _ => F) queries
End

Theorem pcsg_unpaid_sites:
  pcr_chart xs ns old /\ pco_legal ns u /\
  (!a y. MEM a worlds /\ MEM y queries ==>
    MEM (image a (pcr_eval fresh (pcs_inverse v) y)) xs) ==>
  (MEM y (pcsg_frontier xs ns old read fresh worlds image v queries) <=>
   MEM y queries /\ pcsg_disagrees ns old read fresh worlds image u v y)
Proof
  strip_tac >> simp[pcsg_frontier_def,MEM_FILTER] >> Cases_on `MEM y queries` >> simp[] >>
  `(?a b. pcsg_gate xs ns old read fresh worlds image v y = PCSKAsk a b) <=>
   pcsg_disagrees ns old read fresh worlds image u v y`
     by (irule pcsg_obligation_exact >> metis_tac[]) >>
  Cases_on `pcsg_gate xs ns old read fresh worlds image v y` >> fs[]
QED
