Theory presentedClockStreaming
Ancestors presentedClockObservationSquares presentedClockObservation
          presentedClockPermutation observationJointDialogue list pair option arithmetic

(* A physical chart uses the existing chronological signed-word interpreter.
   A comparison maps an occurrence in the receiving chart to an occurrence
   whose old method can read it. Comparisons may duplicate or forget data. *)
Definition pcr_eval_def:
  pcr_eval chart word x = pco_word (FST chart) (SND chart) word x
End
Definition pcr_chart_def:
  pcr_chart points names chart <=> pco_wf points names (FST chart) (SND chart) []
End
Definition pcr_carry_def:
  pcr_carry old fresh f u v y =
    pcr_eval old u (f (pcr_eval fresh (pcs_inverse v) y))
End
Definition pcr_equal_def:
  pcr_equal points f g <=> EVERY (λx. f x = g x) points
End

Theorem pcr_members:
  pcr_chart xs ns chart /\ pco_legal ns w /\ MEM x xs ==> MEM (pcr_eval chart w x) xs
Proof simp[pcr_chart_def,pcr_eval_def] >> metis_tac[pco_word_member]
QED

Theorem pcr_cancel:
  pcr_chart xs ns chart /\ pco_legal ns w /\ MEM x xs ==>
  pcr_eval chart (pcs_inverse w) (pcr_eval chart w x) = x /\
  pcr_eval chart w (pcr_eval chart (pcs_inverse w) x) = x
Proof
  simp[pcr_chart_def,pcr_eval_def] >> strip_tac >>
  metis_tac[pcs_cancel,pcs_inverse_legal,pcs_inverse_inverse]
QED

Theorem pcr_receipt:
  pcr_chart ys ns fresh /\ pco_legal ns v /\ MEM y ys ==>
  pcr_carry old fresh f u v (pcr_eval fresh v y) = pcr_eval old u (f y)
Proof simp[pcr_carry_def] >> metis_tac[pcr_cancel]
QED

Theorem pcr_unique:
  pcr_chart ys ns fresh /\ pco_legal ns v ==>
  ((!y. MEM y ys ==> g (pcr_eval fresh v y) = pcr_eval old u (f y)) <=>
   pcr_equal ys g (pcr_carry old fresh f u v))
Proof
  simp[pcr_equal_def,EVERY_MEM] >> strip_tac >> eq_tac >> rpt strip_tac
  >- (simp[pcr_carry_def] >>
      `MEM (pcr_eval fresh (pcs_inverse v) x) ys` by
         metis_tac[pcr_members,pcs_inverse_legal] >>
      metis_tac[pcr_cancel]) >>
  metis_tac[pcr_receipt,pcr_members]
QED

(* This is ordered composition of changes to the comparison itself. The
   two old words and the two new words may all be different. *)
Theorem pcr_append:
  pcr_carry old fresh (pcr_carry old fresh f u v) s t =
  pcr_carry old fresh f (u ++ s) (v ++ t)
Proof simp[FUN_EQ_THM,pcr_carry_def,pcr_eval_def,pcs_inverse_append,pco_word_append]
QED

Theorem pcr_charts_compose:
  pcr_chart ys ns middle /\ pco_legal ns v /\
  MEM (g (pcr_eval fresh (pcs_inverse w) z)) ys ==>
  pcr_carry old middle f u v (pcr_carry middle fresh g v w z) =
  pcr_carry old fresh (f o g) u w z
Proof simp[pcr_carry_def] >> metis_tac[pcr_cancel]
QED

Triviality pcr_preimage:
  pcr_chart xs ns chart /\ pco_legal ns w /\ MEM x xs /\ MEM y xs ==>
  (pcr_eval chart w x = y <=> pcr_eval chart (pcs_inverse w) y = x)
Proof metis_tac[pcr_cancel]
QED

Triviality pcr_eval_append:
  pcr_eval chart (u ++ v) x = pcr_eval chart v (pcr_eval chart u x)
Proof simp[pcr_eval_def,pco_word_append]
QED

(* A declared equation has two physical interpretations. The *relative*
   old and receiving words, not each physical action alone, must intertwine
   on the image of the archived comparison. *)
Theorem pcr_relation_obligation:
  pcr_chart xs os old /\ pcr_chart ys ns fresh /\
  pco_legal os u /\ pco_legal os s /\ pco_legal ns v /\ pco_legal ns t /\
  (!y. MEM y ys ==> MEM (f y) xs) ==>
  (pcr_equal ys (pcr_carry old fresh f u v) (pcr_carry old fresh f s t) <=>
   !y. MEM y ys ==>
    pcr_eval old (u ++ pcs_inverse s) (f y) =
    f (pcr_eval fresh (v ++ pcs_inverse t) y))
Proof
  strip_tac >>
  `pcr_equal ys (pcr_carry old fresh f u v) (pcr_carry old fresh f s t) <=>
   pcr_equal ys (pcr_carry old fresh f s t) (pcr_carry old fresh f u v)`
    by (simp[pcr_equal_def,EVERY_MEM] >> metis_tac[]) >>
  pop_assum (fn th => once_rewrite_tac[th]) >>
  `pcr_equal ys (pcr_carry old fresh f s t) (pcr_carry old fresh f u v) <=>
   !y. MEM y ys ==> pcr_carry old fresh f s t (pcr_eval fresh v y) = pcr_eval old u (f y)`
    by metis_tac[pcr_unique] >>
  pop_assum (fn th => once_rewrite_tac[th]) >>
  simp[pcr_carry_def,pcr_eval_append] >>
  `!y. MEM y ys ==> MEM (pcr_eval old u (f y)) xs /\
     MEM (f (pcr_eval fresh (pcs_inverse t) (pcr_eval fresh v y))) xs`
     by metis_tac[pcr_members,pcs_inverse_legal] >>
  metis_tac[pcr_preimage]
QED

(* Compile a sequence of paired requests to two chronological scripts. *)
Definition pcr_source_def:
  pcr_source past = FLAT (MAP (λe. FST (FST e)) past)
End
Definition pcr_receiving_def:
  pcr_receiving past = FLAT (MAP (λe. SND (FST e)) past)
End
Definition pcr_state_def:
  pcr_state old fresh f past =
    FOLDL (λcomparison e. pcr_carry old fresh comparison (FST (FST e)) (SND (FST e))) f past
End

Theorem pcr_stream:
  !past f. pcr_state old fresh f past =
    pcr_carry old fresh f (pcr_source past) (pcr_receiving past)
Proof
  Induct >- simp[pcr_state_def,pcr_source_def,pcr_receiving_def,FUN_EQ_THM,
                 pcr_carry_def,pcs_inverse_def,pcr_eval_def,pco_word_def] >>
  simp[pcr_state_def] >> rpt gen_tac >>
  first_x_assum (qspec_then `pcr_carry old fresh f (FST (FST h)) (SND (FST h))` mp_tac) >>
  simp[pcr_state_def,pcr_source_def,pcr_receiving_def,pcr_append]
QED

Definition pcr_direct_def:
  pcr_direct old f start methods past (u,v) =
    methods past (u,v) (pcr_eval old (pcr_source past ++ u) (f start))
End
Definition pcr_regraded_def:
  pcr_regraded old fresh f start methods past (u,v) =
    methods past (u,v)
      (pcr_carry old fresh (pcr_state old fresh f past) u v
        (pcr_eval fresh (pcr_receiving past ++ v) start))
End

Theorem pcr_adaptive_reply:
  pcr_chart ys ns fresh /\ MEM start ys /\ pco_legal ns (pcr_receiving past ++ v) ==>
  pcr_regraded old fresh f start methods past (u,v) = pcr_direct old f start methods past (u,v)
Proof simp[pcr_direct_def,pcr_regraded_def,pcr_stream,pcr_append] >> metis_tac[pcr_receipt]
QED

Theorem pcr_all_clients:
  pcr_chart ys ns fresh /\ MEM start ys /\
  (!past u v. MEM (u,v) (menu past) ==> pco_legal ns v) ==>
  !asks past. pco_legal ns (pcr_receiving past) ==>
    ojd_play asks menu (pcr_regraded old fresh f start methods) finish past =
    ojd_play asks menu (pcr_direct old f start methods) finish past
Proof
  strip_tac >> Induct >- simp[ojd_play_def] >>
  rpt strip_tac >> simp[ojd_play_def] >> Cases_on `h past` >> simp[] >>
  PairCases_on `x` >> Cases_on `MEM (x0,x1) (menu past)` >> simp[] >>
  `pco_legal ns x1` by metis_tac[] >>
  `pco_legal ns (pcr_receiving past ++ x1)` by fs[pco_legal_def] >>
  `pcr_regraded old fresh f start methods past (x0,x1) =
   pcr_direct old f start methods past (x0,x1)` by metis_tac[pcr_adaptive_reply] >>
  simp[] >> AP_TERM_TAC >> first_x_assum irule >>
  fs[pcr_receiving_def,pco_legal_def,FLAT_APPEND]
QED
