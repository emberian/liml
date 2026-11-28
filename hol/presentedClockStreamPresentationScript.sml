Theory presentedClockStreamPresentation
Ancestors presentedClockStreamRelators presentedClockStreamProduct presentedClockStreaming
          presentedClockObservation presentedClockObservationSquares relation list pair

(* Transport the whole archived comparison along one public word. *)
Definition psd_image_def:
  psd_image old fresh f w = pcr_carry old fresh f w w
End
Theorem psd_image_append:
  psd_image old fresh f (u ++ v) = psd_image old fresh (psd_image old fresh f u) v
Proof simp[psd_image_def,pcr_append]
QED

Theorem psd_suffix:
  pcr_chart ds ns fresh /\ pco_legal ns r /\ pcr_equal ds f h ==>
  pcr_equal ds (psd_image old fresh f r) (psd_image old fresh h r)
Proof
  simp[psd_image_def,pcr_equal_def,EVERY_MEM,pcr_carry_def] >>
  metis_tac[pcr_members,pcs_inverse_legal]
QED

Triviality psd_loop_identity:
  pcr_chart ds ns chart /\ pco_legal ns w /\ MEM x ds ==>
  pcr_eval chart (w ++ pcs_inverse w) x = x
Proof simp[pcr_chart_def,pcr_eval_def,pco_word_append] >> metis_tac[pcs_cancel]
QED

Theorem psd_cancel:
  pcr_chart ds ns fresh /\ pcr_chart ss ns old /\ psr_maps ds ss f /\ pco_legal ns w ==>
  pcr_equal ds (psd_image old fresh f (w ++ pcs_inverse w)) f
Proof
  simp[psd_image_def,pcr_equal_def,EVERY_MEM,pcr_carry_def,pcs_inverse_append,pcs_inverse_inverse,
       psr_maps_def] >> metis_tac[psd_loop_identity]
QED

(* Signed histories are quotiented by the listed equations and free
   cancellation. A single edit may go in either direction, anywhere. *)
Definition psd_law_def:
  psd_law ns rels u v <=> MEM (u,v) rels \/
    ?w. pco_legal ns w /\ u = w ++ pcs_inverse w /\ v = []
End
Definition psd_step_def:
  psd_step ns rels x y <=>
   ?l r u v. pco_legal ns l /\ pco_legal ns r /\ psd_law ns rels u v /\
      ((x = (l ++ u) ++ r /\ y = (l ++ v) ++ r) \/
       (y = (l ++ u) ++ r /\ x = (l ++ v) ++ r))
End

Triviality psd_prefix:
  pcr_chart ds ns fresh /\ pcr_chart ss ns old /\ psr_maps ds ss f /\ pco_legal ns l /\
  EVERY (λ(u,v). pco_legal ns u /\ pco_legal ns v) rels /\
  EVERY (λ(u,v). psr_guard ds ss ns old fresh f u v) rels /\
  psd_law ns rels u v ==>
  pcr_equal ds (psd_image old fresh f (l ++ u)) (psd_image old fresh f (l ++ v))
Proof
  simp[EVERY_MEM,FORALL_PROD,psd_law_def] >> strip_tac
  >- (simp[psd_image_def] >> metis_tac[psr_guard_exact]) >>
  gvs[Excl "APPEND_ASSOC"] >>
  pure_once_rewrite_tac[psd_image_append] >>
  irule psd_cancel >> simp[] >>
  metis_tac[psr_maps_carry,psd_image_def]
QED

Triviality psd_refl:
  pcr_equal ds f f
Proof simp[pcr_equal_def]
QED
Triviality psd_sym:
  pcr_equal ds f h ==> pcr_equal ds h f
Proof simp[pcr_equal_def,EVERY_MEM] >> metis_tac[]
QED
Triviality psd_trans:
  pcr_equal ds f g /\ pcr_equal ds g h ==> pcr_equal ds f h
Proof simp[pcr_equal_def,EVERY_MEM] >> metis_tac[]
QED

Triviality psd_context:
  pcr_chart ds ns fresh /\ pcr_chart ss ns old /\ psr_maps ds ss f /\
  EVERY (λ(u,v). pco_legal ns u /\ pco_legal ns v) rels /\
  EVERY (λ(u,v). psr_guard ds ss ns old fresh f u v) rels /\
  psd_step ns rels x y ==>
  pcr_equal ds (psd_image old fresh f x) (psd_image old fresh f y)
Proof
  simp[psd_step_def] >> strip_tac >> gvs[Excl "APPEND_ASSOC"] >>
  pure_once_rewrite_tac[psd_image_append] >>
  irule psd_suffix >> metis_tac[psd_prefix,psd_sym]
QED

Theorem psd_edits_sound:
  pcr_chart ds ns fresh /\ pcr_chart ss ns old /\ psr_maps ds ss f /\
  EVERY (λ(u,v). pco_legal ns u /\ pco_legal ns v) rels /\
  EVERY (λ(u,v). psr_guard ds ss ns old fresh f u v) rels ==>
  !x y. RTC (psd_step ns rels) x y ==>
   pcr_equal ds (psd_image old fresh f x) (psd_image old fresh f y)
Proof
  strip_tac >>
  `!x y. psd_step ns rels x y ==>
     pcr_equal ds (psd_image old fresh f x) (psd_image old fresh f y)`
    by (rpt strip_tac >> irule psd_context >> metis_tac[]) >>
  ho_match_mp_tac RTC_INDUCT >> metis_tac[psd_refl,psd_trans]
QED

Triviality psd_use_at_prefix:
  pco_legal ns w /\ MEM (u,v) rels ==> psd_step ns rels (w ++ u) (w ++ v)
Proof
  strip_tac >> simp[psd_step_def] >>
  qexistsl_tac [`w`,`[]`,`u`,`v`] >> simp[pco_legal_def,psd_law_def] >>
  fs[pco_legal_def]
QED

Theorem psd_presentation_exact:
  pcr_chart ds ns fresh /\ pcr_chart ss ns old /\ psr_maps ds ss f /\
  EVERY (λ(u,v). pco_legal ns u /\ pco_legal ns v) rels ==>
  (EVERY (λ(u,v). psr_guard ds ss ns old fresh f u v) rels <=>
   !x y. RTC (psd_step ns rels) x y ==>
    pcr_equal ds (psd_image old fresh f x) (psd_image old fresh f y))
Proof
  strip_tac >> eq_tac >- metis_tac[psd_edits_sound] >>
  strip_tac >> simp[EVERY_MEM,FORALL_PROD] >> rpt strip_tac >>
  fs[EVERY_MEM,FORALL_PROD] >>
  metis_tac[psr_guard_exact,psd_image_def,psd_use_at_prefix,RTC_SINGLE]
QED
