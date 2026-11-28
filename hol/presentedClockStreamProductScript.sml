Theory presentedClockStreamProduct
Ancestors presentedClockStreaming presentedClockObservationSquares
          presentedClockObservation list pair pred_set arithmetic

(* Product points are ordered (receiver,source). A full readback table
   is represented by the characteristic predicate of its graph. *)
Definition psr_roster_def:
  psr_roster [] ss = [] /\
  psr_roster (d::ds) ss = MAP (λs. (d,s)) ss ++ psr_roster ds ss
End
Theorem psr_roster_member[simp]:
  !ds. MEM (d,s) (psr_roster ds ss) <=> MEM d ds /\ MEM s ss
Proof Induct >> simp[psr_roster_def,MEM_MAP] >> metis_tac[]
QED
Theorem psr_roster_length[simp]:
  !ds. LENGTH (psr_roster ds ss) = LENGTH ds * LENGTH ss
Proof Induct >> simp[psr_roster_def,MULT_CLAUSES]
QED

Definition psr_lift_def:
  psr_lift a b g (d,s) = (a g d,b g s)
End
Definition psr_chart_def:
  psr_chart old fresh =
    (psr_lift (FST fresh) (FST old),psr_lift (SND fresh) (SND old))
End
Definition psr_graph_def:
  psr_graph f (d,s) <=> (s = f d)
End
Definition psr_maps_def:
  psr_maps ds ss f <=> !d. MEM d ds ==> MEM (f d) ss
End

Theorem psr_eval:
  !w d s. pcr_eval (psr_chart old fresh) w (d,s) =
    (pcr_eval fresh w d,pcr_eval old w s)
Proof
  Induct >- simp[pcr_eval_def,pco_word_def] >>
  rpt gen_tac >> PairCases_on `h` >> Cases_on `h0` >>
  fs[pcr_eval_def,pco_word_def,pco_letter_def,psr_lift_def,psr_chart_def]
QED

Theorem psr_wf:
  pcr_chart ds ns fresh /\ pcr_chart ss ns old ==>
  pcr_chart (psr_roster ds ss) ns (psr_chart old fresh)
Proof
  simp[pcr_chart_def,pco_wf_def,psr_chart_def,FORALL_PROD,psr_lift_def] >>
  metis_tac[]
QED

Theorem psr_maps_carry:
  pcr_chart ds ns fresh /\ pcr_chart ss os old /\ psr_maps ds ss f /\
  pco_legal os u /\ pco_legal ns v ==>
  psr_maps ds ss (pcr_carry old fresh f u v)
Proof
  simp[psr_maps_def,pcr_carry_def] >> metis_tac[pcr_members,pcs_inverse_legal]
QED

Theorem psr_graph_equal:
  psr_maps ds ss f /\ psr_maps ds ss h ==>
  (pcr_equal ds f h <=>
   !z. MEM z (psr_roster ds ss) ==> (psr_graph f z = psr_graph h z))
Proof
  simp[psr_maps_def,pcr_equal_def,EVERY_MEM,FORALL_PROD,psr_graph_def] >>
  metis_tac[]
QED

(* A physical graph transports contravariantly in its arguments. Both
   inverse moves run at the same product point on the right. *)
Theorem psr_graph_pull:
  pcr_chart ds ns fresh /\ pcr_chart ss ns old /\ psr_maps ds ss f /\
  pco_legal ns w /\ MEM z (psr_roster ds ss) ==>
  (psr_graph (pcr_carry old fresh f w w) z =
   psr_graph f (pcr_eval (psr_chart old fresh) (pcs_inverse w) z))
Proof
  PairCases_on `z` >> simp[psr_graph_def,psr_eval,pcr_carry_def,psr_maps_def] >>
  strip_tac >>
  `MEM (f (pcr_eval fresh (pcs_inverse w) z0)) ss`
    by metis_tac[pcr_members,pcs_inverse_legal] >>
  metis_tac[pcr_cancel]
QED

Theorem psr_open_defn:
  pcr_chart ds ns fresh /\ pcr_chart ss ns old /\ psr_maps ds ss f /\
  pco_legal ns u /\ pco_legal ns v /\ pco_legal ns w ==>
  (pcr_equal ds (pcr_carry old fresh f (w ++ u) (w ++ u))
                (pcr_carry old fresh f (w ++ v) (w ++ v)) <=>
   !z. MEM z (psr_roster ds ss) ==>
     (psr_graph f (pcr_eval (psr_chart old fresh) (pcs_inverse w)
                      (pcr_eval (psr_chart old fresh) (pcs_inverse u) z)) =
      psr_graph f (pcr_eval (psr_chart old fresh) (pcs_inverse w)
                      (pcr_eval (psr_chart old fresh) (pcs_inverse v) z))))
Proof
  strip_tac >>
  `pco_legal ns (w ++ u) /\ pco_legal ns (w ++ v)` by fs[pco_legal_def] >>
  `psr_maps ds ss (pcr_carry old fresh f (w ++ u) (w ++ u)) /\
    psr_maps ds ss (pcr_carry old fresh f (w ++ v) (w ++ v))` by metis_tac[psr_maps_carry] >>
  irule EQ_TRANS >>
  qexists_tac `!z. MEM z (psr_roster ds ss) ==>
    (psr_graph (pcr_carry old fresh f (w ++ u) (w ++ u)) z =
     psr_graph (pcr_carry old fresh f (w ++ v) (w ++ v)) z)` >>
  conj_tac >- (irule psr_graph_equal >> asm_rewrite_tac[]) >>
  eq_tac >> strip_tac >> gen_tac >> strip_tac >>
  qpat_x_assum `!z. MEM z _ ==> _` (qspec_then `z` mp_tac) >>
  `psr_graph (pcr_carry old fresh f (w ++ u) (w ++ u)) z =
   psr_graph f (pcr_eval (psr_chart old fresh) (pcs_inverse (w ++ u)) z)`
    by (irule psr_graph_pull >> metis_tac[]) >>
  `psr_graph (pcr_carry old fresh f (w ++ v) (w ++ v)) z =
   psr_graph f (pcr_eval (psr_chart old fresh) (pcs_inverse (w ++ v)) z)`
    by (irule psr_graph_pull >> metis_tac[]) >>
  asm_simp_tac bool_ss [pcs_inverse_append,pcr_eval_def,pco_word_append]
QED
