Theory presentedClockRelationExample
Ancestors presentedClockStreamRelators presentedClockStreamProduct
          presentedClockStreaming presentedClockObservation residentChecker
          residentCalculus list pair arithmetic

(* Two signed generators act by involutions on three public origins. The
   resident's initial comparison is the first generator, rather than the
   identity. Both physical charts use exactly these same generators. *)
Definition pre_swap_def:
  pre_swap (a:num) b x = if x = a then b else if x = b then a else x
End

Definition pre_leg_def:
  pre_leg g = if g = 17n then pre_swap 0 1 else pre_swap 1 2
End

Definition pre_chart_def:
  pre_chart = (pre_leg,pre_leg)
End

Definition pre_after_def:
  pre_after w = pcr_carry pre_chart pre_chart (pre_leg 17) w w
End

Theorem pre_chart_valid:
  pcr_chart [0;1;2] [17;23] pre_chart
Proof
  simp[pcr_chart_def,pre_chart_def,pco_wf_def] >> rpt strip_tac >> gvs[] >> EVAL_TAC
QED

Theorem pre_local_relation:
  pcr_equal [0;1;2] (pre_after [(T,17)]) (pre_after []) /\
  MAP (pre_after []) [0;1;2] = [1;0;2]
Proof EVAL_TAC
QED

(* The proposed rewrite 17 = [] is a valid local operation at the first
   cut. Move by 23, and it changes which resident proof address can pay. *)
Theorem pre_prefix_breaks_relation:
  let w = [(T,23)]; a = [(T,17)]; fs = [(7,9,2)] in
    pco_legal [17;23] w /\ pco_legal [17;23] a /\
    MAP (pre_after w) [0;1;2] = [2;1;0] /\
    MAP (pre_after (w ++ a)) [0;1;2] = [0;2;1] /\
    ~pcr_equal [0;1;2] (pre_after (w ++ a)) (pre_after w) /\
    rc_decide fs [] (RKnown 7 9 (pre_after w 0)) (RGround (RLit 7) (RLit 9)) /\
    ~rc_decide fs [] (RKnown 7 9 (pre_after (w ++ a) 0)) (RGround (RLit 7) (RLit 9))
Proof EVAL_TAC
QED

(* The least-closure guard rejects that same rewrite as a persistent law.
   The one-move witness avoids reducing the entire finite closure. *)
Theorem pre_persistent_guard_fails:
  ~psr_guard [0;1;2] [0;1;2] [17;23] pre_chart pre_chart (pre_leg 17) [(T,17)] []
Proof
  `psr_maps [0;1;2] [0;1;2] (pre_leg 17)`
    by (simp[psr_maps_def] >> rpt strip_tac >> gvs[] >> EVAL_TAC) >>
  `pco_legal [17;23] [(T,17)] /\ pco_legal [17;23] []` by EVAL_TAC >>
  simp[pre_chart_valid,psr_guard_refuted] >> qexistsl_tac [`[(T,23)]`,`0`] >> EVAL_TAC
QED
