Theory continuationFiniteResident
Ancestors continuationFiniteFusion continuationShortestProbe continuationHistoryProbe
  conversionSpineEquivalence conversionSpineFusion conversionSpine
  dependentFrame residentCalculus list option pair

(* This is the actual dependent conversion interpreter at a stable receiving
   database. False issues a conversion. True supplies its addressed reply.
   A repeated or out-of-phase input still returns the interpreter's verdict. *)
Definition cfr_origin_def:
  cfr_origin prior = <| ds_key := RLit 5; ds_clock := []; ds_warrant := 1; ds_prior := prior |>
End

Definition cfr_step_def:
  cfr_step body = dse_feed df_run [] F (λs i.
    ([(0,5,1);(2,5,2)], if i then DSPReturn (chp_edge 7 body) 2 else DSPIssue (chp_edge 7 body)))
End

Definition cfr_sent_def:
  cfr_sent body prior = DSPSent (cfr_origin prior) (chp_edge 7 body) [5;0;0;1;1;1]
End

Definition cfr_pairs_def:
  cfr_pairs a b =
    [(DSPAt (cfr_origin NONE),DSPAt (cfr_origin NONE));
     (cfr_sent a NONE,cfr_sent b NONE);
     (DSPAt (cfr_origin (SOME 2)),DSPAt (cfr_origin (SOME 2)));
     (cfr_sent a (SOME 2),cfr_sent b (SOME 2))]
End

Theorem cfr_closed:
  cff_accept [F;T] (cfr_step a) (cfr_step b) (cfr_pairs a b)
Proof EVAL_TAC
QED

Definition cfr_query_def:
  cfr_query a b =
    cff_probe [F;T] (dse_cut [] F) (cfr_step a) (DSPAt (cfr_origin NONE))
                   (dse_cut [] F) (cfr_step b) (DSPAt (cfr_origin NONE)) (cfr_pairs a b)
End

(* A mismatch in the callback's code is invisible at capture and issue. The
   first actual return exposes the different numeric result. A repeated
   comparison with the same implementation terminates with equality. *)
Theorem cfr_changed_callback:
  cfr_query 17 31 = SOME (SOME [F;T]) /\ cfr_query 17 17 = SOME NONE
Proof
  EVAL_TAC
QED
