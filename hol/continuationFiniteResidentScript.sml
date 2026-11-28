Theory continuationFiniteResident
Ancestors continuationFiniteFusion continuationShortestProbe continuationHistoryProbe
  conversionSpineEquivalence conversionSpineFusion conversionSpine
  dependentFrame residentCalculus conversionSpineReplay list option pair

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

(* The log below is produced by the ordinary archive recorder. It can grow
   on every retry. The resident's live cut and subsequent command read only
   the control reconstructed at the end of the recorded interaction. *)
Definition cfr_log_def:
  cfr_log body inputs =
    dsa_record (λn s i. (FST (cfr_step body s i), THE (SND (cfr_step body s i))))
               0 (DSPAt (cfr_origin NONE)) inputs
End

Theorem cfr_log_append:
  cfr_log b (past ++ [i]) =
    let (log,s) = cfr_log b past;
        (event,next) = cfr_step b s i in
      (log ++ [(i,event)], THE next)
Proof
  pure_rewrite_tac[cfr_log_def] >> once_rewrite_tac[dsa_record_append] >>
  rewrite_tac[GSYM cfr_log_def] >> Cases_on `cfr_log b past` >>
  Cases_on `cfr_step b r i` >> simp[dsa_record_def]
QED

Theorem cfr_archived_inputs:
  MAP FST (FST (cfr_log b inputs)) = inputs
Proof simp[cfr_log_def,dsa_record_commands]
QED

Theorem cfr_log_replay:
  cfr_log b inputs = (tape,s) ==>
  dsa_run (λn s i. (FST (cfr_step b s i), THE (SND (cfr_step b s i))))
          0 (DSPAt (cfr_origin NONE)) tape = (tape,s,NONE)
Proof
  strip_tac >> simp[dsa_success,GSYM cfr_log_def] >>
  `MAP FST tape = inputs` by metis_tac[cfr_archived_inputs,FST] >> simp[]
QED

Theorem cfr_log_length:
  LENGTH (FST (cfr_log b inputs)) = LENGTH inputs
Proof
  metis_tac[cfr_archived_inputs,LENGTH_MAP]
QED

Definition cfr_decode_def:
  cfr_decode b past = SND (cfr_log b past)
End

Definition cfr_history_cut_def:
  cfr_history_cut b past = dse_cut [] F (cfr_decode b past)
End

Definition cfr_history_step_def:
  cfr_history_step b past i = (FST (cfr_step b (cfr_decode b past) i), SOME (past ++ [i]))
End

Triviality cfr_next:
  SND (cfr_step b (cfr_decode b past) i) = SOME (cfr_decode b (past ++ [i]))
Proof
  simp[cfr_decode_def,cfr_log_append] >> Cases_on `cfr_log b past` >>
  simp[cfr_step_def,dse_feed_def]
QED

Theorem cfr_history_trace:
  !inputs past. csf_trace (cfr_history_cut b) (cfr_history_step b) past inputs =
    csf_trace (dse_cut [] F) (cfr_step b) (cfr_decode b past) inputs
Proof
  Induct >> simp[csf_trace_def,cfr_history_cut_def,cfr_history_step_def,cfr_next]
QED

Theorem cfr_history_presentation:
  csp_agree alpha (cfr_history_cut b) (cfr_history_step b) past
                  (dse_cut [] F) (cfr_step b) (cfr_decode b past)
Proof simp[csp_agree_def,cfr_history_trace]
QED

(* The finite decision procedure also classifies the unbounded journal
   implementations. Its projection preserves all visible cuts, all words
   returned by a successful conversion, and every refusal. *)
Theorem cfr_history_decision:
  (cfr_query a b = SOME NONE) <=>
  csp_agree [F;T] (cfr_history_cut a) (cfr_history_step a) []
                  (cfr_history_cut b) (cfr_history_step b) []
Proof
  `cff_closed [F;T] (cfr_step a) (cfr_step b) (cfr_pairs a b)` by
    metis_tac[cfr_closed,cff_accept_exact] >>
  `MEM (DSPAt (cfr_origin NONE),DSPAt (cfr_origin NONE)) (cfr_pairs a b)`
    by simp[cfr_pairs_def] >>
  `!v. csp_agree [F;T] (cfr_history_cut v) (cfr_history_step v) []
                       (dse_cut [] F) (cfr_step v) (DSPAt (cfr_origin NONE))` by
    (gen_tac >> mp_tac (Q.INST [`b` |-> `v`,`past` |-> `[]`,`alpha` |-> `[F;T]`]
       cfr_history_presentation) >> simp[cfr_decode_def,cfr_log_def,dsa_record_def]) >>
  simp[cfr_query_def,cff_probe_equal] >> fs[csp_agree_def] >> metis_tac[]
QED

Theorem cfr_history_shortest:
  ~csp_agree [F;T] (cfr_history_cut a) (cfr_history_step a) []
                   (cfr_history_cut b) (cfr_history_step b) [] ==>
  ?p. cfr_query a b = SOME (SOME p) /\
      csf_trace (cfr_history_cut a) (cfr_history_step a) [] p <>
        csf_trace (cfr_history_cut b) (cfr_history_step b) [] p /\
      !q. LENGTH q < LENGTH p ==>
        csf_trace (cfr_history_cut a) (cfr_history_step a) [] q =
        csf_trace (cfr_history_cut b) (cfr_history_step b) [] q
Proof
  simp[csp_agree_def,cfr_history_trace,cfr_decode_def,cfr_log_def,dsa_record_def,
       cfr_query_def] >> strip_tac >>
  `cff_closed [F;T] (cfr_step a) (cfr_step b) (cfr_pairs a b)`
    by metis_tac[cfr_closed,cff_accept_exact] >>
  `MEM (DSPAt (cfr_origin NONE),DSPAt (cfr_origin NONE)) (cfr_pairs a b)`
    by simp[cfr_pairs_def] >>
  `!w:bool list. EVERY (λi. MEM i [F;T]) w` by (Induct >> simp[] >> Cases_on `h` >> simp[]) >>
  `~csp_agree [F;T] (dse_cut [] F) (cfr_step a) (DSPAt (cfr_origin NONE))
                    (dse_cut [] F) (cfr_step b) (DSPAt (cfr_origin NONE))`
    by (simp[csp_agree_def] >> metis_tac[]) >>
  drule_all cff_probe_shortest >> simp[]
QED
