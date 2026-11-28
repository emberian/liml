Theory dependentCoordinateAdmission
Ancestors
  dependentCoordinate dependentCoordinateFiber dependentCoordinateAuthority
  dependentFrameReissue dependentFrameDemand dependentFrameStatus dependentFrameKey
  dependentFrame dependentFrameRunLaws dependentFrameHandoff dependentFramePredecessor
  dependentFrameSpecialization requestGrowthReceipt requestTicketMoveLaws
  requestTicketComposition requestTicketAction requestTransport residentCalculus
  residentChecker residentConvertedTyping list alist pred_set

(* What the old closure learns when the modern coordinate determines its
   input. The result type may depend on both tickets and the actual clock. *)
Definition dca_callback_def:
  dca_callback fs (mode:num) i old ds vs start pre post l w original B
               k src dst c w0 w1 a0 a1 v <=>
    ?word body.
      ALOOKUP (if mode = 1 then old else ds) i = SOME (word,body) /\
      k = rc_eval (rq_env vs) l /\ src = rq_port start pre /\
      dst = rq_port start (pre ++ (post ++ word)) /\
      c = rq_clock_code (pre ++ (post ++ word)) /\
      w0 = w /\ w1 = rq_ticket_move (post ++ word) w /\
      a0 = rq_ticket_move (post ++ word) original /\ a1 = original /\
      cv_decide fs (rq_context l vs) body B /\
      v = rc_eval (rq_env (a0::w0::c::src::vs)) body /\
      rc_sem_type (rc_admits fs) (rq_env (a0::w0::c::src::vs)) B v /\
      MEM (src,k,w0) fs /\ MEM (2+src,k,a0) fs /\
      MEM (dst,k,w1) fs /\ MEM (2+dst,k,a1) fs
End

Triviality dca_return_callback:
  (mode = 1 \/ mode = 2) /\
  df_run 3 n tape mode i old fresh ds ss fs vs start pre post l r w original B =
    [1;k;src;dst;c;w0;w1;a0;a1;v] ==>
  dca_callback fs mode i old ds vs start pre post l w original B
    k src dst c w0 w1 a0 a1 v
Proof
  disch_then (CONJUNCTS_THEN2 assume_tac assume_tac) >>
  `rg_run mode i old fresh ds ss fs vs start pre post l r w original B =
     [1;k;src;dst;c;w0;w1;a0;a1;v]`
    by metis_tac[SIMP_RULE (srw_ss()) [] (Q.INST [`ph` |-> `3`] df_run_selected_receipt)] >>
  drule_all rg_selected_receipt >> strip_tac >> rewrite_tac[dca_callback_def] >>
  qexistsl_tac [`clock`,`body`] >>
  drule rq_move_typed_receipt >> drule rq_move_admits_both_pairs >>
  simp[rq_move_success] >> fs[rq_move_success]
QED

Triviality dca_return_residual:
  (mode = 1 \/ mode = 2) /\
  df_run 3 n tape mode i old fresh ds ss fs vs start pre post l r w original B =
    [1;k;src;dst;c;w0;w1;a0;a1;v] ==>
  ?word body. ALOOKUP (if mode = 1 then old else ds) i = SOME (word,body) /\
    let sub = df_clock_sub vs src k w0 a0 in
    cv_decide fs [RNat] (rc_sub sub body) (rc_tsub sub B) /\
    rc_eval (rq_env [c]) (rc_sub sub body) = v /\
    !e. rc_eval e (rc_sub sub body) =
          rq_callback_back (post ++ word) (rq_open_callback vs src body) w1 a1 (e 0) /\
        rc_sem_type (rc_admits fs) e (rc_tsub sub B) (rc_eval e (rc_sub sub body))
Proof
  disch_then (CONJUNCTS_THEN2 assume_tac assume_tac) >>
  `rg_run mode i old fresh ds ss fs vs start pre post l r w original B =
     [1;k;src;dst;c;w0;w1;a0;a1;v]`
    by metis_tac[SIMP_RULE (srw_ss()) [] (Q.INST [`ph` |-> `3`] df_run_selected_receipt)] >>
  drule_all rg_selected_receipt >> strip_tac >>
  qexistsl_tac [`clock`,`body`] >> simp[] >> metis_tac[df_checked_clock_residual]
QED

Triviality dca_prepare_mode:
  df_prepare 3 n tape mode i old fresh ds ss vs start pre post l r w B = [1] ==>
  mode = 1 \/ mode = 2
Proof
  Cases_on `mode = 0` >> Cases_on `2 < mode` >>
  simp[df_prepare_def,LET_THM] >> decide_tac
QED

Triviality dca_answer_exact:
  (dc_answer img channels hist obs fs n tape mode i old fresh ds ss vs start pre post l r w B survivors =
    1::k::words) <=>
  ?x. survivors = [x] /\
      df_missing fs (dc_observation_facts img obs ++
        df_required 3 mode i old fresh ds ss vs start pre post l r w x B) = [] /\
      df_run 3 n tape mode i old fresh ds ss fs vs start pre post l r w x B = 1::k::words
Proof
  Cases_on `survivors`
  >- (simp[dc_answer_def,LET_THM,df_facts_report_def] >> rw[]) >>
  Cases_on `t` >> simp[dc_answer_def,dc_ambiguous_def,LET_THM,df_facts_report_def,NULL_EQ] >>
  rw[]
QED

Theorem dca_receipt_exact:
  (dc_serve 1 img ns domain channels hist obs fs n tape mode i old fresh ds ss vs start pre post l r w B =
    1::k::words) <=>
  channels <> [] /\ dc_chart_ok domain channels obs /\
  df_prepare 3 n tape mode i old fresh ds ss vs start pre post l r w B = [1] /\
  ?x. dc_candidates (dc_context n tape mode i vs hist) domain channels obs = [x] /\
      df_missing fs (dc_observation_facts img obs ++
        df_required 3 mode i old fresh ds ss vs start pre post l r w x B) = [] /\
      df_run 3 n tape mode i old fresh ds ss fs vs start pre post l r w x B = 1::k::words
Proof
  simp[dc_serve_def,dc_chart_ok_def,NULL_EQ,LET_THM] >> rw[] >> gvs[] >> MATCH_ACCEPT_TAC dca_answer_exact
QED

Triviality dca_observed_live:
  df_missing fs (dc_observation_facts img obs ++ oldFacts) = [] ==>
  !ch y. MEM (ch,y) obs ==> MEM (4+ch,dc_image_key img,y) fs
Proof
  rpt strip_tac >>
  `MEM (4+ch,dc_image_key img,y) (dc_observation_facts img obs)`
    by (rewrite_tac[dc_observation_exact] >> qexists_tac `ch` >> simp[]) >>
  gvs[df_missing_empty,SUBSET_DEF] >> metis_tac[]
QED

Triviality dca_received_identity:
  dca_callback fs mode i old ds vs start pre post l w original B
    k src dst c w0 w1 a0 a1 v ==> a1 = original
Proof simp[dca_callback_def] >> metis_tac[]
QED

(* The value sent to the saved callback is the original candidate whose
   observations matched, even when none of the observed values equals it.
   Every recorded observation names this particular image at the live cut. *)
Theorem dca_receipt_sound:
  dc_serve 1 img ns domain channels hist obs fs n tape mode i old fresh ds ss vs start pre post l r w B =
    [1;k;src;dst;c;w0;w1;a0;a1;v] ==>
  dc_candidates (dc_context n tape mode i vs hist) domain channels obs = [a1] /\
  (!ch y. MEM (ch,y) obs ==> MEM (4+ch,dc_image_key img,y) fs) /\
  DROP n tape = [k;src;dst;c;w0;w1] /\
  df_run 3 n tape mode i old fresh ds ss fs vs start pre post l r w a1 B =
    [1;k;src;dst;c;w0;w1;a0;a1;v] /\
  dca_callback fs mode i old ds vs start pre post l w a1 B k src dst c w0 w1 a0 a1 v
Proof
  disch_then (strip_assume_tac o MATCH_MP (iffLR dca_receipt_exact)) >>
  first_assum (assume_tac o MATCH_MP dca_prepare_mode) >>
  first_assum (assume_tac o MATCH_MP dca_observed_live) >>
  first_assum (assume_tac o MATCH_MP df_return_offer) >>
  drule_all dca_return_callback >> disch_tac >>
  first_assum (assume_tac o MATCH_MP dca_received_identity) >> gvs[]
QED

Theorem dca_ground_result:
  dc_serve 1 img ns domain channels hist obs fs n tape mode i old fresh ds ss vs start pre post l r w
      (RGround root stmt) = [1;k;src;dst;c;w0;w1;a0;a1;v] ==>
  let env = rq_env (a0::w0::c::src::vs) in
  MEM (rc_eval env root,rc_eval env stmt,v) fs
Proof
  disch_then (strip_assume_tac o MATCH_MP dca_receipt_sound) >>
  fs[dca_callback_def,rc_sem_type_def,rc_admits_def,LET_THM]
QED

(* A fresh coordinate cannot turn the wrong archived offer into a resumption
   of the saved closure. This does not depend on the choice of receiver. *)
Theorem dca_changed_offer:
  df_run 2 n prefix mode i old fresh ds ss issued vs start pre post l r w placeholder B = 7::offer /\
  message <> offer ==>
  dc_serve 1 img ns domain channels hist obs fs n (prefix ++ message) mode i old fresh ds ss
     vs start pre post l r w B <> 1::k::words
Proof
  simp[dca_receipt_exact] >> metis_tac[df_altered_offer_rejected,NOT_CONS_NIL,numLib.DECIDE ``0n <> 1``,CONS_11]
QED

(* Recover the original send at a third cut. Its evidence footprint can be
   smaller than the returner's because the send consumes neither the reply
   nor its modern observations. *)
Theorem dca_reissue:
  dc_serve 1 img ns domain channels hist obs fs n tape mode i old fresh ds ss vs start pre post l r w B =
    [1;k;src;dst;c;w0;w1;a0;a1;v] ==>
  (df_run 2 n (TAKE n tape) mode i old fresh ds ss (batch ++ gs) vs start pre post l r w placeholder B =
     7::[k;src;dst;c;w0;w1] <=>
   set (df_missing gs (df_required 2 mode i old fresh ds ss vs start pre post l r w placeholder B))
     SUBSET set batch)
Proof
  disch_then (strip_assume_tac o MATCH_MP dca_receipt_sound) >>
  drule df_return_reissue_donation >> simp[]
QED

(* After the chart changes, the receiver can still quote the old callback
   with the actual tickets fixed and one free clock. It computes the receipt
   at its real clock and remains typed at every counterfactual clock. *)
Theorem dca_clock_residual:
  dc_serve 1 img ns domain channels hist obs fs n tape mode i old fresh ds ss vs start pre post l r w B =
    [1;k;src;dst;c;w0;w1;a0;a1;v] ==>
  ?word body. ALOOKUP (if mode = 1 then old else ds) i = SOME (word,body) /\
    let sub = df_clock_sub vs src k w0 a0 in
    cv_decide fs [RNat] (rc_sub sub body) (rc_tsub sub B) /\
    rc_eval (rq_env [c]) (rc_sub sub body) = v /\
    !e. rc_eval e (rc_sub sub body) =
          rq_callback_back (post ++ word) (rq_open_callback vs src body) w1 a1 (e 0) /\
        rc_sem_type (rc_admits fs) e (rc_tsub sub B) (rc_eval e (rc_sub sub body))
Proof
  disch_then (fn th =>
    (strip_assume_tac (MATCH_MP dca_receipt_sound th) >>
     strip_assume_tac (MATCH_MP (iffLR dca_receipt_exact) th))) >>
  irule dca_return_residual >> metis_tac[dca_prepare_mode]
QED

Theorem dca_whole_tape:
  dc_serve 1 img ns domain channels hist obs fs n tape mode i old fresh ds ss vs start pre post l r w B =
    [1;k;src;dst;c;w0;w1;a0;a1;v] ==>
  tape = df_prefix n l ++ [k;src;dst;c;w0;w1] /\
  tape = df_prefix n r ++ [k;src;dst;c;w0;w1]
Proof
  disch_then (fn th =>
    (strip_assume_tac (MATCH_MP dca_receipt_sound th) >>
     strip_assume_tac (MATCH_MP (iffLR dca_receipt_exact) th))) >>
  `df_cut n (TAKE n tape) vs l r` by
    metis_tac[SIMP_RULE (srw_ss()) [LET_THM] (Q.INST [`ph` |-> `3`] df_prepare_ready_parts)] >>
  fs[df_cut_def] >> metis_tac[TAKE_DROP]
QED
