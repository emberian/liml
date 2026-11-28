Theory dependentFrameAdmission
Ancestors
  requestGrowthReceipt requestTicketMoveLaws requestTicketComposition requestTicketAction
  requestTransportLaws residentConvertedTyping residentConversion requestTransportConversion
  dependentFrameExecution dependentFrameRunLaws dependentFrameHandoff dependentFrameRepair
  dependentFrameSpecialization requestMoveExecution vatWire calculusWire

(* A callback's result family uses the original telescope. In particular a
   returned ground proof may depend on both tickets and on the whole clock. *)
Definition df_callback_family_def:
  df_callback_family fs vs src B warrant reply clock value <=>
    rc_sem_type (rc_admits fs) (rq_env (reply::warrant::clock::src::vs)) B value
End

(* A checked open body forms a section of this family after any route.
   The caller may vary both incoming tickets and the observable clock.
   Their pulled-back pair must inhabit the original evidence telescope. *)
Theorem df_callback_section:
  cv_decide fs (rq_context l vs) body B /\
  rq_supported fs src (rc_eval (rq_env vs) l)
    (rq_ticket_move route w) (rq_ticket_move route a) ==>
  rq_callback_back route (df_callback_family fs vs src B) w a c
    (rq_callback_back route (rq_open_callback vs src body) w a c)
Proof
  simp[rq_callback_back_def,df_callback_family_def,rq_open_callback_def,
       cv_decide_exact] >> metis_tac[rq_telescope_interpretation,cv_accept_sound]
QED

Definition df_typed_receipt_def:
  df_typed_receipt (mode:num) (i:num) old donors fs vs s pre post l r w a B k src dst c w0 w1 a0 a1 v <=>
  ?word body.
    ALOOKUP (if mode = 1 then old else donors) i = SOME (word,body) /\
    k = rc_eval (rq_env vs) l /\
    (!e. rc_eval e l = rc_eval e r) /\
    LIST_REL cv_type_equal (rq_context l vs) (rq_context r vs) /\
    src = rq_port s pre /\ dst = rq_port s (pre ++ (post ++ word)) /\
    c = rq_clock_code (pre ++ (post ++ word)) /\
    w0 = w /\ w1 = rq_ticket_move (post ++ word) w0 /\
    a1 = a /\ a0 = rq_ticket_move (post ++ word) a1 /\
    rc_sem_env (rc_admits fs) (rq_context l vs) (rq_env (a0::w0::c::src::vs)) /\
    rc_sem_env (rc_admits fs) (rq_context r vs) (rq_env (a1::w1::c::dst::vs)) /\
    rq_callback_back (post ++ word) (rq_open_callback vs src body) w1 a1 c = v /\
    rq_callback_back (post ++ word) (df_callback_family fs vs src B) w1 a1 c v /\
    cv_decide fs (rq_context l vs) body B /\ cv_decide fs (rq_context r vs) body B /\
    !w' a' c'. rq_supported fs src k
       (rq_ticket_move (post ++ word) w') (rq_ticket_move (post ++ word) a') ==>
       rq_callback_back (post ++ word) (df_callback_family fs vs src B) w' a' c'
         (rq_callback_back (post ++ word) (rq_open_callback vs src body) w' a' c')
End

Triviality df_selected_telescope:
  (mode = 1 \/ mode = 2) /\
  rg_run mode i old fresh donors seams fs vs s pre post l r w a B =
    [1;k;src;dst;c;w0;w1;a0;a1;v] ==>
  df_typed_receipt mode i old donors fs vs s pre post l r w a B k src dst c w0 w1 a0 a1 v
Proof
  disch_then (strip_assume_tac o MATCH_MP rg_selected_receipt) >>
  rewrite_tac[df_typed_receipt_def] >>
  qexists_tac `clock` >> qexists_tac `body` >>
  drule rq_move_typed_receipt >> strip_tac >>
  drule rq_pulled_callback_returns >> strip_tac >>
  drule (iffLR rq_move_success) >> strip_tac >>
  `LIST_REL cv_type_equal (rq_context l vs) (rq_context r vs)`
    by metis_tac[rq_key_reindexes_telescope] >>
  `cv_decide fs (rq_context r vs) body B` by metis_tac[rq_callback_decision] >>
  `!w' a' c'. rq_supported fs src k
      (rq_ticket_move (post ++ clock) w') (rq_ticket_move (post ++ clock) a') ==>
    rq_callback_back (post ++ clock) (df_callback_family fs vs src B) w' a' c'
      (rq_callback_back (post ++ clock) (rq_open_callback vs src body) w' a' c')`
    by metis_tac[df_callback_section] >>
  gvs[cv_index_equal_exact,rq_callback_back_def,df_callback_family_def] >> metis_tac[]
QED

(* A replay call leaves the receiver's current facts open. This permits a
   second call after arbitrary revocations or donations, keeping exactly
   the same frame, branch selection and incoming reply. *)
Inductive df_receiving:
  (m <= 2 ==>
   df_receiving
     (λfs. 28::df_reopen_packet fs
       (df_frame n wit m i old fresh ds ss vs s pre post l r w a B))
     1n n wit m i old fresh ds ss vs s pre post l r w a B) /\
  (m <= 2 /\ q <= 2 ==>
   df_receiving
     (λfs. 28::df_grow_packet m i more rows rim fs
       (df_frame n wit q j old fresh ds ss vs s pre post l r w a B))
     1n n wit m i old (fresh ++ more) (ds ++ rows) (ss ++ rim)
       vs s pre post l r w a B) /\
  (m <= 2 /\ LENGTH wit = n + 6 ==>
   df_receiving
     (λfs. 29::df_return_packet a fs
       (df_frame n wit m i old fresh ds ss vs s pre post l r w 0 B))
     3n n wit m i old fresh ds ss vs s pre post l r w a B)
End

Theorem df_receiving_exact:
  df_receiving send action n wit m i old fresh ds ss vs s pre post l r w a B ==>
  (action = 1 \/ action = 3) /\
  !fs words. AppReturns (LIST_TYPE NUM (send fs)) vat_wire_v (LIST_TYPE NUM words) <=>
    df_run action n wit m i old fresh ds ss fs vs s pre post l r w a B = words
Proof
  once_rewrite_tac[df_receiving_cases] >> strip_tac >>
  gvs[translated_df_reopen,translated_df_grow,translated_df_return]
QED

Theorem translated_df_selected_telescope:
  df_receiving send action n wit m i old fresh ds ss vs s pre post l r w a B /\
  (m = 1 \/ m = 2) /\
  AppReturns (LIST_TYPE NUM (send fs)) vat_wire_v
    (LIST_TYPE NUM [1;k;src;dst;c;w0;w1;a0;a1;v]) ==>
  df_typed_receipt m i old ds fs vs s pre post l r w a B k src dst c w0 w1 a0 a1 v
Proof
  strip_tac >> drule df_receiving_exact >> strip_tac >>
  irule df_selected_telescope >>
  metis_tac[df_run_selected_receipt]
QED

(* The original success supplies all cut-independent premises of this call.
   At a different cut even a receipt's embedded ground annotations must
   still be admitted. A donation is sufficient precisely when it contains
   every currently missing demand, regardless of unrelated facts. *)
Theorem translated_df_repair_receipt:
  df_receiving send action n wit m i old fresh ds ss vs s pre post l r w a B /\
  df_live_result out /\
  AppReturns (LIST_TYPE NUM (send fs)) vat_wire_v (LIST_TYPE NUM out) ==>
  let missing = df_missing gs (df_required action m i old fresh ds ss vs s pre post l r w a B) in
  AppReturns (LIST_TYPE NUM (send gs)) vat_wire_v
    (LIST_TYPE NUM (if NULL missing then out else df_facts_report missing)) /\
  (AppReturns (LIST_TYPE NUM (send (donation ++ gs))) vat_wire_v (LIST_TYPE NUM out) <=>
   set missing SUBSET set donation)
Proof
  strip_tac >> drule df_receiving_exact >> strip_tac >>
  qpat_x_assum `!fs words. _` (fn th => fs[th,LET_THM]) >>
  metis_tac[SIMP_RULE bool_ss [LET_THM] df_run_recheck,df_run_donation_exact]
QED

(* The six words following the key-comparison prefix are the send-time
   offer. The received reply must complete that exact offer, even if an
   unrelated offer names a ticket that is live in the receiving cut. *)
Theorem translated_df_return_offer:
  m <= 2 /\ LENGTH wit = n + 6 /\
  AppReturns (LIST_TYPE NUM (29::df_return_packet a fs
      (df_frame n wit m i old fresh ds ss vs s pre post l r w 0 B)))
    vat_wire_v (LIST_TYPE NUM [1;k;src;dst;c;w0;w1;a0;a1;v]) ==>
  DROP n wit = [k;src;dst;c;w0;w1]
Proof
  strip_tac >>
  qpat_x_assum `AppReturns _ _ _` mp_tac >>
  simp[translated_df_return] >> MATCH_ACCEPT_TAC df_return_offer
QED

(* The recipient can submit the residual itself to the existing native
   calculus checker. Both the syntax and its result type retain the free
   clock argument. The successful receipt fixes its value at one clock. *)
Theorem translated_df_clock_residual:
  df_receiving send action n wit m i old fresh ds ss vs s pre post l r w a B /\
  (m = 1 \/ m = 2) /\
  AppReturns (LIST_TYPE NUM (send fs)) vat_wire_v
    (LIST_TYPE NUM [1;k;src;dst;c;w0;w1;a0;a1;v]) ==>
  ?word body. ALOOKUP (if m = 1 then old else ds) i = SOME (word,body) /\
    let sub = df_clock_sub vs src k w0 a0 in
      AppReturns (LIST_TYPE NUM (19::rc_check_packet fs [RNat] (rc_sub sub body) (rc_tsub sub B)))
        vat_wire_v (LIST_TYPE NUM [1]) /\
      rc_eval (rq_env [c]) (rc_sub sub body) = v /\
      !e. rc_eval e (rc_sub sub body) =
            rq_callback_back (post ++ word) (rq_open_callback vs src body) w1 a1 (e 0) /\
          rc_sem_type (rc_admits fs) e (rc_tsub sub B) (rc_eval e (rc_sub sub body))
Proof
  strip_tac >> drule df_receiving_exact >> strip_tac >>
  `rg_run m i old fresh ds ss fs vs s pre post l r w a B =
    [1;k;src;dst;c;w0;w1;a0;a1;v]` by metis_tac[df_run_selected_receipt] >>
  `?route body. ALOOKUP (if m = 1 then old else ds) i = SOME (route,body) /\
     rq_move fs vs s pre (post ++ route) l r w a body B =
       [1;k;src;dst;c;w0;w1;a0;a1;v]` by metis_tac[rg_selected_receipt] >>
  qexists_tac `route` >> qexists_tac `body` >>
  drule df_checked_clock_residual >>
  simp[LET_THM] >> strip_tac >>
  simp[worker_returns_exact,wire_contextual_conversion,rc_answer_def]
QED
