Theory circleTransportOpenQuery
Ancestors circleTransportClaimDescent circleTransportWarrant circleTransportChart circleTransportPeriods observationJointDialogue
          circleTransportClaim circleTransport circleTransportObservation gcd list integer arithmetic

(* A question runs one authored, possibly multisegment path and reads
   the result. Future choices can depend on the whole journal. *)
Definition ctq_cut_def:
  ctq_cut law start past = ct_act law (FLAT (MAP FST past)) start
End

Definition ctq_live_def:
  ctq_live law start read past path =
    read (ct_value (ct_act law path (ctq_cut law start past)))
End

Definition ctq_saved_def:
  ctq_saved start read past path = read (ct_value start)
End

Triviality ctq_append:
  ctq_cut law start (past ++ [(path,r)]) = ct_act law path (ctq_cut law start past)
Proof simp[ctq_cut_def,FLAT_APPEND,ct_act_append]
QED

Theorem ctq_single_period:
  (!t. read (ct_value (ct_act law p t)) = read (ct_value t)) <=>
  cto_period read (cto_delta law p)
Proof
  simp[cto_period_def,ct_act_value,cto_delta_def] >> metis_tac[ct_value_onto]
QED

(* One stable scalar at the initial cut is enough precisely when the
   allowed moves respect its readout. The terminal callback is arbitrary. *)
Theorem ctq_same:
  !n past. EVERY (λp. cto_period read (cto_delta law p)) palette /\
    (!log q. MEM q (menu log) ==> MEM q palette) /\
    read (ct_value (ctq_cut law start past)) = read (ct_value start) ==>
    ojd_same n menu (ctq_live law start read) finish (ctq_saved start read) finish past
Proof
  pure_rewrite_tac[EVERY_MEM,GSYM ctq_single_period] >>
  Induct >> simp[ojd_same_def,EVERY_MEM] >> rpt strip_tac
  >- (simp[ctq_live_def,ctq_saved_def] >> metis_tac[]) >>
  first_x_assum irule >> simp[ctq_append] >> metis_tac[]
QED

Theorem ctq_open_exact:
  (!start menu asks. (!log q. MEM q (menu log) ==> MEM q palette) ==>
    ojd_play asks menu (ctq_live law start read) finish [] =
    ojd_play asks menu (ctq_saved start read) finish []) <=>
  cto_period read (&(FOLDR gcd 0 (MAP Num (MAP (cto_delta law) palette))))
Proof
  pure_rewrite_tac[GSYM cto_period_finite_gcd,EVERY_MAP,EVERY_MEM] >>
  eq_tac
  >- (strip_tac >> rpt strip_tac >> BETA_TAC >>
      pure_rewrite_tac[GSYM ctq_single_period] >> gen_tac >>
      qpat_x_assum `!start menu asks. _`
        (qspecl_then [`t`,`K palette`,`[K (SOME e)]`] mp_tac) >>
      simp[ojd_play_def,ojd_cons_def,ctq_cut_def,ctq_live_def,ctq_saved_def,ct_act_identity]) >>
  rpt strip_tac >> fs[] >>
  `EVERY (λp. cto_period read (cto_delta law p)) palette` by simp[EVERY_MEM] >>
  `ctq_cut law start [] = start` by simp[ctq_cut_def,ct_act_identity] >>
  `ojd_same (LENGTH asks) menu (ctq_live law start read) finish
       (ctq_saved start read) finish []` by metis_tac[ctq_same] >>
  fs[ojd_all_continuations] >> metis_tac[LESS_EQ_REFL]
QED

(* The displayed address is the same observation key used by the vat's
   RKnown ground-warrant checker, including the exact signed key at zero. *)
Theorem ctq_open_reconstruction:
  (!start menu asks. (!log q. MEM q (menu log) ==> MEM q palette) ==>
    ojd_play asks menu (ctq_live law start read) finish [] =
    ojd_play asks menu (ctq_saved start read) finish []) <=>
  ?by_key. !t. read (ct_value t) =
    by_key (ctw_observation_key (FOLDR gcd 0 (MAP Num (MAP (cto_delta law) palette))) t)
Proof simp[ctq_open_exact,GSYM ctw_periodic_factor]
QED

(* One allowed authored path at one actual ticket exposes any failure,
   even though the statement on the left quantifies over all clients. *)
Triviality ctq_one_query:
  MEM p palette ==>
   (FST (ojd_play [K (SOME p)] (K palette) (ctq_live law start read) finish []) =
    FST (ojd_play [K (SOME p)] (K palette) (ctq_saved start read) finish []) <=>
    read (ct_value (ct_act law p start)) = read (ct_value start))
Proof
  simp[ojd_play_def,ojd_cons_def,ctq_live_def,ctq_saved_def,ctq_cut_def,ct_act_identity]
QED

Theorem ctq_separating_query:
  ~cto_period read (&(FOLDR gcd 0 (MAP Num (MAP (cto_delta law) palette)))) <=>
  ?start p. MEM p palette /\
    FST (ojd_play [K (SOME p)] (K palette) (ctq_live law start read) finish []) <>
    FST (ojd_play [K (SOME p)] (K palette) (ctq_saved start read) finish [])
Proof
  pure_rewrite_tac[GSYM cto_period_finite_gcd,EVERY_MAP,EVERY_MEM] >>
  BETA_TAC >> pure_rewrite_tac[GSYM ctq_single_period] >> metis_tac[ctq_one_query]
QED

(* A concrete decoder avoids choosing a ticket by Hilbert choice.
   At zero modulus the worker emits an interleaved exact signed key. *)
Definition ctq_signed_key_def:
  ctq_signed_key k = if EVEN k then CPos (k DIV 2) else CNeg (k DIV 2)
End

Theorem ctq_exact_ticket:
  ctq_signed_key (ctw_observation_key 0 t) = t
Proof Cases_on `t` >> simp[ctw_observation_key_def,ctq_signed_key_def,EVEN_ADD,EVEN_MULT]
QED

Definition ctq_decode_def:
  ctq_decode (m:num) read key = read (if m=0 then ct_value (ctq_signed_key key) else &key)
End

Theorem ctq_concrete_decoder:
  cto_period read (&m) <=>
  !t. read (ct_value t) = ctq_decode m read (ctw_observation_key m t)
Proof
  Cases_on `m=0` >- simp[ctq_decode_def,ctq_exact_ticket,cto_period_def] >>
  `&m <> (0:int)` by simp[] >>
  simp[ctc_period_residue,ctq_decode_def,ctw_positive_observation_key] >>
  metis_tac[ct_value_onto]
QED

Theorem ctq_open_decoder:
  (!start menu asks. (!log q. MEM q (menu log) ==> MEM q palette) ==>
    ojd_play asks menu (ctq_live law start read) finish [] =
    ojd_play asks menu (ctq_saved start read) finish []) <=>
  let m = FOLDR gcd 0 (MAP Num (MAP (cto_delta law) palette)) in
    !t. read (ct_value t) = ctq_decode m read (ctw_observation_key m t)
Proof simp[ctq_open_exact,ctq_concrete_decoder]
QED

(* Read the actual ground warrant at a signed cut. Its integer adapter
   is inverse on every possible value produced by the transport machine. *)
Definition ctq_ticket_def:
  ctq_ticket (z:int) =
    if z < 0 then CNeg (Num (-z - 1)) else CPos (Num z)
End

Theorem ctq_ticket_value:
  ctq_ticket (ct_value t) = t
Proof
  Cases_on `t` >> simp[ctq_ticket_def,ct_value_def] >>
  `!n. &SUC n - 1 = &n:int` by (gen_tac >> Cooper.COOPER_TAC) >> simp[]
QED

Definition ctq_funded_def:
  ctq_funded fs r q m z <=> ctw_ground_claim fs r q m (ctq_ticket z)
End

Triviality ctq_warrant_segment:
  ct_observes m (ct_act law p start) start <=> ct_observes m (ct_degree p) (CPos 0)
Proof
  Cases_on `law` >> simp[ct_observes_divisibility,ct_act_value,ct_value_def,
                          INT_ADD_SUB,INT_DIVIDES_NEG]
QED

Theorem ctq_funded_period:
  (!fs. cto_period (ctq_funded fs r q m) (cto_delta law p)) <=>
  ct_observes m (ct_degree p) (CPos 0)
Proof
  pure_rewrite_tac[GSYM ctq_single_period] >> simp[ctq_funded_def,ctq_ticket_value] >>
  metis_tac[ctw_warrant_indistinguishable,ctq_warrant_segment]
QED

Theorem ctq_all_receiving_cuts:
  (!fs start menu asks. (!log q. MEM q (menu log) ==> MEM q palette) ==>
    ojd_play asks menu (ctq_live law start (ctq_funded fs r q m)) finish [] =
    ojd_play asks menu (ctq_saved start (ctq_funded fs r q m)) finish []) <=>
  EVERY (λp. ct_observes m (ct_degree p) (CPos 0)) palette
Proof
  simp[ctq_open_exact,GSYM cto_period_finite_gcd,EVERY_MAP,EVERY_MEM] >>
  metis_tac[ctq_funded_period]
QED

Theorem ctq_old_funded_new_unfunded:
  ~ct_observes m (ct_degree p) (CPos 0) ==>
  let fs = [(r,q,ctw_observation_key m start)] in
    ctq_saved start (ctq_funded fs r q m) [] p /\
    ~ctq_live law start (ctq_funded fs r q m) [] p
Proof
  simp[ctq_cut_def,ctq_saved_def,ctq_live_def,ctq_funded_def,ctq_ticket_value,
       ct_act_identity,ctw_ground_claim_iff,GSYM ctw_observation_key_iff,ctq_warrant_segment,ct_observes_refl]
QED

(* Registering a new question in the menu retains all existing
   obligations. Its single additional check quantifies over cut values,
   independent of how far an interactive caller has already run. *)
Definition ctq_safe_def:
  ctq_safe law read palette <=>
    EVERY (λp. cto_period read (cto_delta law p)) palette
End

Theorem ctq_safe_plays:
  ctq_safe law read palette <=>
  !start menu asks. (!log q. MEM q (menu log) ==> MEM q palette) ==>
    ojd_play asks menu (ctq_live law start read) finish [] =
    ojd_play asks menu (ctq_saved start read) finish []
Proof simp[ctq_safe_def,ctq_open_exact,GSYM cto_period_finite_gcd,EVERY_MAP,EVERY_MEM]
QED

Theorem ctq_add_question:
  ctq_safe law read (p::palette) <=>
  ctq_safe law read palette /\ !t. read (ct_value (ct_act law p t)) = read (ct_value t)
Proof simp[ctq_safe_def,ctq_single_period,CONJ_COMM]
QED

(* The public circle-warrant example publishes this closed tape. Offering
   its first prefix as a query exposes a receipt that the endpoint hides. *)
Theorem ctq_itinerary_prefix:
  let tape = [CPos 3; CNeg 3; CPos 1; CPos 0];
      z = CPos 1 in
    (!r q fs law. ctq_safe law (ctq_funded fs r q 0) [tape]) /\
    ctw_observation_key 0 z = 2 /\
    ctw_observation_key 0 (ct_act F (TAKE 1 tape) z) = 8 /\
    ctw_observation_key 0 (ct_act T (TAKE 1 tape) z) = 3 /\
    (!law. ~ctq_safe law (ctq_funded [(r,q,2)] r q 0) [TAKE 1 tape; tape])
Proof
  simp[ctq_safe_def] >> rpt conj_tac >> TRY EVAL_TAC >>
  Cases_on `law` >> EVAL_TAC >>
  simp[cto_period_def] >> qexists_tac `1` >> EVAL_TAC
QED
