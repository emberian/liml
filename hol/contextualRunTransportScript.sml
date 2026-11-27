Theory contextualRunTransport
Ancestors
  contextualDynamicChecker contextualDynamics dynamicReindex higherTransport
  residentDynamics residentCalculus list arithmetic combin pair

(* Source arithmetic, fact handles and fact indices keep their interpretation.
   Receipt identifiers, worlds, and the rest of a vat's handler can change.
   For a bind the agreement is needed only in worlds actually reached by
   the left operand and only for its returning branches. *)
Definition cx_agree_def:
  cx_agree w tok H handler2 s cmd arg <=>
    handler2 (w s) cmd arg =
      let (u,a) = H s cmd arg in (w u,dmap_response I tok a)
End

Definition cx_covers_def:
  cx_covers w tok H handler2 (CReturn t) e s = T /\
  cx_covers w tok H handler2 (CAwait r q) e s =
    cx_agree w tok H handler2 s DAwait (cx_key (rc_eval e r) (rc_eval e q)) /\
  cx_covers w tok H handler2 (CUse r q t) e s =
    cx_agree w tok H handler2 s DRegraft (cx_spend (rc_eval e r) (rc_eval e q) (rc_eval e t)) /\
  cx_covers w tok H handler2 (CAlt p q) e s =
    (cx_covers w tok H handler2 p e s /\ cx_covers w tok H handler2 q e s) /\
  cx_covers w tok H handler2 (CBind p q) e s =
    (cx_covers w tok H handler2 p e s /\
     !t u v. cx_run H p e s t u (Returned v) ==> cx_covers w tok H handler2 q (rc_cons v e) u)
End

Theorem cx_return_image:
  cx_exec handler2 (CReturn t) e (w s) = MAP (dmap_run w I tok) (cx_exec H (CReturn t) e s)
Proof
  simp[cx_exec_def,dexec_def,dget_def,dmap_run_def,dmap_result_def]
QED

Theorem cx_call_image:
  cx_agree w tok H handler2 s cmd arg ==>
  dexec handler2 (DCall cmd (DLit arg)) [] (w s) =
    MAP (dmap_run w I tok) (dexec H (DCall cmd (DLit arg)) [] s)
Proof
  Cases_on `H s cmd arg` >> simp[cx_agree_def,dexec_def,dget_def,dmap_run_def,
    dmap_mark_def,outcome_natural]
QED

(* A local variant of dnext_natural. The induction hypothesis is required
   only for this entry's world/value pair when it has a return. *)
Theorem cx_next_image:
  (!v. y = Returned v ==> g (w s) v = MAP (dmap_run w I tok) (f s v)) ==>
  dnext g (dmap_run w I tok (t,s,y)) = MAP (dmap_run w I tok) (dnext f (t,s,y))
Proof
  Cases_on `y` >> simp[dmap_run_def,dmap_result_def,dnext_def,prefix_natural]
QED

Theorem cx_execution_transport:
  !p e s. cx_covers w tok H handler2 p e s ==>
    cx_exec handler2 p e (w s) = MAP (dmap_run w I tok) (cx_exec H p e s)
Proof
  Induct
  >- simp[cx_return_image]
  >- simp[cx_covers_def,cx_exec_def,cx_call_image]
  >- simp[cx_covers_def,cx_exec_def,cx_call_image]
  >- simp[cx_covers_def,cx_exec_def,dprefix_def,prefix_natural,dmap_mark_def]
  >> rpt gen_tac >> simp[cx_covers_def] >> strip_tac >>
     simp[cx_exec_def,MAP_FLAT,MAP_MAP_o] >>
     AP_TERM_TAC >> irule MAP_CONG >> simp[FORALL_PROD] >> rpt strip_tac >>
     irule cx_next_image >> rw[] >> gvs[cx_run_def] >> metis_tac[]
QED

Theorem cx_global_implies_local:
  handler_map w I tok H handler2 ==> !p e s. cx_covers w tok H handler2 p e s
Proof
  strip_tac >> Induct >> simp[cx_covers_def,cx_agree_def] >> fs[handler_map_def]
QED

Theorem cx_transport_outcomes:
  cx_covers w tok H handler2 p e s ==>
  (cx_run handler2 p e (w s) a b c <=>
     ?tr u y. cx_run H p e s tr u y /\ a = MAP (dmap_mark I tok) tr /\ b = w u /\ c = dmap_result I tok y)
Proof
  strip_tac >> drule cx_execution_transport >>
  simp[cx_run_def,MEM_MAP,EXISTS_PROD,dmap_run_def] >> metis_tac[]
QED

Theorem cx_run_map_comp:
  dmap_run w' I tok' (dmap_run w I tok entry) =
    dmap_run (w' o w) I (tok' o tok) entry
Proof
  PairCases_on `entry` >> Cases_on `entry2` >>
  simp[dmap_run_def,dmap_result_def,MAP_MAP_o] >>
  irule MAP_CONG >> simp[] >> Cases >> simp[dmap_mark_def] >>
  Cases_on `d0` >> simp[dmap_response_def]
QED

Theorem cx_transport_composes:
  cx_covers w tok H handler2 p e s /\ cx_covers w' tok' handler2 handler3 p e (w s) ==>
  cx_exec handler3 p e (w' (w s)) = MAP (dmap_run (w' o w) I (tok' o tok)) (cx_exec H p e s)
Proof
  strip_tac >> imp_res_tac cx_execution_transport >> asm_rewrite_tac[MAP_MAP_o] >>
  irule MAP_CONG >> simp[cx_run_map_comp]
QED

(* This universal modality observes all terminal classes, so a newly
   parked or denied reply cannot make a postcondition vacuously true. *)
Definition cx_all_def:
  cx_all H p e s condition <=>
    !t u z. cx_run H p e s t u z ==> condition t u z
End
Theorem cx_all_transport:
  cx_covers w tok H handler2 p e s ==>
    (cx_all handler2 p e (w s) condition <=>
     cx_all H p e s
       (λt u z. condition (MAP (dmap_mark I tok) t) (w u) (dmap_result I tok z)))
Proof
  rw[cx_all_def] >> drule cx_transport_outcomes >> metis_tac[]
QED

(* Support of an execution is observable in its final world and the tokens
   in its recorded events or terminal outcome. Returned naturals stay fixed. *)
Definition cx_event_support_def:
  cx_event_support allowed (Arm b) = T /\
  cx_event_support allowed (Performed c n (Granted v token)) = allowed token /\
  cx_event_support allowed (Performed c n (Deferred token)) = allowed token /\
  cx_event_support allowed (Performed c n (Denied token)) = allowed token
End
Definition cx_result_support_def:
  cx_result_support allowed (Returned v) = T /\
  cx_result_support allowed (Parked token) = allowed token /\
  cx_result_support allowed (Refused token) = allowed token /\
  cx_result_support allowed BadScope = T
End
Theorem cx_event_agreement:
  (!x. allowed x ==> left x = right x) ==> !m. cx_event_support allowed m ==>
    dmap_mark I left m = dmap_mark I right m
Proof
  strip_tac >> Cases >> simp[cx_event_support_def,dmap_mark_def] >>
  Cases_on `d0` >> simp[cx_event_support_def,dmap_response_def]
QED
Theorem cx_supported_image:
  (!u. worlds u ==> w u = w' u) /\ (!x. tokens x ==> tok x = tok' x) ==>
  !entry. (let (t,u,z) = entry in
    worlds u /\ EVERY (cx_event_support tokens) t /\ cx_result_support tokens z) ==>
  dmap_run w I tok entry = dmap_run w' I tok' entry
Proof
  strip_tac >> PairCases >> Cases_on `entry2` >>
  simp[dmap_run_def,dmap_result_def,cx_result_support_def] >>
  rw[] >> irule MAP_CONG >> fs[EVERY_MEM] >> metis_tac[cx_event_agreement]
QED

(* A two-cell has to act coherently only on the appropriate fiber of worlds
   and of receipt tokens. The precondition concerns this program's runs. *)
Theorem cx_cell_transports_runs:
  hcell_ok dom cod l r permit cell /\
  hframe ws dom cod wu wd /\ hframe ts dom cod tu td /\
  (!g. permit g ==> haligned ws dom cod wu wd (l g) (r g)) /\
  (!g. permit g ==> haligned ts dom cod tu td (l g) (r g)) ==>
  let left = hface dom cod l r F cell; right = hface dom cod l r T cell;
      source = hdom dom cod left in
  cx_all H p e s (λt u z. ws source u /\ EVERY (cx_event_support (ts source)) t /\
                        cx_result_support (ts source) z) ==>
  MAP (dmap_run (hact wu wd F left) I (hact tu td F left)) (cx_exec H p e s) =
  MAP (dmap_run (hact wu wd F right) I (hact tu td F right)) (cx_exec H p e s)
Proof
  simp[LET_THM,cx_all_def,cx_run_def] >> rpt strip_tac >>
  `haligned ws dom cod wu wd (hface dom cod l r F cell) (hface dom cod l r T cell)`
    by metis_tac[hcell_sound] >>
  `haligned ts dom cod tu td (hface dom cod l r F cell) (hface dom cod l r T cell)`
    by metis_tac[hcell_sound] >>
  irule MAP_CONG >> simp[FORALL_PROD] >> rpt strip_tac >>
  irule cx_supported_image >>
  qexistsl_tac [`ts (hdom dom cod (hface dom cod l r F cell))`,
                `ws (hdom dom cod (hface dom cod l r F cell))`] >>
  fs[haligned_def] >> metis_tac[]
QED

(* Growing the archive can admit a new evidence tuple without invalidating an
   existing typing derivation. Dynamic authority is rechecked separately. *)
Theorem cx_data_evidence_growth:
  (!r q v. J r q v ==> larger r q v) ==> !G t A. rc_has J G t A ==> rc_has larger G t A
Proof
  strip_tac >> ho_match_mp_tac rc_has_ind >> metis_tac[rc_has_rules]
QED
Theorem cx_typing_under_evidence_growth:
  (!r q v. J r q v ==> larger r q v) ==> !G p A. cx_has J G p A ==> cx_has larger G p A
Proof
  strip_tac >> drule cx_data_evidence_growth >> strip_tac >>
  ho_match_mp_tac cx_has_ind >> metis_tac[cx_has_rules]
QED

(* A vat first accepts queries up to a bounded cut. Bringing a further case
   into scope changes the answer to that case while preserving the whole
   carried trace of a client which asked only for its existing case. *)
Definition cx_demo_vat_def:
  cx_demo_vat (limit:num) =
    cx_guard (λr q v. q <= limit /\ v = 7) (λ(s:bool) r q v. s)
             (λs c x. (s,Granted 7 11))
End
Theorem cx_growth_covers_old_client:
  cx_covers I I (cx_demo_vat 0) (cx_demo_vat 1) (cx_client (RLit 3) (RLit 0)) e T
Proof
  simp[cx_covers_def,cx_agree_def,cx_client_def,cx_exec_def,cx_run_def,dexec_def,
       dget_def,cx_demo_vat_def,cx_guard_def,cx_key_def,cx_spend_def,
       outcome_of_def,dmap_response_def]
QED
Theorem cx_growth_changes_new_case:
  cx_demo_vat 0 T DAwait (cx_key 3 1) = (T,Denied 0) /\
  cx_demo_vat 1 T DAwait (cx_key 3 1) = (T,Granted 7 11)
Proof
  simp[cx_demo_vat_def,cx_guard_def,cx_key_def]
QED
Theorem cx_growth_has_no_global_handler_map:
  ~handler_map I I I (cx_demo_vat 0) (cx_demo_vat 1)
Proof
  rw[handler_map_def] >> qexistsl_tac [`T`,`DAwait`,`cx_key 3 1`] >>
  simp[cx_growth_changes_new_case,dmap_response_def]
QED
Theorem cx_revocation_distinguishes_accepted_program:
  let p = cx_client (RLit 3) (RLit 0) in
  cx_infer (λr q v. q <= 1 /\ v = 7) [] p = SOME RNat /\
  cx_run (cx_demo_vat 1) p e T
    [Performed DAwait (cx_key 3 0) (Granted 7 11);
     Performed DRegraft (cx_spend 3 0 7) (Granted 7 11)] T (Returned 7) /\
  cx_run (cx_demo_vat 1) p e F
    [Performed DAwait (cx_key 3 0) (Granted 7 11);
     Performed DRegraft (cx_spend 3 0 7) (Denied 0)] F (Refused 0)
Proof
  simp[LET_THM,cx_infer_closed_client,cx_run_def,cx_client_def,cx_exec_def,
       dexec_def,dget_def,dnext_def,dprefixes_def,outcome_of_def,
       cx_demo_vat_def,cx_guard_def,cx_key_def,cx_spend_def]
QED

val _ = List.app (fn (name,th) => if null (hyp th) then () else raise Fail name)
  (DB.thms "contextualRunTransport");
