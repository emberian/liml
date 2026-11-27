Theory dynamicVatModel
Ancestors
  residentDynamics dynamicCharts vatReceiptContext witnessTransport witnessHole commonWitness regraftGuard list option pair

(* A single owner, hole family, captured version 0 and original grant.
   Each chart entry names a checked observation class. A different cut key
   names a different proposition even if its ordered case table agrees.
   World, branch and owner are fixed in this finite effect interpretation. *)
Datatype:
  proof_vat = <| present_cut : num; proof_log : vat_receipt list;
    current_ref : num option; grant_epoch : num; grant_enabled : bool;
    object_version : num; written_value : num option |>
End

Definition initial_vat_def:
  initial_vat = <| present_cut := 0; proof_log := []; current_ref := NONE;
                   grant_epoch := 0; grant_enabled := T; object_version := 0;
                   written_value := NONE |>
End

Definition admit_node_def:
  admit_node s th =
    let i = LENGTH s.proof_log in
      (s with <| proof_log := s.proof_log ++ [th]; current_ref := SOME i |>,
       Granted (receipt_witness th) i)
End

Definition join_here_def:
  join_here s rows w =
    if rows = [] then (s,Denied 2)
    else case row_projection w s.proof_log rows of
      NONE => (s,Deferred s.present_cut)
    | SOME refs => admit_node s (VatProof s.present_cut rows w (ProjectRows refs))
End

(* A remote response is for a specific pending cut, ordered residual and
   candidate. The provider may be unreachable. Its supplied proof must pass
   the receiver's replay predicate and the finite common-witness decision. *)
Definition request_here_def:
  request_here supply replay s rows w =
    let debt = transport_debt (archived_rows w s.proof_log) rows in
    if debt = [] then join_here s rows w else
      case supply s.present_cut debt w of
        NONE => (s,Deferred s.present_cut)
      | SOME (issued,proof) =>
        let intended = ([s.present_cut],[s.present_cut],debt) in
        if IS_SOME (return_guard replay intended ([s.present_cut],debt)
                      ([s.present_cut],[issued],debt) w proof)
        then admit_node s (VatProof s.present_cut debt w (ServiceProof proof))
        else (s,Denied 1)
End

Definition bound_receipt_def:
  bound_receipt s = OPTION_BIND s.current_ref (\i.
    OPTION_MAP (\th. case th of VatProof cut rows w how =>
          (([cut],[cut],rows),w,i)) (oEL i s.proof_log))
End

Definition guard_code_def:
  guard_code s rows w =
    regraft_decision [10;1;50;0] [10;1;50;s.grant_epoch] 0 s.object_version
      s.grant_enabled (read_guard ([s.present_cut],rows) (bound_receipt s) = SOME w)
End

Definition vat_write_def:
  vat_write s rows w =
    if guard_code s rows w = 0 then
      (s with <| object_version := SUC s.object_version; written_value := SOME w |>,
       Granted w (THE s.current_ref))
    else (s,Denied (guard_code s rows w))
End

(* DAsk admits a residual leaf. DAwait joins available premises locally and
   parks when a premise is missing. A suspended resident can issue the DAsk
   on its ticket and retry. Authority is checked again by DRegraft. *)
Definition vat_effect_def:
  vat_effect chart supply replay s DReclock next =
    (case chart next of NONE => (s,Denied 1)
     | SOME rows => (s with present_cut := next,Granted next next)) /\
  vat_effect chart supply replay s DAsk w =
    (case chart s.present_cut of NONE => (s,Denied 1)
     | SOME rows => request_here supply replay s rows w) /\
  vat_effect chart supply replay s DAwait w =
    (case chart s.present_cut of NONE => (s,Denied 1)
     | SOME rows => join_here s rows w) /\
  vat_effect chart supply replay s DRegraft w =
    (case chart s.present_cut of NONE => (s,Denied 1)
     | SOME rows => vat_write s rows w)
End

Theorem vat_await_without_service:
  chart s.present_cut = SOME rows /\ rows <> [] ==>
  (SND (vat_effect chart net replay s DAwait w) = Deferred s.present_cut <=>
   transport_debt (archived_rows w s.proof_log) rows <> [])
Proof
  simp[vat_effect_def,join_here_def] >> strip_tac >>
  Cases_on `row_projection w s.proof_log rows` >>
  fs[GSYM projection_exactly_when_no_debt,admit_node_def,receipt_witness_def]
QED

Theorem vat_grant_at_use:
  chart s.present_cut = SOME rows ==>
  ((?next proof. vat_effect chart supply replay s DRegraft w =
                (next,Granted w proof)) <=>
   s.grant_epoch = 0 /\ s.grant_enabled /\ s.object_version = 0 /\
   read_guard ([s.present_cut],rows) (bound_receipt s) = SOME w)
Proof
  strip_tac >> simp[vat_effect_def,vat_write_def,guard_code_def,admit_regraft_iff] >>
  IF_CASES_TAC >> gvs[]
QED

Theorem vat_endpoint_once:
  vat_write s rows w = (next,Granted w i) ==>
  !chart supply replay w' next' id.
    vat_effect chart supply replay next DRegraft w' <> (next',Granted w' id)
Proof
  rpt strip_tac >>
  `next.object_version = SUC s.object_version` by
    (qpat_x_assum `vat_write _ _ _ = _` mp_tac >> rw[vat_write_def] >> gvs[]) >>
  Cases_on `chart next.present_cut` >- fs[vat_effect_def] >>
  `next.object_version = 0` by metis_tac[vat_grant_at_use] >> gvs[]
QED

(* The actual finite witness used by the example is the membership of 23
   in both platforms' contracts. The proof verifier below is a toy proof
   language with a single rule, accepted only on the two designated
   singleton leaf statements. Abstract laws above quantify over verification. *)
Definition dock_replay_def:
  dock_replay (scope,rows) w p <=>
    w = 23 /\ ((scope = [0] /\ rows = [(11,[23])] /\ p = 71) \/
               (scope = [1] /\ rows = [(13,[19;23])] /\ p = 72))
End
Definition dock_supplier_def:
  dock_supplier cut (rows:vat_rows) (w:num) = SOME (cut,if cut = 0 then 71 else 72)
End
Definition online_dock_def:
  online_dock = vat_effect dock_chart dock_supplier dock_replay
End
Definition offline_dock_def:
  offline_dock = vat_effect dock_chart (\cut rows w. NONE) dock_replay
End
Definition prim_def: prim cmd n = DCall cmd (DLit n)
End

Definition home_run_def:
  home_run = DBind (prim DAsk 23) (DCall DAwait (DVar 0))
End
Definition visited_run_def:
  visited_run = DBind home_run
    (DBind (prim DReclock 1) (DBind (prim DAsk 23)
      (DBind (prim DReclock 0) (prim DAwait 23))))
End
Definition use_grown_def:
  use_grown = DBind (prim DReclock 1) (DBind (prim DAwait 23) (DCall DRegraft (DVar 0)))
End

Definition run_world_def:
  run_world H p = FST (SND (HD (dexec H p [] initial_vat)))
End
Definition run_answer_def:
  run_answer H p s = SND (SND (HD (dexec H p [] s)))
End
Definition public_state_def:
  public_state s = (s.present_cut,s.grant_epoch,s.grant_enabled,s.object_version,s.written_value)
End
Definition current_sequent_def:
  current_sequent s =
    OPTION_MAP (\((key,numscope,rows),w,i). (numscope,rows,w)) (bound_receipt s)
End

Theorem same_live_theorem_different_resumption:
  let direct = run_world online_dock home_run in
  let visited = run_world online_dock visited_run in
    public_state direct = public_state visited /\
    current_sequent direct = SOME ([0],[(11,[23])],23) /\
    current_sequent visited = current_sequent direct /\
    run_answer online_dock home_run initial_vat = Returned 23 /\
    run_answer online_dock visited_run initial_vat = Returned 23 /\
    run_answer offline_dock use_grown direct = Parked 1 /\
    run_answer offline_dock use_grown visited = Returned 23 /\
    (FST (SND (HD (dexec offline_dock use_grown [] visited)))).written_value = SOME 23
Proof
  EVAL_TAC
QED

val _ = List.app (fn (n,th) => if null (hyp th) then () else raise Fail n)
  (DB.thms "dynamicVatModel");
