Theory authoredRoute
Ancestors
  transportExecution transportSource transportPolicy witnessTransport witnessBinding witnessScope
  commonWitness residentExpr witnessFrames vatWire list pair option

(* A completed cut supplies the lexical origin for the next program, including
   its "existed" field. Older certified rows in this same receipt family can
   still be donors after culling. The owner establishes family/lineage
   compatibility before making these rows available. The model remembers
   the row proved; the journal additionally retains each proof and its origin. *)
Datatype:
  carry_state = <| prior_scope : num list ;
                   prior_cases : (num # num list) list ;
                   receipts : (num # num list) list |>
End

Datatype:
  authored_stage = <| policy : transport_term ;
                      statements : num list list ;
                      bindings : num -> num option ;
                      issued_scope : num list ;
                      target_cases : (num # num list) list ;
                      live_scope : num list ;
                      live_cases : (num # num list) list ;
                      provider : (num # num list) list -> bool ;
                      replay_ok : bool |>
End

Definition donor_def:
  donor w m s =
    offers_donor (MAP FST m.receipts) m.prior_cases w
      (EL 4 m.prior_scope) (EL 4 s.issued_scope)
      (EL 6 m.prior_scope) (EL 6 s.issued_scope)
      s.statements s.bindings s.policy
End

Definition allowed_donor_def:
  allowed_donor w m s row <=>
    MEM (FST row) (selected_ids (donor w m s) s.target_cases)
End

Definition requests_def:
  requests w m s =
    transport_debt (FILTER (allowed_donor w m s) m.receipts) s.target_cases
End

Theorem requests_refine_policy_debt:
  requests w m s = policy_debt (allowed_donor w m s) m.receipts s.target_cases
Proof
  simp[requests_def,policy_debt_def]
QED

(* The actual owner sends command 16 its entire admitted archive. Its routing
   loop zips the returned bits with the target, intersects them with the IDs
   the resident selected, and sends just the remaining rows in that order. *)
Definition mask_requests_def:
  mask_requests permitted [] (rows:(num # num list) list) = [] /\
  mask_requests permitted (b::bs) [] = [] /\
  mask_requests permitted (b::bs) (r::rs) =
    if b <> 0n /\ permitted r then mask_requests permitted bs rs
    else r::mask_requests permitted bs rs
End

Theorem mask_then_resident_selection:
  !rows. mask_requests permit (transport_mask archive rows) rows = policy_debt permit archive rows
Proof
  Induct >> simp[mask_requests_def,transport_mask_def,policy_debt_exact] >>
  gen_tac >> Cases_on `MEM h archive` >> Cases_on `permit h` >>
  fs[mask_requests_def,policy_debt_exact,transport_mask_def]
QED

Theorem journal_residual_packet:
  common_value m.receipts w ==>
  case vat_wire (transport_packet w m.receipts s.target_cases) of
    1::bits => mask_requests (allowed_donor w m s) bits s.target_cases = requests w m s
  | _ => F
Proof
  simp[wire_transport,mask_then_resident_selection,requests_refine_policy_debt]
QED

Theorem requested_case_iff:
  MEM (id,os) (requests w m s) <=>
  MEM (id,os) s.target_cases /\
  (~MEM (id,os) m.receipts \/ ~?xs. MEM (id,xs) s.target_cases /\ donor w m s (id,xs))
Proof
  simp[requests_def,debt_exact,MEM_FILTER,allowed_donor_def,selected_id_exact] >>
  metis_tac[]
QED

(* Missing lexical reads block the whole instruction before issuing a request.
   The custodian's public cut encoding places history and level in slots 4/6. *)
Definition ready_def:
  ready w m s <=>
    6 < LENGTH m.prior_scope /\ 6 < LENGTH s.issued_scope /\
    transport_scoped (LENGTH s.statements) s.policy /\
    (!i. i IN witness_support (lower_transport (LENGTH s.statements) s.policy) ==>
         IS_SOME (s.bindings i)) /\
    EVERY (\r. IS_SOME (transportSource$run_transport s.statements s.bindings
      (case_row m.prior_cases w (EL 4 m.prior_scope) (EL 4 s.issued_scope)
        (EL 6 m.prior_scope) (EL 6 s.issued_scope) r) s.policy)) s.target_cases
End

Definition arrived_def:
  arrived w m s <=> requests w m s = [] \/ s.provider (requests w m s)
End

Definition advance_state_def:
  advance_state s archive = <| prior_scope := s.issued_scope ;
    prior_cases := s.target_cases ; receipts := archive |>
End

Definition checked_step_def:
  checked_step w m s =
    if ready w m s then
      let (sent,result) = transport_turn (\claim value. s.replay_ok /\ arrived w m s)
        (\scope rows. allowed_donor w m s) transport_archive w m.receipts
        ((s.issued_scope,s.target_cases),(s.live_scope,s.live_cases)) in
      (sent,OPTION_MAP (advance_state s) result)
    else ([],NONE)
End

Theorem checked_step_exact:
  common_value m.receipts w ==>
  checked_step w m s =
    (if ready w m s /\ requests w m s <> [] then [(s.issued_scope,requests w m s)] else [],
     if ready w m s /\ arrived w m s /\ s.replay_ok /\
        s.issued_scope = s.live_scope /\ s.target_cases = s.live_cases /\
        s.target_cases <> [] /\ common_value s.target_cases w
     then SOME (advance_state s (transport_archive m.receipts s.target_cases)) else NONE)
Proof
  strip_tac >> simp[checked_step_def,transport_turn_valid,selected_receipts_sound,
                    GSYM requests_def,UNCURRY,LET_THM] >>
  rw[] >> gvs[]
QED

Definition authored_route_def:
  authored_route w m [] = ([],SOME m) /\
  authored_route w m (s::rest) =
    continue_transport (checked_step w m s) (\next. authored_route w next rest)
End

Theorem authored_routes_compose:
  !initial m later. authored_route w m (initial ++ later) =
    continue_transport (authored_route w m initial) (\next. authored_route w next later)
Proof
  Induct >> simp[authored_route_def,continue_transport_assoc,continue_transport_def] >>
  rpt gen_tac >> Cases_on `authored_route w m later` >> simp[]
QED

Theorem successful_step_keeps_witness:
  common_value m.receipts w /\ SND (checked_step w m s) = SOME next ==>
  common_value next.receipts w /\ next.prior_cases = s.live_cases /\
  next.prior_scope = s.live_scope /\
  (!r. MEM r next.receipts <=> MEM r m.receipts \/ MEM r s.live_cases)
Proof
  strip_tac >> qpat_x_assum `SND _ = SOME _` mp_tac >> simp[checked_step_exact] >>
  rw[] >> gvs[advance_state_def,archive_proof_invariant,archive_exact]
QED

Theorem via_or_direct_with_available_repairs:
  common_value m.receipts w /\ SND (checked_step w m middle) = SOME next /\
  ready w m last /\ ready w next last /\ arrived w m last /\ arrived w next last ==>
   (IS_SOME (SND (checked_step w m last)) <=> IS_SOME (SND (checked_step w next last)))
Proof
  strip_tac >> `common_value next.receipts w` by metis_tac[successful_step_keeps_witness] >>
  simp[checked_step_exact] >> rw[]
QED

(* The provider can disappear while the library still has exactly the proof
   needed at the closing clock. Requesting the same premise afresh therefore
   changes whether two transports with identical target predicates can finish. *)
Definition demo_scope_def:
  demo_scope h l (cases:(num # num list) list) = cut_scope 5 3 11 h 1 l 11 0
    (MAP (\r. (FST r,l)) cases) (MAP FST cases) (MAP FST cases)
End

Definition demo_state_def:
  demo_state = <| prior_scope := demo_scope 70 1 [(11,[9])] ; prior_cases := [(11,[9])] ;
                  receipts := [(11,[9])] |>
End

Definition demo_stage_def:
  demo_stage program h l cases online = <| policy := program ; statements := [] ;
    bindings := (\i. NONE) ; issued_scope := demo_scope h l cases ; target_cases := cases ;
    live_scope := demo_scope h l cases ; live_cases := cases ;
    provider := (\req. online) ; replay_ok := T |>
End

fun run_examples () =
  simp[LET_THM,authored_route_def,checked_step_exact,ready_def,arrived_def,requests_def,
       advance_state_def,demo_stage_def,demo_state_def,demo_scope_def,cut_scope_def,
       compiled_transport_adequacy,transport_scoped_def,lower_transport_def,witness_support_def,
       denote_transport_def,case_row_def,safe_index_def,field_frame_def,rank_frame_def,
       common_value_def,transport_debt_def,transport_archive_def,continue_transport_def,
       donor_def,allowed_donor_def,selected_ids_def,offers_donor_def,explicit_hole,identity_donor] >>
  rpt (CHANGED_TAC (EVAL_TAC >> simp[]));

Theorem offline_carry_and_reattest_differ:
  let unchanged = [(11n,[9n])] in
  let inherit = TAdd (TLit 1) (TCase 0) in
  let ask = TLit 0 in
  let via = demo_stage ask 71 2 unchanged T in
  let dst = demo_stage inherit 72 3 unchanged F in
  let force = demo_stage ask 72 3 unchanged F in
    IS_SOME (SND (authored_route 9 demo_state [via;dst])) /\
    FST (authored_route 9 demo_state [via;dst]) = [(demo_scope 71 2 unchanged,unchanged)] /\
    SND (authored_route 9 demo_state [via;force]) = NONE /\
    FST (authored_route 9 demo_state [via;force]) =
      [(demo_scope 71 2 unchanged,unchanged);(demo_scope 72 3 unchanged,unchanged)]
Proof
  run_examples()
QED

(* The branch that met the new case can recover it after culling, while
   jumping to the same last cut directly needs a provider that is now offline. *)
Theorem offline_return_depends_on_path:
  let old = [(11n,[9n])] in
  let grown = old ++ [(13,[7;9])] in
  let via = demo_stage (TAdd (TLit 1) (TCase 0)) 71 2 grown T in
  let cull = demo_stage (TLit 12) 72 3 old F in
  let back = demo_stage (TIf (TCase 1) (TLit 12) (TLit 14)) 73 4 grown F in
    IS_SOME (SND (authored_route 9 demo_state [via;cull;back])) /\
    FST (authored_route 9 demo_state [via;cull;back]) = [(demo_scope 71 2 grown,[(13,[7;9])])] /\
    authored_route 9 demo_state [back] = ([(demo_scope 73 4 grown,[(13,[7;9])])],NONE)
Proof
  run_examples()
QED

val _ = List.app (fn (name,th) => if null (hyp th) then () else raise Fail name)
  (DB.thms "authoredRoute");
