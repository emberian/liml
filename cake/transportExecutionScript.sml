Theory transportExecution
Ancestors
  vatWire witnessScope witnessTransport witnessHole commonWitness list pair option

(* The resident can deliberately refresh an admissible row. Its selection
   filters receipts already eligible under the owner's provenance policy.
   The mask comes from command 16, in the target's order. *)
Definition uncarried_def:
  uncarried [] (rows:(num # num list) list) = [] /\
  uncarried (b::bs) [] = [] /\
  uncarried (b::bs) (r::rs) =
    if b = 0n then r :: uncarried bs rs else uncarried bs rs
End

Theorem wire_mask_recovers_debt:
  !rows. uncarried (transport_mask archive rows) rows = transport_debt archive rows
Proof
  Induct >> simp[uncarried_def,transport_mask_def,transport_debt_def] >>
  rw[] >> fs[uncarried_def,transport_mask_def,transport_debt_def]
QED

(* A hop has a planning cut and a delivery cut. 'replayed' reports the
   owner's replay of the assembled destination proof for the fixed value.
   The trace records requested batches, even when delivery fails. An empty
   delta needs no remote request. 'keep' can retain the destination only
   or retain every certified case seen so far. *)
Definition transport_turn_def:
  transport_turn replayed select keep w state ((issued,rows),(live,current)) =
    let eligible = FILTER (select issued rows) state in
    case vat_wire (transport_packet w eligible rows) of
      1::bits =>
        let debt = uncarried bits rows in
        let sends = if debt = [] then [] else [(issued,debt)] in
        let admitted = (replayed (issued,rows) w /\
          vat_wire (common_packet w (scope_words issued rows)
                      (scope_words live current) current) = [1;0]) in
          (sends,if admitted then SOME (keep state rows) else NONE)
    | _ => ([],NONE)
End

Theorem destination_packet_exact:
  (vat_wire (common_packet w (scope_words issued rows) (scope_words live current) current) =
   [1;0]) <=>
  issued = live /\ rows = current /\ rows <> [] /\ common_value rows w
Proof
  simp[native_common_witness_iff,scope_words_injective,GSYM common_value_exact] >>
  metis_tac[]
QED

Theorem transport_turn_valid:
  common_value (FILTER (select issued rows) state) w ==>
    transport_turn replayed select keep w state ((issued,rows),(live,current)) =
      (if transport_debt (FILTER (select issued rows) state) rows = [] then []
       else [(issued,transport_debt (FILTER (select issued rows) state) rows)],
       if replayed (issued,rows) w /\ issued = live /\ rows = current /\
          rows <> [] /\ common_value rows w then SOME (keep state rows) else NONE)
Proof
  simp[transport_turn_def,LET_THM,wire_transport,wire_mask_recovers_debt,destination_packet_exact]
QED

Theorem selected_receipts_sound:
  common_value state w ==> common_value (FILTER select state) w
Proof
  simp[common_value_exact,MEM_FILTER] >> metis_tac[]
QED

Theorem exact_live_repair:
  common_value state w ==>
  (IS_SOME (SND (transport_turn replayed select keep w state
     ((issued,rows),(live,current)))) <=>
    replayed (issued,rows) w /\ issued = live /\ rows = current /\ rows <> [] /\
    common_value (transport_debt (FILTER (select issued rows) state) rows) w)
Proof
  strip_tac >>
  `common_value (FILTER (select issued rows) state) w` by simp[selected_receipts_sound] >>
  simp[transport_turn_valid] >> rw[] >> fs[] >> metis_tac[fixed_witness_repair]
QED

(* The writer component keeps the observable request trace. The option
   component stops the resident after any failed replay or current-cut
   guard. The clock may change while an issued request is outstanding. *)
Definition continue_transport_def:
  continue_transport (sent,NONE) k = (sent,NONE) /\
  continue_transport (sent,SOME state) k =
    let (more,outcome) = k state in (sent ++ more,outcome)
End

Definition run_transport_def:
  run_transport replayed select keep w state [] = ([],SOME state) /\
  run_transport replayed select keep w state (checkpoint::rest) =
    continue_transport (transport_turn replayed select keep w state checkpoint)
      (\next. run_transport replayed select keep w next rest)
End

Theorem continue_transport_assoc:
  continue_transport (continue_transport step k) k' =
    continue_transport step (\a. continue_transport (k a) k')
Proof
  PairCases_on `step` >> Cases_on `step1` >> simp[continue_transport_def] >>
  Cases_on `k x` >> Cases_on `r` >> simp[continue_transport_def] >>
  Cases_on `k' x'` >> simp[continue_transport_def]
QED

Theorem resident_transport_composes:
  !steps state rest.
    run_transport replayed select keep w state (steps ++ rest) =
      continue_transport (run_transport replayed select keep w state steps)
        (\next. run_transport replayed select keep w next rest)
Proof
  Induct >> simp[run_transport_def,continue_transport_assoc,continue_transport_def] >>
  rpt gen_tac >> Cases_on `run_transport replayed select keep w state rest` >> simp[]
QED

(* Successful intermediate transport can affect the repairs required at
   the destination. Given sound carried rows, replay at the destination
   and current admission exactly determine whether its witness is usable.
   Both supported archive policies preserve the soundness assumption. *)
Theorem destination_uses_current_claim:
  common_value a w /\ common_value b w ==>
    (IS_SOME (SND (transport_turn replayed select keep w a checkpoint)) <=>
     IS_SOME (SND (transport_turn replayed select keep w b checkpoint)))
Proof
  PairCases_on `checkpoint` >>
  strip_tac >> simp[transport_turn_valid,selected_receipts_sound] >> rw[]
QED

Theorem checked_state_closed:
  (!a b. common_value a w /\ common_value b w ==> common_value (keep a b) w) /\
  common_value state w /\
  SND (transport_turn replayed select keep w state ((issued,rows),live)) = SOME next ==>
    common_value next w
Proof
  PairCases_on `live` >> strip_tac >>
  `common_value (FILTER (select issued rows) state) w` by simp[selected_receipts_sound] >>
  qpat_x_assum `SND _ = SOME _` mp_tac >> simp[transport_turn_valid] >>
  rw[] >> gvs[]
QED

Theorem supported_receipt_policies:
  common_value state w /\ common_value rows w ==>
    common_value rows w /\ common_value (transport_archive state rows) w
Proof
  simp[archive_proof_invariant]
QED

(* A successful delivery binds the assembled destination proof. Its value
   subsequently goes through the existing witness guard of the screenshot:
   another change in scope or contract invalidates this active binding. *)
Definition transported_read_def:
  transported_read replay select keep state (issued,rows) delivery now ticket w proof =
    case SND (transport_turn (\claim v. replay claim v proof) select keep w state
               ((issued,rows),delivery)) of
      NONE => NONE
    | SOME next => read_guard now (SOME ((ticket,issued,rows),w,proof))
End

Theorem transported_read_at_current_cut:
  common_value state w ==>
    (transported_read replay select keep state (issued,rows) (live,current)
       (later,used) ticket w proof = SOME result <=>
     replay (issued,rows) w proof /\ issued = live /\ rows = current /\
     issued = later /\ rows = used /\ result = w /\ rows <> [] /\
     common_value (transport_debt (FILTER (select issued rows) state) rows) w)
Proof
  strip_tac >>
  `common_value (FILTER (select issued rows) state) w` by simp[selected_receipts_sound] >>
  simp[transported_read_def,transport_turn_valid] >>
  rw[] >> fs[read_exact,GSYM common_value_exact] >> metis_tac[fixed_witness_repair]
QED

(* The middle cut exposes an otherwise invisible obligation. The direct
   and two-stage transports of witness 9 both admit the final cut. Only
   the route through cut 41 contacts the provider about case 2. *)
Theorem intermediate_request_observable:
  let start = [(1n,[9n])] in
  let mid = ([41n],[(1,[9]);(2,[8;9])]) in
  let dst = ([42n],[(1,[9])]) in
  let go = run_transport (\claim w. T) (\s cs row. T) transport_archive 9 start in
    go [(dst,dst)] = ([],SOME start) /\
    go [(mid,mid);(dst,dst)] = ([([41],[(2,[8;9])])],SOME [(1,[9]);(2,[8;9])])
Proof
  EVAL_TAC
QED

val _ = List.app (fn (name,th) => if null (hyp th) then () else raise Fail name)
  (DB.thms "transportExecution");
