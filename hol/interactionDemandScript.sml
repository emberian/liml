Theory interactionDemand
Ancestors interactionNet interactionResident interactionResidentReplay endpointCustody
          list rich_list arithmetic option pred_set

(* A hidden viewport can forget intermediate displays, but its resumed
   state must give the same answers after every future suffix. *)
Definition demand_same_def:
  demand_same step observe x y <=>
    !future. observe (FOLDL step x future) = observe (FOLDL step y future)
End

Theorem demand_same_step:
  demand_same step see x y ==> demand_same step see (step x input) (step y input)
Proof
  rw[demand_same_def] >> first_x_assum (qspec_then `input::future` mp_tac) >> simp[]
QED

Theorem demand_same_now:
  demand_same step see x y ==> see x = see y
Proof
  simp[demand_same_def] >> strip_tac >> first_x_assum (qspec_then `[]` mp_tac) >> simp[]
QED

(* On a restricted input alphabet the tests involve only eligible values;
   no property is imposed on messages that could never enter this view. *)
Theorem admitted_latest_exact:
  (!prefix last. EVERY eligible prefix /\ eligible last ==>
     demand_same step see (FOLDL step s (prefix ++ [last])) (step s last)) <=>
  (!a b. eligible a /\ eligible b ==>
     demand_same step see (step (step s a) b) (step s b))
Proof
  simp[FOLDL_APPEND] >> eq_tac
  >- (strip_tac >> rpt strip_tac >> first_x_assum (qspec_then `[a]` mp_tac) >> simp[]) >>
  strip_tac >> ho_match_mp_tac SNOC_INDUCT >> conj_tac
  >- simp[demand_same_def] >>
  simp[SNOC_APPEND,FOLDL_APPEND,EVERY_APPEND] >> metis_tac[demand_same_step,demand_same_def]
QED

(* Fixed asleep state s. It suffices to test pairs at this state, even if
   the viewport was hidden for an arbitrarily long finite history. Unlike
   consecutive-duplicate suppression, a and b may be different messages. *)
Theorem latest_signal_exactly_when_absorbing:
  (!prefix last. demand_same step see (FOLDL step s (prefix ++ [last])) (step s last)) <=>
  (!a b. demand_same step see (step (step s a) b) (step s b))
Proof
  mp_tac (Q.INST [`eligible` |-> `\x. T`] admitted_latest_exact) >> simp[]
QED

Theorem signal_replacement_recovers_last:
  !prefix last. FOLDL (\old new. new) s (prefix ++ [last]) = last
Proof simp[FOLDL_APPEND]
QED

(* The same source of fresh click occurrences, a one-word payload, and two
   indistinguishable initial offers. The second occurrence opens another
   control. Both arrivals are legal in sequence. *)
Definition demand_click_code_def:
  demand_click_code = [RRNode 10 T [(3,1,1)]; RRNode 10 T [(3,1,2)]; RRNode 11 T []]
End
Definition demand_click_def:
  demand_click = RRMsg (RRPort 10 T [(3,1)]) 3 [42]
End

Theorem repeated_event_needs_its_history:
  rr_valid demand_click_code /\
  rrt_replay demand_click_code 0 [demand_click] = RRTDone 1 /\
  rrt_replay demand_click_code 0 [demand_click;demand_click] = RRTDone 2 /\
  rr_offer demand_click_code 1 <> rr_offer demand_click_code 2
Proof EVAL_TAC
QED

(* On a live-only occurrence subscription, reopening sends no synthetic
   history. Keeping s is observationally exact for all eligible gaps iff
   each eligible event, processed from s, is a future-observational stutter. *)
Theorem live_only_exactly_when_stuttering:
  (!gap. EVERY eligible gap ==> demand_same step see (FOLDL step s gap) s) <=>
  (!input. eligible input ==> demand_same step see (step s input) s)
Proof
  eq_tac
  >- (strip_tac >> rpt strip_tac >> first_x_assum (qspec_then `[input]` mp_tac) >> simp[]) >>
  strip_tac >> ho_match_mp_tac SNOC_INDUCT >> conj_tac >- simp[demand_same_def] >>
  simp[SNOC_APPEND,FOLDL_APPEND,EVERY_APPEND] >> metis_tac[demand_same_step,demand_same_def]
QED

Definition demand_interested_def:
  demand_interested grant board route <=>
    let key = ikey route; cell = board key in
    ibound key cell = SOME route /\ grant route /\ cell.ivalue = SOME T
End

Definition demand_open_def:
  demand_open grant board leases <=> EXISTS (demand_interested grant board) leases
End

Theorem open_exactly_on_live_interest:
  demand_open grant board leases <=>
    ?r. MEM r leases /\ ibound (ikey r) (board (ikey r)) = SOME r /\
        grant r /\ (board (ikey r)).ivalue = SOME T
Proof simp[demand_open_def,demand_interested_def,EXISTS_MEM,AC CONJ_ASSOC CONJ_COMM]
QED

Theorem another_interested_observer_keeps_the_provider:
  demand_open grant board (left ++ right) <=>
    demand_open grant board left \/ demand_open grant board right
Proof simp[demand_open_def,EXISTS_APPEND]
QED

(* Only a zero/nonzero interest crossing edits the data subscription. An
   already open demand gate retains its original route, cursor and residual. *)
Definition demand_synchronize_def:
  demand_synchronize k origin provider was now data =
    if was = now then data else irewire k origin (if now then SOME provider else NONE) data
End

Theorem demand_no_churn:
  demand_synchronize k origin provider was was data = data
Proof simp[demand_synchronize_def]
QED

Theorem close_reopen_invalidates_original_route:
  let key = (s,k); epoch = (data key).iepoch;
      asleep = demand_synchronize key orig p T F data;
      awake = demand_synchronize key dest p F T asleep in
    (awake key).iepoch = epoch + 2 /\
    ibound key (awake key) = SOME (IRoute p s k (epoch+2) dest) /\
    iroute_one event grant react (awake,app) (IResponse (IRoute p s k epoch old) n v) =
        ((awake,app),[])
Proof
  simp[demand_synchronize_def,irewire_def,iwrite_def,iinstall_def,ibound_def,
       arithmeticTheory.ADD_CLAUSES,iroute_one_def,iadmits_def,iorigin_def,ikey_def]
QED

(* Reattaching to a signal reads the provider's latest retained revision.
   An unpublished source and an event source each supply an empty batch.
   The revision belongs to the producer and is independent of the catch-up
   route epoch. Admission still uses the receiver's grant at delivery. *)
Definition demand_latch_def:
  demand_latch event revision value handle =
    if event \/ revision = 0 then [] else [IResponse handle revision value]
End

Theorem event_wake_is_live_only:
  demand_latch T revision value handle = []
Proof simp[demand_latch_def]
QED

Theorem admitted_signal_recovers_latest:
  0 < rev ==>
  let key = (s,k); ready = demand_synchronize key origin p F T data;
      handle = IRoute p s k (SUC (data key).iepoch) origin in
    demand_latch F rev v handle = [IResponse handle rev v] /\
    let result = ideliver grant ready (IResponse handle rev v) key in
      (result.icursor,result.ivalue) =
      if grant handle then (SOME rev,v) else (NONE,NONE)
Proof
  strip_tac >> simp[demand_synchronize_def,demand_latch_def,ideliver_def,irewire_def,
    iwrite_def,iinstall_def,ikey_def,iorigin_def,ireceive_def,iadmits_def] >> rw[]
QED

(* A site with an epoch-bearing endpoint authority can also ask whether the
   captured authority cut is still continuous. The ordinary grant callback
   exposes only the current decision. The epoch-aware predicate is opt-in. *)
Definition demand_at_custody_cut_def:
  demand_at_custody_cut cust endpoint captured permit route <=>
    ec_stamp cust (endpoint route) = captured route /\ permit route
End

Theorem unchanged_custody_and_binding_exact:
  ec_run live delta turns custody = SOME after ==>
  (demand_open (demand_at_custody_cut after endpoint (\r. ec_stamp custody (endpoint r)) permit)
               board leases <=>
    ?r. MEM r leases /\ demand_interested permit board r /\ endpoint r NOTIN ec_footprint turns)
Proof
  strip_tac >> simp[demand_open_def,EXISTS_MEM,demand_interested_def,demand_at_custody_cut_def] >>
  metis_tac[ec_epoch_unchanged]
QED

(* For a source with stronger path-dependent admission, a cache can merge
   exactly those histories whose resulting resident states have the same
   observations under every continuation. The reverse direction is an
   existence result; a proposed executable summary still needs its decoder. *)
Theorem demand_summary_fibers:
  (?wake. !history. admissible history ==>
       demand_same step see (wake (cache history)) (FOLDL step s history)) <=>
  (!a b. admissible a /\ admissible b /\ cache a = cache b ==>
       demand_same step see (FOLDL step s a) (FOLDL step s b))
Proof
  eq_tac >- (rw[demand_same_def] >> metis_tac[]) >>
  strip_tac >> qexists_tac `\key. FOLDL step s (@row. admissible row /\ cache row = key)` >>
  rpt strip_tac >> simp[] >> first_x_assum irule >> simp[] >>
  SELECT_ELIM_TAC >> metis_tac[]
QED

(* The host checks the actual data binding when open. While detached it
   checks the exact route that _rebind would allocate, including origin. *)
Definition demand_data_route_def:
  demand_data_route origin p (s,k) cell =
    case ibound (s,k) cell of SOME r => r | NONE => IRoute p s k (SUC cell.iepoch) origin
End

Definition demand_wanted_def:
  demand_wanted grant board interests data_route <=>
    demand_open grant board interests /\ grant data_route
End

Theorem wanted_exactly_on_two_live_grants:
  demand_wanted grant board interests data_route <=>
  grant data_route /\ ?r. MEM r interests /\ ibound (ikey r) (board (ikey r)) = SOME r /\
    grant r /\ (board (ikey r)).ivalue = SOME T
Proof simp[demand_wanted_def,open_exactly_on_live_interest,AC CONJ_COMM CONJ_ASSOC]
QED

Theorem prospective_route_is_exact:
  cell.ipeer = NONE ==>
  ibound (s,k) (iinstall origin (SOME p) cell) = SOME (demand_data_route origin p (s,k) cell)
Proof strip_tac >> simp[ibound_def,iinstall_def,demand_data_route_def]
QED

Theorem whole_gate_at_custody_cut:
  ec_run live delta turns custody = SOME after ==>
  (demand_wanted (demand_at_custody_cut after ep (\r. ec_stamp custody (ep r)) permit)
                 board leases data_route <=>
   permit data_route /\ ep data_route NOTIN ec_footprint turns /\
   ?r. MEM r leases /\ demand_interested permit board r /\ ep r NOTIN ec_footprint turns)
Proof
  strip_tac >>
  `demand_open (demand_at_custody_cut after ep (\r. ec_stamp custody (ep r)) permit) board leases <=>
   ?r. MEM r leases /\ demand_interested permit board r /\ ep r NOTIN ec_footprint turns`
      by metis_tac[unchanged_custody_and_binding_exact] >>
  `ec_stamp after (ep data_route) = ec_stamp custody (ep data_route) <=>
    ep data_route NOTIN ec_footprint turns` by metis_tac[ec_epoch_unchanged] >>
  simp[demand_wanted_def,demand_at_custody_cut_def,AC CONJ_COMM CONJ_ASSOC]
QED

(* A named child detaches its inherited data binding locally, then evaluates
   its own leases. Its installation and any resulting producer registration
   concern the child's branch. Ordinary signal subscribers have their own
   independent routes. *)
Theorem forked_demand_screen:
  let key = (s,k); inherited = IRoute p s k (parent key).iepoch old;
      closed = irewire key child NONE parent;
      prospective = demand_data_route child p key (closed key);
      wanted = demand_wanted grants interests leases prospective;
      child_board = demand_synchronize key child p F wanted closed in
    (ibound key (child_board key) = if wanted then SOME prospective else NONE) /\
    iroute_one mode grants react (child_board,app) (IResponse inherited cursor value) =
       ((child_board,app),[])
Proof
  simp[LET_THM,demand_synchronize_def,demand_data_route_def,irewire_def,iwrite_def,
       ibound_def,iinstall_def] >>
  BasicProvers.every_case_tac >> simp[iroute_one_def,iadmits_def,ikey_def,iorigin_def,
       ibound_def,iwrite_def,iinstall_def] >> gvs[]
QED
