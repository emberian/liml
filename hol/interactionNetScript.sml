Theory interactionNet
Ancestors arithmetic list pair option

(* A slot belongs to one sink. A provider may be mounted again after an
   intervening disconnect, so its name alone cannot identify a connection. *)
Datatype:
  iroute = IRoute num num num num num
End

Datatype:
  iresponse = IResponse iroute num ('a option)
End

Datatype:
  icell = <| iepoch : num; ibirth : num; ipeer : num option; icursor : num option;
             ivalue : 'a option |>
End

Definition ikey_def:
  ikey (IRoute provider sink slot epoch origin) = (sink,slot)
End

Definition iorigin_def:
  iorigin (IResponse route cursor payload) = route
End

Definition iadmits_def:
  iadmits permitted (cell : 'a icell) (IResponse (IRoute provider sink slot epoch origin) cursor (payload : 'a option)) =
    (permitted /\ cell.ipeer = SOME provider /\ cell.iepoch = epoch /\ cell.ibirth = origin /\
     (case cell.icursor of NONE => T | SOME prior => prior < cursor))
End

Definition iinstall_def:
  iinstall origin peer cell = <| iepoch := SUC cell.iepoch; ibirth := origin; ipeer := peer;
                          icursor := NONE; ivalue := NONE |>
End

(* NONE is an invalidation. Its cursor still advances. *)
Definition ireceive_def:
  ireceive permitted cell (IResponse route cursor payload) =
    if iadmits permitted cell (IResponse route cursor payload)
    then cell with <| icursor := SOME cursor; ivalue := payload |>
    else cell
End

Definition iwrite_def:
  iwrite key value board q = if q = key then value else board q
End

Definition irewire_def:
  irewire key origin peer board = iwrite key (iinstall origin peer (board key)) board
End

Definition ideliver_def:
  ideliver grant board msg =
    let r = iorigin msg; k = ikey r in
    iwrite k (ireceive (grant r) (board k) msg) board
End

Theorem iwrite_same[simp]:
  iwrite k (board k) board = board
Proof
  simp[FUN_EQ_THM,iwrite_def] >> metis_tac[]
QED

Theorem ireceive_epoch[simp]:
  (ireceive allow cell msg).iepoch = cell.iepoch
Proof
  Cases_on `msg` >> simp[ireceive_def] >> rw[]
QED

Theorem ideliver_epoch[simp]:
  (ideliver grant board msg k).iepoch = (board k).iepoch
Proof
  simp[ideliver_def,iwrite_def] >> rw[]
QED

Theorem irewire_epochs:
  (irewire key origin peer board k).iepoch =
  if k = key then SUC (board k).iepoch else (board k).iepoch
Proof
  rw[irewire_def,iwrite_def,iinstall_def]
QED

Theorem denied_or_old_cursor:
  (~permit \/ (?last. cell.icursor = SOME last /\ n <= last)) ==>
  ireceive permit cell (IResponse (IRoute p s k e birth) n value) = cell
Proof
  strip_tac >> fs[ireceive_def,iadmits_def] >> rw[] >> fs[]
QED

Theorem invalidate_advances_watermark:
  iadmits allow cell (IResponse r n NONE) ==>
  ireceive allow cell (IResponse r n NONE) =
      cell with <| icursor := SOME n; ivalue := NONE |>
Proof
  strip_tac >> simp[ireceive_def]
QED

Theorem ideliver_other_slot:
  k <> ikey (iorigin msg) ==> ideliver grant board msg k = board k
Proof
  strip_tac >> simp[ideliver_def,iwrite_def]
QED

(* This commutation concerns routed slot contents and watermarks. Two
   callbacks on one node may observe different intermediate slots. FIFO
   emission order and application side effects are handled separately. *)
Theorem idisjoint_slot_deliveries_commute:
  ikey (iorigin m) <> ikey (iorigin n) ==>
  ideliver g (ideliver h board n) m = ideliver h (ideliver g board m) n
Proof
  rw[FUN_EQ_THM,ideliver_def,iwrite_def] >> metis_tac[]
QED

Datatype:
  ioperation = IBind (num # num) num (num option) | IMail ('a iresponse)
End

Definition iupdate_def:
  iupdate g board (IBind k origin peer) = irewire k origin peer board /\
  iupdate g board (IMail msg) = ideliver g board msg
End

Theorem iupdate_epoch_monotone:
  (board k).iepoch <= (iupdate g board opn k).iepoch
Proof
  Cases_on `opn` >> simp[iupdate_def,irewire_epochs] >> rw[]
QED

Theorem ihistory_epoch_monotone:
  !ops board. (board k).iepoch <= (FOLDL (iupdate g) board ops k).iepoch
Proof
  Induct >> simp[] >> metis_tac[iupdate_epoch_monotone,LESS_EQ_TRANS]
QED

Theorem expired_epoch_inert:
  e < (board (s,k)).iepoch ==>
  ideliver g board (IResponse (IRoute p s k e birth) n v) = board
Proof
  simp[ideliver_def,iorigin_def,ikey_def,ireceive_def,iadmits_def] >> rw[]
QED

(* Even reconnecting the same old provider and replaying intervening mail
   cannot resurrect an envelope from before the binding change. *)
Theorem replaced_route_never_reappears:
  e <= (board (s,k)).iepoch ==>
  let b = FOLDL (iupdate grant) (irewire (s,k) origin new_peer board) later in
  ideliver grant' b (IResponse (IRoute p s k e birth) n v) = b
Proof
  strip_tac >> simp[] >> irule expired_epoch_inert >>
  irule LESS_LESS_EQ_TRANS >>
  qexists_tac `(irewire (s,k) origin new_peer board (s,k)).iepoch` >>
  conj_tac >- simp[irewire_epochs] >> irule ihistory_epoch_monotone
QED

(* The callback sees a just-updated board. Its new invitations enter the
   deferred FIFO; a rejected envelope cannot invoke it or alter app state. *)
Definition idata_def:
  idata (IResponse r n value) = value
End

Definition iroute_one_def:
  iroute_one isevent grant react (board,app) msg =
    let r = iorigin msg; k = ikey r in
    if iadmits (grant r) (board k) msg then
      let b = ideliver grant board msg in
      if ~isevent r /\ (board k).ivalue = idata msg then ((b,app),[])
      else react (b,app) msg
    else ((board,app),[])
End

Theorem stale_response_no_reaction:
  e < (board (s,k)).iepoch ==>
  iroute_one isevent grant react (board,app) (IResponse (IRoute p s k e birth) n v) =
    ((board,app),[])
Proof
  simp[iroute_one_def,iorigin_def,ikey_def,iadmits_def] >> rw[]
QED

Theorem revoked_response_no_reaction:
  ~grant (iorigin msg) ==>
  iroute_one isevent grant react (board,app) msg = ((board,app),[])
Proof
  Cases_on `msg` >> rename1 `IResponse r n v` >> Cases_on `r` >>
      simp[iroute_one_def,iorigin_def,iadmits_def]
QED

(* One turn freezes the input FIFO at entry. The state of a suspended turn
   consists of the machine, its remaining input and the entire deferred FIFO.
   Running the tail with a new grant is allowed. *)
Datatype:
  iwindow = IWindow 's ('m list) ('m list)
End

Definition iwindow_step_def:
  iwindow_step f (IWindow s [] out) = IWindow s [] out /\
  iwindow_step f (IWindow s (m::ms) out) =
    let (s',fresh) = f s m in IWindow s' ms (out ++ fresh)
End

Definition iwindow_run_def:
  iwindow_run 0 f w = w /\
  iwindow_run (SUC n) f w = iwindow_run n f (iwindow_step f w)
End

Definition iwindow_next_def:
  iwindow_next (IWindow s rem out) =
    if NULL rem then SOME (IWindow s out []) else NONE
End

Theorem irun_suspend_resume:
  !n m w. iwindow_run (n+m) f w = iwindow_run m f (iwindow_run n f w)
Proof
  Induct >> simp[iwindow_run_def,arithmeticTheory.ADD] >> metis_tac[ADD_COMM]
QED

Theorem iwindow_drained_stable[simp]:
  !n s out. iwindow_run n f (IWindow s [] out) = IWindow s [] out
Proof
  Induct >> simp[iwindow_run_def,iwindow_step_def]
QED

Theorem iwindow_deferred_fifo:
  !ms s pre. ?s' fresh.
    iwindow_run (LENGTH ms) f (IWindow s ms pre) = IWindow s' [] (pre ++ fresh)
Proof
  Induct >> simp[iwindow_run_def,iwindow_step_def] >> rpt gen_tac >>
  Cases_on `f s h` >> simp[] >> metis_tac[APPEND_ASSOC]
QED

Theorem stale_envelope_consumed_without_emitting:
  e < (board (s,k)).iepoch ==>
  iwindow_step (iroute_one isevent g react)
    (IWindow (board,app) (IResponse (IRoute p s k e birth) n v :: tail) emitted) =
      IWindow (board,app) tail emitted
Proof
  strip_tac >> simp[iwindow_step_def,stale_response_no_reaction]
QED

Definition ibound_def:
  ibound (s,k) cell =
    OPTION_MAP (\p. IRoute p s k cell.iepoch cell.ibirth) cell.ipeer
End

(* 0 discards the envelope, 1 advances only the cursor, and 2 also reacts.
   For event ports every fresh envelope reacts. For state signals the host
   compares old and arriving typed payloads, including invalidations. *)
Definition iplan_def:
  iplan (bound : iroute option) incoming allowed prior (cursor:num) reacts =
    if bound = SOME incoming /\ allowed /\
       (case prior of NONE => T | SOME last => last < cursor)
    then if reacts then 2n else 1 else 0
End

Theorem iplan_matches_admission:
  iplan (ibound (s,k) cell) (IRoute p s k e origin) allowed cell.icursor n reacts =
   (if iadmits allowed cell (IResponse (IRoute p s k e origin) n payload)
    then if reacts then 2 else 1 else 0)
Proof
  Cases_on `cell.ipeer` >> simp[ibound_def,iplan_def,iadmits_def,AC CONJ_ASSOC CONJ_COMM]
QED

Theorem iroute_one_by_plan:
  let m = IResponse (IRoute p s k e birth) n payload;
      r = iorigin m; b = ideliver g board m;
      act = (event r \/ (board (s,k)).ivalue <> payload);
      decision = iplan (ibound (s,k) (board (s,k))) r (g r)
                       (board (s,k)).icursor n act in
  iroute_one event g react (board,app) m =
      if decision = 0 then ((board,app),[]) else
      if decision = 1 then ((b,app),[]) else react (b,app) m
Proof
  Cases_on `(board (s,k)).ipeer` >>
  simp[iroute_one_def,iorigin_def,ikey_def,idata_def,iplan_def,ibound_def,iadmits_def,AC CONJ_ASSOC CONJ_COMM] >>
  rw[] >> gvs[AllCaseEqs()] >> metis_tac[]
QED

Theorem other_fork_cannot_deliver:
  (board (s,k)).ibirth <> birth ==>
  iroute_one event g react (board,app) (IResponse (IRoute p s k e birth) n v) =
    ((board,app),[])
Proof
  strip_tac >> simp[iroute_one_def,iorigin_def,ikey_def,iadmits_def]
QED

Definition iround_def:
  iround f (s,ms) =
    case iwindow_run (LENGTH ms) f (IWindow s ms []) of
      IWindow s' rest next => (s',next)
End

Theorem whole_turn_preserves_deferred_work:
  !s ms. case iround f (s,ms) of (s',next) =>
    iwindow_run (LENGTH ms) f (IWindow s ms []) = IWindow s' [] next
Proof
  rpt gen_tac >>
  `?s' fresh. iwindow_run (LENGTH ms) f (IWindow s ms []) = IWindow s' [] fresh`
    by metis_tac[iwindow_deferred_fifo] >> simp[iround_def]
QED

(* Each element supplies the grant policy/handler for one complete turn.
   The state between turns is exactly (machine, pending FIFO). A restored
   receiver may use its own grant for every turn after the snapshot. *)
Theorem round_boundary_resume:
  FOLDL (\st f. iround f st) st (before ++ after) =
  FOLDL (\st f. iround f st) (FOLDL (\st f. iround f st) st before) after
Proof
  qid_spec_tac `st` >> Induct_on `before` >> simp[]
QED

(* Some reactions, e.g. selecting a live provider, edit the graph themselves.
   A host that only uses the kernel's edits to change bindings discharges this
   premise even when it rebinds many slots during one reaction. *)
Definition iepoch_safe_def:
  iepoch_safe f <=> !board app msg board' app' fresh.
    f (board,app) msg = ((board',app'),fresh) ==>
    !k. (board k).iepoch <= (board' k).iepoch
End

Theorem routing_preserves_epoch_safe:
  iepoch_safe react ==> iepoch_safe (iroute_one mode grant react)
Proof
  rw[iepoch_safe_def] >>
  fs[iroute_one_def,AllCaseEqs()] >> gvs[] >>
  `(ideliver grant board msg k).iepoch <= (board' k).iepoch` by metis_tac[] >> fs[]
QED

Theorem draining_window_epochs:
  !n b app ms out b' app' rest next.
    iepoch_safe f /\
    iwindow_run n f (IWindow (b,app) ms out) = IWindow (b',app') rest next ==>
    !k. (b k).iepoch <= (b' k).iepoch
Proof
  Induct >- simp[iwindow_run_def] >> rpt gen_tac >>
  Cases_on `ms` >- simp[iwindow_run_def,iwindow_step_def] >>
  Cases_on `f (b,app) h` >> Cases_on `q` >>
  simp[iwindow_run_def,iwindow_step_def] >>
  metis_tac[iepoch_safe_def,LESS_EQ_TRANS]
QED

Theorem obsolete_after_reactive_prefix:
  iepoch_safe react /\ e < (b (s,k)).iepoch /\
  iwindow_run ticks (iroute_one mode grant react) (IWindow (b,app) ms out) =
     IWindow (b',app') (IResponse (IRoute p s k e birth) cursor value :: tail) emitted ==>
  iwindow_step (iroute_one mode next_grant react)
     (IWindow (b',app') (IResponse (IRoute p s k e birth) cursor value :: tail) emitted) =
     IWindow (b',app') tail emitted
Proof
  strip_tac >> irule stale_envelope_consumed_without_emitting >>
  metis_tac[draining_window_epochs,routing_preserves_epoch_safe,LESS_LESS_EQ_TRANS]
QED
