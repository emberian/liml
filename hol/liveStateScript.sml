Theory liveState
Ancestors arithmetic list pair option combin alist interactionNet regraftGuard endpointCustody

(* The state a long-lived worker keeps between calls, and the one function
   that advances it on a packet of naturals. The board, grant law, guarded
   targets and custody heads are stored as association lists. The theorems
   below relate every call sequence to the function-level models in
   interactionNet, regraftGuard and endpointCustody.

   The first argument of every operation is `lax`. The shipped worker passes
   F. A second, test-only program passes T and thereby accepts every check;
   no theorem below says anything about it. *)

Definition aset_def:
  aset k v [] = [(k,v)] /\
  aset k v ((q,w)::rest) = if q = k then (k,v)::rest else (q,w)::aset k v rest
End

Theorem ALOOKUP_aset[simp]:
  !al k v q. ALOOKUP (aset k v al) q = if q = k then SOME v else ALOOKUP al q
Proof
  Induct >- rw[aset_def] >> Cases >> rw[aset_def] >> rw[] >> gvs[]
QED

Datatype:
  ws = <| wnet : ((num # num) # (num list) icell) list;
          wlaw : (num # (num # bool)) list;
          wobj : (num # (num # num list)) list;
          wown : (num # (num list) ec_head) list |>
End

Definition ws_init_def:
  ws_init = <| wnet := []; wlaw := []; wobj := []; wown := [] |>
End

Definition icell0_def:
  icell0 = <| iepoch := 0; ibirth := 0; ipeer := NONE; icursor := NONE; ivalue := NONE |>
End

Definition board_of_def:
  board_of net k = case ALOOKUP net k of NONE => icell0 | SOME c => c
End

(* Every name is granted until its first edit. *)
Definition law_of_def:
  law_of laws (g:num) = case ALOOKUP laws g of NONE => (0n,T) | SOME l => l
End

Definition obj_of_def:
  obj_of objs (k:num) = case ALOOKUP objs k of NONE => (0n,[]:num list) | SOME v => v
End

(* Wire forms of optional fields. *)
Definition wopt_def:
  wopt (h:num) x = if h = 0 then NONE else SOME x
End

Definition wcur_def:
  wcur (c:num) = if c = 0 then NONE else SOME (c - 1)
End

Definition ecur_def:
  ecur NONE = 0n /\ ecur (SOME i) = SUC i
End

Definition ebit_def:
  ebit b = if b then 1n else 0
End

Definition wcell_def:
  wcell c =
    [c.iepoch; c.ibirth] ++
    (case c.ipeer of NONE => [0;0] | SOME p => [1;p]) ++ [ecur c.icursor] ++
    (case c.ivalue of NONE => [0] | SOME (v:num list) => 1::v)
End

(* 1: rebind one input slot. The reply carries the new epoch. *)
Definition ws_bind_def:
  ws_bind st args =
    case args of
      [s;k;origin;h;p] =>
        (st with wnet := aset (s,k) (iinstall origin (wopt h p) (board_of st.wnet (s,k))) st.wnet,
         [1n; SUC (board_of st.wnet (s,k)).iepoch])
    | _ => (st,[2])
End

(* 2: one addressed envelope. hp is the host's own answer for this route;
   the grant law for the provider is read from the worker's table. Reply 0
   discards, 1 advances the cursor, 2 also reports a changed or event
   payload. *)
Definition ws_mail_def:
  ws_mail lax st args =
    case args of
      p::s::k::e::b::n::hp::ev::hv::value =>
        if lax \/ iadmits (hp = 1 /\ SND (law_of st.wlaw p)) (board_of st.wnet (s,k))
                          (IResponse (IRoute p s k e b) n (wopt hv value)) then
          (st with wnet :=
             aset (s,k) (board_of st.wnet (s,k) with
                           <| icursor := SOME n; ivalue := wopt hv value |>) st.wnet,
           [1n; if ev = 1 \/ (board_of st.wnet (s,k)).ivalue <> wopt hv value then 2 else 1])
        else (st,[1;0])
    | _ => (st,[2])
End

Definition ws_read_def:
  ws_read st args =
    case args of
      [s;k] => (st, 1n :: wcell (board_of st.wnet (s,k)))
    | _ => (st,[2])
End

(* 4: install a saved cell. Only a pristine slot accepts one. *)
Definition ws_restore_def:
  ws_restore lax st args =
    case args of
      s::k::e::b::h::p::c::hv::value =>
        if lax \/ board_of st.wnet (s,k) = icell0 then
          (st with wnet :=
             aset (s,k) <| iepoch := e; ibirth := b; ipeer := wopt h p; icursor := wcur c;
                           ivalue := wopt hv value |> st.wnet, [1n;1])
        else (st,[1;0])
    | _ => (st,[2])
End

(* 5, 6: edit or read the grant law of one name. *)
Definition ws_law_def:
  ws_law st args =
    case args of
      [g;en] =>
        (st with wlaw := aset g (set_policy (en = 1) (law_of st.wlaw g)) st.wlaw,
         [1n; SUC (FST (law_of st.wlaw g)); ebit (en = 1)])
    | _ => (st,[2])
End

Definition ws_lawread_def:
  ws_lawread st args =
    case args of
      [g] => (st,[1n; FST (law_of st.wlaw g); ebit (SND (law_of st.wlaw g))])
    | _ => (st,[2])
End

(* 7, 8: a guarded write under a captured token [w;a;k;e], and a read.
   Writing needs a grant that was made: a name whose law was never edited
   may be heard (request 2) but may not write. *)
Definition ws_regraft_def:
  ws_regraft lax st args =
    case args of
      g::w::a::k::e::expected::ready::replacement =>
        let d = regraft_decision [w;a;k;e] [w;a;k;FST (law_of st.wlaw g)] expected
                  (FST (obj_of st.wobj k))
                  (SND (law_of st.wlaw g) /\ 0 < FST (law_of st.wlaw g)) (ready = 1) in
        if lax \/ d = 0 then
          (st with wobj := aset k (SUC (FST (obj_of st.wobj k)),replacement) st.wobj,
           [1n;0;SUC (FST (obj_of st.wobj k))])
        else (st,[1;d;FST (obj_of st.wobj k)])
    | _ => (st,[2])
End

Definition ws_objread_def:
  ws_objread st args =
    case args of
      [k] => (st, 1n :: FST (obj_of st.wobj k) :: SND (obj_of st.wobj k))
    | _ => (st,[2])
End

(* 9, 10, 11: custody. A session is a word list; the empty one is closed. *)
Definition wlive_def:
  wlive (s:num list) = (s <> [])
End

Definition wdelta_def:
  wdelta (s:num list) (input:num list) = SOME input
End

Definition wturn_def:
  wturn x actor expect (kind:num) (rest:num list) =
    <| ec_endpoint := x; ec_actor := actor; ec_expect := expect;
       ec_action := if kind = 0 then ECDelegate (HD rest) else ECAdvance rest |>
End

Definition ws_claim_def:
  ws_claim lax st args =
    case args of
      x::owner::session =>
        if lax \/ ALOOKUP st.wown x = NONE then
          (st with wown :=
             aset x <| ec_owner := owner; ec_epoch := 0; ec_session := session |> st.wown,
           [1n;1])
        else (st,[1;0])
    | _ => (st,[2])
End

Definition ws_turn_def:
  ws_turn lax st args =
    case args of
      x::actor::expect::kind::rest =>
        if (kind = 0 /\ LENGTH rest <> 1) \/ 1 < kind then (st,[2n]) else
        (case ALOOKUP st.wown x of
           NONE => (st,[1;0])
         | SOME hd =>
             if lax \/ (wlive hd.ec_session /\ actor = hd.ec_owner /\ expect = hd.ec_epoch) then
               (st with wown :=
                  aset x <| ec_owner := if kind = 0 then HD rest else hd.ec_owner;
                            ec_epoch := SUC hd.ec_epoch;
                            ec_session := if kind = 0 then hd.ec_session else rest |> st.wown,
                [1;1;SUC hd.ec_epoch])
             else (st,[1;0]))
    | _ => (st,[2])
End

Definition ws_ownread_def:
  ws_ownread st args =
    case args of
      [x] => (case ALOOKUP st.wown x of
                NONE => (st,[1n;0])
              | SOME hd => (st, 1::1::hd.ec_owner::hd.ec_epoch::hd.ec_session))
    | _ => (st,[2])
End

(* ---- Images ----
   A saved item is one of four requests that install a cell, a law, a guarded
   target or a custody head. Each is accepted only where nothing has happened
   yet: an unbound slot, a name whose law was never edited, a target that was
   never written, an unclaimed endpoint. Request 13 answers with every item
   of the current state; request 14 installs a list of items. *)
Definition ws_lawset_def:
  ws_lawset lax st args =
    case args of
      [g;e;en] =>
        if lax \/ law_of st.wlaw g = (0,T) then
          (st with wlaw := aset g (e, en = 1n) st.wlaw, [1n;1])
        else (st,[1;0])
    | _ => (st,[2])
End

Definition ws_objset_def:
  ws_objset lax st args =
    case args of
      k::v::words =>
        if lax \/ obj_of st.wobj k = (0,[]) then
          (st with wobj := aset k (v,words) st.wobj, [1n;1])
        else (st,[1;0])
    | _ => (st,[2])
End

Definition ws_ownset_def:
  ws_ownset lax st args =
    case args of
      x::owner::e::session =>
        if lax \/ ALOOKUP st.wown x = NONE then
          (st with wown :=
             aset x <| ec_owner := owner; ec_epoch := e; ec_session := session |> st.wown,
           [1n;1])
        else (st,[1;0])
    | _ => (st,[2])
End

Definition ws_install_def:
  ws_install lax st xs =
    case xs of
      [] => (st,[2n])
    | cmd::args =>
        if cmd = 4n then ws_restore lax st args else
        if cmd = 15 then ws_lawset lax st args else
        if cmd = 16 then ws_objset lax st args else
        if cmd = 17 then ws_ownset lax st args else (st,[2])
End

(* The second component counts the items that were not installed. *)
Definition ws_load_def:
  ws_load lax st [] = (st,0n) /\
  ws_load lax st (r::rs) =
    let p = ws_install lax st r in
    let q = ws_load lax (FST p) rs in
      (FST q, if SND p = [1n;1] then SND q else SUC (SND q))
End

(* A list of packets as one packet: each is preceded by its length. *)
Definition ws_frame_def:
  ws_frame [] = [] /\
  ws_frame ((r:num list)::rs) = LENGTH r :: (r ++ ws_frame rs)
End

(* The first n words of a packet and the rest. *)
Definition ws_cut_def:
  ws_cut (n:num) (xs:num list) =
    if n = 0 then ([],xs) else
    case xs of
      [] => ([],[])
    | x::t => (let p = ws_cut (n - 1) t in (x::FST p, SND p))
End

Theorem ws_cut_length:
  !xs n. LENGTH (SND (ws_cut n xs)) <= LENGTH xs
Proof
  Induct >> rw[Once ws_cut_def] >>
  first_x_assum (qspec_then `n - 1` mp_tac) >> simp[]
QED

Theorem ws_cut_append:
  !r rest. ws_cut (LENGTH r) (r ++ rest) = (r,rest)
Proof
  Induct >> rw[Once ws_cut_def]
QED

Definition ws_unframe_def:
  ws_unframe [] = [] /\
  ws_unframe ((n:num)::xs) = FST (ws_cut n xs) :: ws_unframe (SND (ws_cut n xs))
Termination
  WF_REL_TAC `measure LENGTH` >> rw[] >>
  irule LESS_EQ_LESS_TRANS >> qexists_tac `LENGTH xs` >> simp[ws_cut_length]
End

Definition ws_cellreq_def:
  ws_cellreq (sk:num # num, c) = 4n :: FST sk :: SND sk :: wcell c
End

Definition ws_lawreq_def:
  ws_lawreq (g:num, l:num # bool) = [15n; g; FST l; ebit (SND l)]
End

Definition ws_objreq_def:
  ws_objreq (k:num, v:num # num list) = 16n :: k :: FST v :: SND v
End

Definition ws_ownreq_def:
  ws_ownreq (x:num, h:(num list) ec_head) = 17n :: x :: h.ec_owner :: h.ec_epoch :: h.ec_session
End

Definition ws_image_def:
  ws_image st =
    MAP ws_cellreq st.wnet ++ MAP ws_lawreq st.wlaw ++
    MAP ws_objreq st.wobj ++ MAP ws_ownreq st.wown
End

Definition ws_step_def:
  ws_step lax st xs =
    case xs of
      [] => (st,[2n])
    | cmd::args =>
        if cmd = 0 then (st, if args = [] then [41;1] else [2]) else
        if cmd = 1 then ws_bind st args else
        if cmd = 2 then ws_mail lax st args else
        if cmd = 3 then ws_read st args else
        if cmd = 4 then ws_restore lax st args else
        if cmd = 5 then ws_law st args else
        if cmd = 6 then ws_lawread st args else
        if cmd = 7 then ws_regraft lax st args else
        if cmd = 8 then ws_objread st args else
        if cmd = 9 then ws_claim lax st args else
        if cmd = 10 then ws_turn lax st args else
        if cmd = 11 then ws_ownread st args else
        if cmd = 12 then (st, SND (ws_mail lax st args)) else
        if cmd = 13 then (st, if args = [] then 1 :: ws_frame (ws_image st) else [2]) else
        if cmd = 14 then (let q = ws_load lax st (ws_unframe args) in (FST q,[1;SND q]))
        else (st,[2])
End

Definition ws_exec_def:
  ws_exec lax st [] = st /\
  ws_exec lax st (xs::rest) = ws_exec lax (FST (ws_step lax st xs)) rest
End

Definition ws_run_def:
  ws_run lax st [] = [] /\
  ws_run lax st (xs::rest) =
    SND (ws_step lax st xs) :: ws_run lax (FST (ws_step lax st xs)) rest
End

(* ---- The function-level model, assembled from the existing theories ---- *)

Datatype:
  hs = <| hnet : num # num -> (num list) icell;
          hlaw : num -> num # bool;
          hobj : num -> num # num list;
          hown : num -> (num list) ec_head option |>
End

Definition ws_abs_def:
  ws_abs st = <| hnet := board_of st.wnet; hlaw := law_of st.wlaw;
                 hobj := obj_of st.wobj; hown := ALOOKUP st.wown |>
End

Definition rprov_def:
  rprov (IRoute p s k e b) = p
End

Definition hol_bind_def:
  hol_bind h args =
    case args of
      [s;k;origin;hp;p] => h with hnet := irewire (s,k) origin (wopt hp p) h.hnet
    | _ => h
End

Definition hol_mail_def:
  hol_mail h args =
    case args of
      p::s::k::e::b::n::hp::ev::hv::value =>
        h with hnet := ideliver (\r. hp = 1 /\ SND (h.hlaw (rprov r))) h.hnet
                                (IResponse (IRoute p s k e b) n (wopt hv value))
    | _ => h
End

Definition hol_restore_def:
  hol_restore h args =
    case args of
      s::k::e::b::hp::p::c::hv::value =>
        if h.hnet (s,k) = icell0 then
          h with hnet := iwrite (s,k) <| iepoch := e; ibirth := b; ipeer := wopt hp p;
                                         icursor := wcur c; ivalue := wopt hv value |> h.hnet
        else h
    | _ => h
End

Definition hol_law_def:
  hol_law h args =
    case args of
      [g;en] => h with hlaw := (g =+ set_policy (en = 1) (h.hlaw g)) h.hlaw
    | _ => h
End

Definition hol_regraft_def:
  hol_regraft h args =
    case args of
      g::w::a::k::e::expected::ready::replacement =>
        h with hobj :=
          (k =+ (\r. (FST r, FST (SND r)))
                  (regraft_step [w;a;k;e] [w;a;k;FST (h.hlaw g)] expected
                     (SND (h.hlaw g) /\ 0 < FST (h.hlaw g))
                     (ready = 1) replacement (FST (h.hobj k), SND (h.hobj k), ()))) h.hobj
    | _ => h
End

Definition hol_claim_def:
  hol_claim h args =
    case args of
      x::owner::session =>
        if h.hown x = NONE then
          h with hown := (x =+ SOME <| ec_owner := owner; ec_epoch := 0;
                                       ec_session := session |>) h.hown
        else h
    | _ => h
End

Definition hol_turn_def:
  hol_turn h args =
    case args of
      x::actor::expect::kind::rest =>
        if (kind = 0 /\ LENGTH rest <> 1) \/ 1 < kind then h else
        (case ec_step wlive wdelta (wturn x actor expect kind rest) h.hown of
           NONE => h
         | SOME own => h with hown := own)
    | _ => h
End

Definition hol_lawset_def:
  hol_lawset h args =
    case args of
      [g;e;en] => if h.hlaw g = (0,T) then h with hlaw := (g =+ (e, en = 1n)) h.hlaw else h
    | _ => h
End

Definition hol_objset_def:
  hol_objset h args =
    case args of
      k::v::words => if h.hobj k = (0,[]) then h with hobj := (k =+ (v,words)) h.hobj else h
    | _ => h
End

Definition hol_ownset_def:
  hol_ownset h args =
    case args of
      x::owner::e::session =>
        if h.hown x = NONE then
          h with hown := (x =+ SOME <| ec_owner := owner; ec_epoch := e;
                                       ec_session := session |>) h.hown
        else h
    | _ => h
End

Definition hol_install_def:
  hol_install h xs =
    case xs of
      [] => h
    | cmd::args =>
        if cmd = 4n then hol_restore h args else
        if cmd = 15 then hol_lawset h args else
        if cmd = 16 then hol_objset h args else
        if cmd = 17 then hol_ownset h args else h
End

Definition hol_step_def:
  hol_step h xs =
    case xs of
      [] => h
    | cmd::args =>
        if cmd = 1n then hol_bind h args else
        if cmd = 2 then hol_mail h args else
        if cmd = 4 then hol_restore h args else
        if cmd = 5 then hol_law h args else
        if cmd = 7 then hol_regraft h args else
        if cmd = 9 then hol_claim h args else
        if cmd = 10 then hol_turn h args else
        if cmd = 14 then FOLDL hol_install h (ws_unframe args) else h
End

(* ---- Refinement of each stored table ---- *)

Theorem board_of_aset:
  board_of (aset k c net) = iwrite k c (board_of net)
Proof
  simp[FUN_EQ_THM,board_of_def,iwrite_def] >> rw[]
QED

Theorem law_of_aset:
  law_of (aset g l laws) = (g =+ l) (law_of laws)
Proof
  simp[FUN_EQ_THM,law_of_def,APPLY_UPDATE_THM] >> rw[]
QED

Theorem obj_of_aset:
  obj_of (aset k v objs) = (k =+ v) (obj_of objs)
Proof
  simp[FUN_EQ_THM,obj_of_def,APPLY_UPDATE_THM] >> rw[]
QED

Theorem ALOOKUP_aset_fn:
  ALOOKUP (aset k v al) = (k =+ SOME v) (ALOOKUP al)
Proof
  simp[FUN_EQ_THM,APPLY_UPDATE_THM] >> rw[]
QED

Theorem admitted_receive:
  iadmits permit cell (IResponse r n payload) ==>
  cell with <| icursor := SOME n; ivalue := payload |> = ireceive permit cell (IResponse r n payload)
Proof
  simp[ireceive_def]
QED

val split = rpt (BasicProvers.TOP_CASE_TAC >> gvs[]);

Theorem ws_bind_abs:
  ws_abs (FST (ws_bind st args)) = hol_bind (ws_abs st) args
Proof
  simp[ws_bind_def,hol_bind_def] >> split >>
  simp[ws_abs_def,board_of_aset,irewire_def]
QED

Theorem ws_mail_abs:
  ws_abs (FST (ws_mail F st args)) = hol_mail (ws_abs st) args
Proof
  simp[ws_mail_def,hol_mail_def] >> split >>
  simp[ws_abs_def,board_of_aset,ideliver_def,iorigin_def,ikey_def,rprov_def,ireceive_def]
QED

Theorem ws_restore_abs:
  ws_abs (FST (ws_restore F st args)) = hol_restore (ws_abs st) args
Proof
  simp[ws_restore_def,hol_restore_def] >> split >>
  gvs[ws_abs_def,board_of_aset]
QED

Theorem ws_law_abs:
  ws_abs (FST (ws_law st args)) = hol_law (ws_abs st) args
Proof
  simp[ws_law_def,hol_law_def] >> split >> simp[ws_abs_def,law_of_aset]
QED

Theorem ws_regraft_abs:
  ws_abs (FST (ws_regraft F st args)) = hol_regraft (ws_abs st) args
Proof
  simp[ws_regraft_def,hol_regraft_def] >> split >>
  gvs[ws_abs_def,obj_of_aset,regraft_step_def] >>
  simp[theorem "hs_component_equality",FUN_EQ_THM,APPLY_UPDATE_THM] >> rw[]
QED

Theorem ws_claim_abs:
  ws_abs (FST (ws_claim F st args)) = hol_claim (ws_abs st) args
Proof
  simp[ws_claim_def,hol_claim_def] >> split >>
  gvs[ws_abs_def,ALOOKUP_aset_fn]
QED

Theorem ws_turn_abs:
  ws_abs (FST (ws_turn F st args)) = hol_turn (ws_abs st) args
Proof
  simp[ws_turn_def,hol_turn_def,ws_abs_def,ec_step_def,wturn_def] >> split >>
  gvs[ec_effect_def,wdelta_def,ALOOKUP_aset_fn,FUN_EQ_THM,APPLY_UPDATE_THM] >>
  rw[] >> gvs[ec_effect_def,wdelta_def]
QED

Theorem ws_lawset_abs:
  ws_abs (FST (ws_lawset F st args)) = hol_lawset (ws_abs st) args
Proof
  simp[ws_lawset_def,hol_lawset_def] >> split >> gvs[ws_abs_def,law_of_aset]
QED

Theorem ws_objset_abs:
  ws_abs (FST (ws_objset F st args)) = hol_objset (ws_abs st) args
Proof
  simp[ws_objset_def,hol_objset_def] >> split >> gvs[ws_abs_def,obj_of_aset]
QED

Theorem ws_ownset_abs:
  ws_abs (FST (ws_ownset F st args)) = hol_ownset (ws_abs st) args
Proof
  simp[ws_ownset_def,hol_ownset_def] >> split >> gvs[ws_abs_def,ALOOKUP_aset_fn]
QED

Theorem ws_install_abs:
  ws_abs (FST (ws_install F st xs)) = hol_install (ws_abs st) xs
Proof
  Cases_on `xs` >> simp[ws_install_def,hol_install_def] >> rw[] >>
  gvs[ws_restore_abs,ws_lawset_abs,ws_objset_abs,ws_ownset_abs]
QED

Theorem ws_load_abs:
  !rs st. ws_abs (FST (ws_load F st rs)) = FOLDL hol_install (ws_abs st) rs
Proof
  Induct >> simp[ws_load_def,ws_install_abs]
QED

Theorem ws_read_state[simp]:
  FST (ws_read st args) = st /\ FST (ws_lawread st args) = st /\
  FST (ws_objread st args) = st /\ FST (ws_ownread st args) = st
Proof
  simp[ws_read_def,ws_lawread_def,ws_objread_def,ws_ownread_def] >> split
QED

(* One call of the worker is one step of the model. *)
Theorem ws_step_abs:
  ws_abs (FST (ws_step F st xs)) = hol_step (ws_abs st) xs
Proof
  Cases_on `xs` >> simp[ws_step_def,hol_step_def] >> rw[] >>
  gvs[ws_bind_abs,ws_mail_abs,ws_restore_abs,ws_law_abs,ws_regraft_abs,ws_claim_abs,
      ws_turn_abs,ws_load_abs]
QED

(* 12 asks what 2 would answer and changes nothing. A host that must run a
   fallible reaction first can ask, react, and then send the same envelope. *)
Theorem ws_plan_agrees:
  ws_step lax st (12::args) = (st, SND (ws_step lax st (2::args)))
Proof
  simp[ws_step_def]
QED

(* Threading the state through any sequence of calls folds the model. *)
Theorem ws_threading:
  !calls st. ws_abs (ws_exec F st calls) = FOLDL hol_step (ws_abs st) calls
Proof
  Induct >> simp[ws_exec_def,ws_step_abs]
QED

(* ---- Epochs on the wire ---- *)

Theorem hol_install_epoch_monotone:
  (h.hnet key).iepoch <= ((hol_install h xs).hnet key).iepoch
Proof
  Cases_on `xs` >> simp[hol_install_def] >> rw[] >> gvs[] >>
  simp[hol_restore_def,hol_lawset_def,hol_objset_def,hol_ownset_def] >> split >>
  rw[iwrite_def] >> gvs[icell0_def]
QED

Theorem hol_load_epoch_monotone:
  !rs h. (h.hnet key).iepoch <= ((FOLDL hol_install h rs).hnet key).iepoch
Proof
  Induct >> simp[] >> metis_tac[hol_install_epoch_monotone,LESS_EQ_TRANS]
QED

Theorem hol_step_epoch_monotone:
  (h.hnet key).iepoch <= ((hol_step h xs).hnet key).iepoch
Proof
  Cases_on `xs` >> simp[hol_step_def] >> rw[hol_load_epoch_monotone] >>
  simp[hol_bind_def,hol_mail_def,hol_restore_def,hol_law_def,hol_regraft_def,
       hol_claim_def,hol_turn_def] >> split >>
  rw[irewire_epochs,iwrite_def] >> gvs[icell0_def]
QED

Theorem ws_step_epoch_monotone:
  (board_of st.wnet key).iepoch <= (board_of (FST (ws_step F st xs)).wnet key).iepoch
Proof
  `board_of st.wnet = (ws_abs st).hnet /\
   board_of (FST (ws_step F st xs)).wnet = (ws_abs (FST (ws_step F st xs))).hnet`
    by simp[ws_abs_def] >>
  asm_rewrite_tac[ws_step_abs,hol_step_epoch_monotone]
QED

Theorem ws_exec_epoch_monotone:
  !calls st. (board_of st.wnet key).iepoch <= (board_of (ws_exec F st calls).wnet key).iepoch
Proof
  Induct >> simp[ws_exec_def] >> metis_tac[ws_step_epoch_monotone,LESS_EQ_TRANS]
QED

Theorem ws_stale_mail_inert:
  e < (board_of st.wnet (s,k)).iepoch ==>
  ws_step F st (2::p::s::k::e::b::n::hp::ev::hv::value) = (st,[1;0])
Proof
  simp[ws_step_def,ws_mail_def,iadmits_def]
QED

(* After a slot is rebound, no later sequence of calls makes the worker
   accept an envelope addressed to an epoch from before the rebinding. *)
Theorem wire_replaced_route_never_reappears:
  e <= (board_of st.wnet (s,k)).iepoch /\
  st1 = ws_exec F (FST (ws_step F st [1;s;k;origin;h;q])) later ==>
  ws_step F st1 (2::p::s::k::e::b::n::hp::ev::hv::value) = (st1,[1;0])
Proof
  strip_tac >> irule ws_stale_mail_inert >>
  irule LESS_LESS_EQ_TRANS >>
  qexists_tac `(board_of (FST (ws_step F st [1;s;k;origin;h;q])).wnet (s,k)).iepoch` >>
  conj_tac
  >- simp[ws_step_def,ws_bind_def,board_of_aset,iwrite_def,iinstall_def] >>
  simp[ws_exec_epoch_monotone]
QED

(* ---- Grants on the wire ---- *)

Definition ws_edit_def:
  ws_edit g xs <=> LENGTH xs = 3 /\ HD xs = 5n /\ EL 1 xs = (g:num)
End

Definition ws_edits_def:
  ws_edits g [] = [] /\
  ws_edits g (xs::rest) =
    if ws_edit g xs then (EL 2 xs = 1n) :: ws_edits g rest else ws_edits g rest
End

(* A saved law is installed only over a law that was never edited, so it
   cannot replace one that an edit produced. *)
Theorem hol_install_law:
  h.hlaw g <> (0,T) ==> (hol_install h xs).hlaw g = h.hlaw g
Proof
  Cases_on `xs` >> simp[hol_install_def] >> rw[] >> gvs[] >>
  simp[hol_restore_def,hol_lawset_def,hol_objset_def,hol_ownset_def] >> split >>
  rw[APPLY_UPDATE_THM] >> gvs[]
QED

Theorem hol_load_law:
  !rs h. h.hlaw g <> (0,T) ==> (FOLDL hol_install h rs).hlaw g = h.hlaw g
Proof
  Induct >> simp[] >> rpt strip_tac >>
  `(hol_install h' h).hlaw g = h'.hlaw g` by simp[hol_install_law] >>
  first_x_assum (qspec_then `hol_install h' h` mp_tac) >> simp[]
QED

Theorem hol_step_law:
  h.hlaw g <> (0,T) ==>
  (hol_step h xs).hlaw g =
    if ws_edit g xs then set_policy (EL 2 xs = 1) (h.hlaw g) else h.hlaw g
Proof
  Cases_on `xs` >> simp[hol_step_def,ws_edit_def] >> rw[hol_load_law] >>
  gvs[hol_bind_def,hol_mail_def,hol_restore_def,hol_law_def,hol_regraft_def,
      hol_claim_def,hol_turn_def] >> split >>
  gvs[APPLY_UPDATE_THM]
QED

Theorem set_policy_edited[simp]:
  set_policy en l <> (0,T)
Proof
  Cases_on `l` >> simp[set_policy_def]
QED

Theorem ws_exec_law:
  !calls st. law_of st.wlaw g <> (0,T) ==>
             law_of (ws_exec F st calls).wlaw g =
             run_policy (ws_edits g calls) (law_of st.wlaw g)
Proof
  Induct >> simp[ws_exec_def,ws_edits_def,run_policy_def] >> rpt strip_tac >>
  `law_of (FST (ws_step F st h)).wlaw g = (ws_abs (FST (ws_step F st h))).hlaw g /\
   law_of st.wlaw g = (ws_abs st).hlaw g` by simp[ws_abs_def] >>
  `(ws_abs st).hlaw g <> (0,T)` by gvs[] >>
  drule hol_step_law >> disch_then (qspec_then `h` assume_tac) >>
  first_x_assum (qspec_then `FST (ws_step F st h)` mp_tac) >>
  gvs[ws_step_abs] >> rw[run_policy_def] >> gvs[]
QED

Theorem run_policy_stays_revoked:
  !edits e. ~MEM T edits ==> SND (run_policy edits (e,F)) = F
Proof
  Induct >> simp[run_policy_def,set_policy_def]
QED

(* A revoked provider is not heard again until its name is granted anew. *)
Theorem wire_revoked_provider_stays_silent:
  ~MEM T (ws_edits p later) /\
  st1 = ws_exec F (FST (ws_step F st [5;p;0])) later ==>
  ws_step F st1 (2::p::s::k::e::b::n::hp::ev::hv::value) = (st1,[1;0])
Proof
  strip_tac >>
  `law_of (FST (ws_step F st [5;p;0])).wlaw p = set_policy F (law_of st.wlaw p)` by
    simp[ws_step_def,ws_law_def,law_of_aset,APPLY_UPDATE_THM] >>
  `SND (law_of st1.wlaw p) = F` by (
    gvs[ws_exec_law] >>
    Cases_on `law_of st.wlaw p` >> simp[set_policy_def,run_policy_stays_revoked]) >>
  gvs[ws_step_def,ws_mail_def,iadmits_def]
QED

(* A token captured before a revocation is refused for ever, including
   after any later grant of the same name. This is revoked_never_resurrects
   read at the worker's own table. *)
Theorem wire_revoked_token_never_resurrects:
  FST (law_of st.wlaw g) = e /\
  st1 = ws_exec F (FST (ws_step F st [5;g;0])) later ==>
  ws_step F st1 (7::g::w::a::k::e::expected::ready::replacement) =
    (st1,[1;2;FST (obj_of st1.wobj k)])
Proof
  strip_tac >>
  `law_of (FST (ws_step F st [5;g;0])).wlaw g = set_policy F (law_of st.wlaw g)` by
    simp[ws_step_def,ws_law_def,law_of_aset,APPLY_UPDATE_THM] >>
  `law_of st1.wlaw g = run_policy (F :: ws_edits g later) (e,SND (law_of st.wlaw g))` by (
    gvs[ws_exec_law] >> simp[run_policy_def] >>
    Cases_on `law_of st.wlaw g` >> gvs[]) >>
  `FST (law_of st1.wlaw g) = e + LENGTH (F :: ws_edits g later)` by
    simp[policy_generation] >>
  gvs[ws_step_def,ws_regraft_def,regraft_decision_def]
QED

(* ---- Custody on the wire ---- *)

Theorem hol_install_stamp_monotone:
  ec_stamp h.hown x <= ec_stamp (hol_install h xs).hown x
Proof
  Cases_on `xs` >> simp[hol_install_def] >> rw[] >> gvs[] >>
  simp[hol_restore_def,hol_lawset_def,hol_objset_def,hol_ownset_def] >> split >>
  gvs[ec_stamp_def,APPLY_UPDATE_THM] >> rw[] >> gvs[]
QED

Theorem hol_load_stamp_monotone:
  !rs h. ec_stamp h.hown x <= ec_stamp (FOLDL hol_install h rs).hown x
Proof
  Induct >> simp[] >> metis_tac[hol_install_stamp_monotone,LESS_EQ_TRANS]
QED

Theorem hol_step_stamp_monotone:
  ec_stamp h.hown x <= ec_stamp (hol_step h xs).hown x
Proof
  Cases_on `xs` >> simp[hol_step_def] >> rw[hol_load_stamp_monotone] >>
  simp[hol_bind_def,hol_mail_def,hol_restore_def,hol_law_def,hol_regraft_def,
       hol_claim_def,hol_turn_def] >> split >>
  TRY (drule ec_step_epoch >> disch_then (qspec_then `x` strip_assume_tac)) >>
  gvs[ec_stamp_def,APPLY_UPDATE_THM] >> rw[] >> gvs[]
QED

Theorem ws_exec_stamp_monotone:
  !calls st. ec_stamp (ALOOKUP st.wown) x <= ec_stamp (ALOOKUP (ws_exec F st calls).wown) x
Proof
  Induct >> simp[ws_exec_def] >> rpt gen_tac >>
  irule LESS_EQ_TRANS >>
  qexists_tac `ec_stamp (ALOOKUP (FST (ws_step F st h)).wown) x` >> simp[] >>
  `ALOOKUP (FST (ws_step F st h)).wown = (ws_abs (FST (ws_step F st h))).hown /\
   ALOOKUP st.wown = (ws_abs st).hown` by simp[ws_abs_def] >>
  asm_rewrite_tac[ws_step_abs,hol_step_stamp_monotone]
QED

Theorem accepted_turn_stamp:
  SND (ws_step F st (10::x::actor::e::kind::rest)) = [1;1;SUC e] ==>
  ec_stamp (ALOOKUP (FST (ws_step F st (10::x::actor::e::kind::rest))).wown) x = SUC e
Proof
  simp[ws_step_def,ws_turn_def] >> split >> gvs[ec_stamp_def] >> rw[] >> gvs[ec_stamp_def]
QED

Theorem late_turn_refused:
  SUC e <= ec_stamp (ALOOKUP st1.wown) x /\ e2 <= e ==>
  FST (ws_step F st1 (10::x::actor2::e2::kind2::rest2)) = st1 /\ SND (ws_step F st1 (10::x::actor2::e2::kind2::rest2)) <> [1;1;SUC e2]
Proof
  simp[ws_step_def,ws_turn_def] >> strip_tac >> split >> gvs[ec_stamp_def] >> rw[] >> gvs[]
QED

(* An accepted turn spends its epoch: whatever is called afterwards, a turn
   that cites that epoch or an earlier one changes nothing. *)
Theorem wire_custody_epoch_spent:
  SND (ws_step F st (10::x::actor::e::kind::rest)) = [1;1;SUC e] /\ st1 = ws_exec F (FST (ws_step F st (10::x::actor::e::kind::rest))) later /\ e2 <= e ==>
  FST (ws_step F st1 (10::x::actor2::e2::kind2::rest2)) = st1 /\ SND (ws_step F st1 (10::x::actor2::e2::kind2::rest2)) <> [1;1;SUC e2]
Proof
  strip_tac >> irule late_turn_refused >> qexists_tac `e` >> simp[] >>
  drule accepted_turn_stamp >> strip_tac >>
  metis_tac[ws_exec_stamp_monotone]
QED

(* ---- Snapshot, resume and fork ----
   Request 13 answers with the whole state as saved items; request 14
   installs them. The theorems below say that a fresh worker given the
   answer of 13 answers every later request as the original would, so a
   binding epoch, a revocation, a guarded version and a spent custody epoch
   are the same on both sides of a snapshot. *)

Theorem ws_unframe_frame:
  !rs. ws_unframe (ws_frame rs) = rs
Proof
  Induct >> simp[ws_frame_def,ws_unframe_def,ws_cut_append]
QED

Definition ws_wf_def:
  ws_wf st <=>
    ALL_DISTINCT (MAP FST st.wnet) /\ ALL_DISTINCT (MAP FST st.wlaw) /\
    ALL_DISTINCT (MAP FST st.wobj) /\ ALL_DISTINCT (MAP FST st.wown)
End

Theorem aset_keys:
  !al. MAP FST (aset k v al) = if MEM k (MAP FST al) then MAP FST al else MAP FST al ++ [k]
Proof
  Induct >- simp[aset_def] >> Cases >> rw[aset_def] >> gvs[]
QED

Theorem aset_distinct[simp]:
  ALL_DISTINCT (MAP FST (aset k v al)) <=> ALL_DISTINCT (MAP FST al)
Proof
  rw[aset_keys,ALL_DISTINCT_APPEND]
QED

Theorem ws_install_wf:
  ws_wf st ==> ws_wf (FST (ws_install lax st xs))
Proof
  Cases_on `xs` >> simp[ws_install_def] >> rw[] >> gvs[] >>
  simp[ws_restore_def,ws_lawset_def,ws_objset_def,ws_ownset_def] >> split >>
  gvs[ws_wf_def]
QED

Theorem ws_load_wf:
  !rs st. ws_wf st ==> ws_wf (FST (ws_load lax st rs))
Proof
  Induct >> simp[ws_load_def] >> metis_tac[ws_install_wf]
QED

Theorem ws_step_wf:
  ws_wf st ==> ws_wf (FST (ws_step lax st xs))
Proof
  Cases_on `xs` >> simp[ws_step_def] >> rw[ws_load_wf] >>
  simp[ws_bind_def,ws_mail_def,ws_read_def,ws_restore_def,ws_law_def,ws_lawread_def,
       ws_regraft_def,ws_objread_def,ws_claim_def,ws_turn_def,ws_ownread_def] >>
  split >> gvs[ws_wf_def]
QED

Theorem ws_exec_wf:
  !calls st. ws_wf st ==> ws_wf (ws_exec lax st calls)
Proof
  Induct >> simp[ws_exec_def] >> metis_tac[ws_step_wf]
QED

(* Every state a worker can reach keeps one entry per key. *)
Theorem ws_reachable_wf:
  ws_wf (ws_exec lax ws_init calls)
Proof
  irule ws_exec_wf >> simp[ws_wf_def,ws_init_def]
QED

(* Installing guarded entries one by one into a table that is still at its
   default on those keys yields the association list read as a function. *)
Definition gput_def:
  gput d g f (k,v) = if f k = d then (k =+ g v) f else f
End

Theorem gput_fold:
  !al f. ALL_DISTINCT (MAP FST al) /\ (!k. MEM k (MAP FST al) ==> f k = d) ==>
         FOLDL (gput d g) f al = (\k. case ALOOKUP al k of NONE => f k | SOME v => g v)
Proof
  Induct >- simp[FUN_EQ_THM] >> Cases >> rw[gput_def] >>
  `ALOOKUP al q = NONE` by simp[ALOOKUP_NONE] >>
  first_x_assum (qspec_then `(q =+ g r) f` mp_tac) >>
  impl_tac >- (rw[APPLY_UPDATE_THM] >> gvs[]) >>
  rw[FUN_EQ_THM,APPLY_UPDATE_THM] >> rw[] >> gvs[]
QED

Theorem wcell_restores:
  hol_restore h (s::k::wcell c) =
    if h.hnet (s,k) = icell0 then h with hnet := ((s,k) =+ c) h.hnet else h
Proof
  simp[wcell_def,hol_restore_def] >>
  Cases_on `c.ipeer` >> Cases_on `c.icursor` >> Cases_on `c.ivalue` >>
  rw[wopt_def,wcur_def,ecur_def] >>
  simp[theorem "hs_component_equality",FUN_EQ_THM,iwrite_def,APPLY_UPDATE_THM] >>
  rw[] >> simp[fetch "interactionNet" "icell_component_equality"]
QED

Theorem load_cells:
  !net h. FOLDL hol_install h (MAP ws_cellreq net) =
          h with hnet := FOLDL (gput icell0 I) h.hnet net
Proof
  Induct >- simp[theorem "hs_component_equality"] >>
  simp[FORALL_PROD,ws_cellreq_def,hol_install_def,wcell_restores,gput_def] >> rw[]
QED

Theorem load_laws:
  !laws h. FOLDL hol_install h (MAP ws_lawreq laws) =
           h with hlaw := FOLDL (gput (0,T) I) h.hlaw laws
Proof
  Induct >- simp[theorem "hs_component_equality"] >>
  simp[FORALL_PROD,ws_lawreq_def,hol_install_def,hol_lawset_def,gput_def,ebit_def] >>
  rw[] >> gvs[]
QED

Theorem load_objs:
  !objs h. FOLDL hol_install h (MAP ws_objreq objs) =
           h with hobj := FOLDL (gput (0,[]) I) h.hobj objs
Proof
  Induct >- simp[theorem "hs_component_equality"] >>
  simp[FORALL_PROD,ws_objreq_def,hol_install_def,hol_objset_def,gput_def] >> rw[]
QED

Theorem ec_head_eta[local]:
  !p:'s ec_head. <| ec_owner := p.ec_owner; ec_epoch := p.ec_epoch;
                    ec_session := p.ec_session |> = p
Proof
  simp[fetch "endpointCustody" "ec_head_component_equality"]
QED

Theorem load_owns:
  !owns h. FOLDL hol_install h (MAP ws_ownreq owns) =
           h with hown := FOLDL (gput NONE SOME) h.hown owns
Proof
  Induct >- simp[theorem "hs_component_equality"] >>
  simp[FORALL_PROD,ws_ownreq_def,hol_install_def,hol_ownset_def,gput_def,ec_head_eta] >> rw[]
QED

(* The items of a state, installed into the empty state, give that state. *)
Theorem ws_image_restores:
  ws_wf st ==> FOLDL hol_install (ws_abs ws_init) (ws_image st) = ws_abs st
Proof
  rw[ws_wf_def,ws_image_def,rich_listTheory.FOLDL_APPEND,load_cells,load_laws,load_objs,load_owns] >>
  simp[ws_abs_def,ws_init_def,theorem "hs_component_equality"] >>
  rpt conj_tac >>
  (qmatch_goalsub_abbrev_tac `FOLDL (gput d g) f al` >>
   `FOLDL (gput d g) f al = (\k. case ALOOKUP al k of NONE => f k | SOME v => g v)` by (
      irule gput_fold >> simp[Abbr`f`,board_of_def,law_of_def,obj_of_def]) >>
   simp[Abbr`f`,Abbr`g`,FUN_EQ_THM,board_of_def,law_of_def,obj_of_def] >>
   rw[] >> CASE_TAC >> simp[])
QED

(* Resume: the answer to 13, sent back as request 14 to a worker that has
   done nothing, puts that worker in the state that answered. *)
Theorem ws_resume_exact:
  ws_wf st ==>
  ws_abs (FST (ws_step F ws_init (14 :: TL (SND (ws_step F st [13]))))) = ws_abs st
Proof
  strip_tac >> simp[ws_step_def,ws_unframe_frame,ws_load_abs,ws_image_restores]
QED

(* Replies read the state only through the four tables as functions. *)
Theorem ws_abs_tables:
  ws_abs st = ws_abs st' <=>
    board_of st.wnet = board_of st'.wnet /\ law_of st.wlaw = law_of st'.wlaw /\
    obj_of st.wobj = obj_of st'.wobj /\ ALOOKUP st.wown = ALOOKUP st'.wown
Proof
  simp[ws_abs_def]
QED

Theorem ws_install_reply:
  ws_abs st = ws_abs st' ==> SND (ws_install F st xs) = SND (ws_install F st' xs)
Proof
  rw[ws_abs_tables] >> Cases_on `xs` >> simp[ws_install_def] >> rw[] >> gvs[] >>
  simp[ws_restore_def,ws_lawset_def,ws_objset_def,ws_ownset_def] >> split
QED

Theorem ws_load_reply:
  !rs st st'. ws_abs st = ws_abs st' ==> SND (ws_load F st rs) = SND (ws_load F st' rs)
Proof
  Induct >> simp[ws_load_def] >> rpt strip_tac >>
  `SND (ws_install F st h) = SND (ws_install F st' h)` by metis_tac[ws_install_reply] >>
  `ws_abs (FST (ws_install F st h)) = ws_abs (FST (ws_install F st' h))` by
    simp[ws_install_abs] >>
  res_tac >> simp[]
QED

(* Request 13 lists entries in the order they were first written, which the
   functions do not record; every other reply is determined by them. *)
Theorem ws_step_reply:
  ws_abs st = ws_abs st' /\ (xs = [] \/ HD xs <> 13) ==>
  SND (ws_step F st xs) = SND (ws_step F st' xs)
Proof
  strip_tac >> gvs[ws_step_def] >> Cases_on `xs` >> gvs[ws_step_def] >>
  rw[] >> gvs[] >>
  TRY (drule ws_load_reply >> simp[] >> NO_TAC) >>
  gvs[ws_abs_tables] >>
  simp[ws_bind_def,ws_mail_def,ws_read_def,ws_restore_def,ws_law_def,ws_lawread_def,
       ws_regraft_def,ws_objread_def,ws_claim_def,ws_turn_def,ws_ownread_def] >>
  split
QED

Theorem ws_run_abs:
  !calls st st'.
    ws_abs st = ws_abs st' /\ EVERY (\xs. xs = [] \/ HD xs <> 13) calls ==>
    ws_run F st calls = ws_run F st' calls
Proof
  Induct >> simp[ws_run_def] >> rpt gen_tac >> strip_tac >>
  conj_tac >- (irule ws_step_reply >> simp[]) >>
  first_x_assum irule >> simp[ws_step_abs]
QED

(* The headline: a fresh worker that loads a snapshot gives, to every later
   sequence of requests, the replies the snapshotted worker would give. A
   fork is a second fresh worker loading the same snapshot. *)
Theorem wire_resume_replies:
  ws_wf st /\ EVERY (\xs. xs = [] \/ HD xs <> 13) calls ==>
  ws_run F (FST (ws_step F ws_init (14 :: TL (SND (ws_step F st [13]))))) calls =
  ws_run F st calls
Proof
  strip_tac >> irule ws_run_abs >> simp[ws_resume_exact]
QED

(* A provider revoked before the snapshot is silent in the resumed worker,
   whatever is called there, until its name is granted anew. *)
Theorem wire_revocation_survives_resume:
  ws_wf st /\ ~SND (law_of st.wlaw p) /\ ~MEM T (ws_edits p later) /\
  st1 = ws_exec F (FST (ws_step F ws_init (14 :: TL (SND (ws_step F st [13]))))) later ==>
  ws_step F st1 (2::p::s::k::e::b::n::hp::ev::hv::value) = (st1,[1;0])
Proof
  strip_tac >>
  qabbrev_tac `r = FST (ws_step F ws_init (14 :: TL (SND (ws_step F st [13]))))` >>
  `ws_abs r = ws_abs st` by simp[Abbr`r`,ws_resume_exact] >>
  `law_of r.wlaw p = law_of st.wlaw p` by gvs[ws_abs_tables] >>
  `law_of r.wlaw p <> (0,T)` by (Cases_on `law_of st.wlaw p` >> gvs[]) >>
  `SND (law_of st1.wlaw p) = F` by (
    gvs[ws_exec_law] >> Cases_on `law_of st.wlaw p` >> gvs[run_policy_stays_revoked]) >>
  gvs[ws_step_def,ws_mail_def,iadmits_def]
QED

Theorem run_policy_edited:
  !xs l. l <> (0,T) ==> run_policy xs l <> (0,T)
Proof
  Induct >> simp[run_policy_def]
QED

Theorem run_policy_append:
  !xs ys l. run_policy (xs ++ ys) l = run_policy ys (run_policy xs l)
Proof
  Induct >> simp[run_policy_def]
QED

(* A token captured before a revocation stays refused across any number of
   later calls, a snapshot, a resume and any calls made after it. *)
Theorem wire_revoked_token_dead_after_resume:
  ws_wf st0 /\ FST (law_of st0.wlaw g) = e /\
  st = ws_exec F (FST (ws_step F st0 [5;g;0])) before /\
  st1 = ws_exec F (FST (ws_step F ws_init (14 :: TL (SND (ws_step F st [13]))))) later ==>
  ws_step F st1 (7::g::w::a::k::e::expected::ready::replacement) =
    (st1,[1;2;FST (obj_of st1.wobj k)])
Proof
  strip_tac >>
  qabbrev_tac `r = FST (ws_step F ws_init (14 :: TL (SND (ws_step F st [13]))))` >>
  `ws_wf st` by metis_tac[ws_step_wf,ws_exec_wf] >>
  `ws_abs r = ws_abs st` by simp[Abbr`r`,ws_resume_exact] >>
  `law_of r.wlaw g = law_of st.wlaw g` by gvs[ws_abs_tables] >>
  `law_of (FST (ws_step F st0 [5;g;0])).wlaw g = set_policy F (law_of st0.wlaw g)` by
    simp[ws_step_def,ws_law_def,law_of_aset,APPLY_UPDATE_THM] >>
  `law_of st.wlaw g = run_policy (F :: ws_edits g before) (e,SND (law_of st0.wlaw g))` by (
    qpat_x_assum `st = _` SUBST_ALL_TAC >> simp[ws_exec_law,run_policy_def] >>
    Cases_on `law_of st0.wlaw g` >> gvs[]) >>
  `law_of r.wlaw g <> (0,T)` by simp[run_policy_def,run_policy_edited] >>
  `law_of st1.wlaw g =
   run_policy (F :: (ws_edits g before ++ ws_edits g later)) (e,SND (law_of st0.wlaw g))` by (
    qpat_x_assum `st1 = _` SUBST_ALL_TAC >>
    simp[ws_exec_law] >> simp[run_policy_def,run_policy_append]) >>
  qpat_x_assum `st1 = _` kall_tac >>
  `FST (law_of st1.wlaw g) = e + LENGTH (F :: (ws_edits g before ++ ws_edits g later))` by
    simp[policy_generation] >>
  gvs[ws_step_def,ws_regraft_def,regraft_decision_def]
QED

(* A guarded write is refused under a name that was never granted. *)
Theorem wire_ungranted_name_cannot_write:
  FST (law_of st.wlaw g) = 0 ==>
  ws_step F st (7::g::w::a::k::e::expected::ready::replacement) =
    (st,[1;2;FST (obj_of st.wobj k)])
Proof
  simp[ws_step_def,ws_regraft_def,regraft_decision_def]
QED
