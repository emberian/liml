Theory scopedOperationDispatch
Ancestors scopedOperationProgram residentExpr interactionNet numpair list alist option pair

(* Addresses include the fork. A printed alias is a slot in the closed
   caller's lexical environment. It never doubles as an operation identity. *)
Datatype:
  sod_op = SODOp (num # num) num so_type so_type
End
Datatype:
  sod_binding = SODBinding sod_op (num # num) num
End
Datatype:
  sod_handler = SODHandler sod_binding (num list) (num list) ((num # sod_binding) list) so_program
End
Datatype:
  sod_transit = SODTransit (num # num) (num # num) iroute num (num list)
End
Datatype:
  sod_receipt = SODReceipt sod_binding sod_transit sod_transit (sod_receipt list)
End
Datatype:
  sod_cut = <| declared : sod_op -> bool;
               knows : (num # num) -> sod_binding -> bool;
               handlers : (num # num) -> sod_op -> sod_handler option;
               allowed : bool -> (num # num) -> (num # num) -> sod_binding -> bool;
               origins : num list -> sod_binding option;
               forwarded : (num # num) -> (num # num) -> sod_binding -> bool;
               channels : bool -> (num # num) -> (num # num) -> iroute option;
               permitted : iroute -> bool; prior : iroute -> num option;
               serial : (num # num) -> num |>
End
Definition sod_site_def:
  sod_site (SODBinding opid address epoch) = address
End
Definition sod_name_def:
  sod_name (SODBinding opid address epoch) = opid
End
Definition sod_signature_def:
  sod_signature (SODOp issuer n A B) = (A,B)
End
Definition sod_bound_def:
  sod_bound (SODHandler b pre post links p) = b
End
Definition sod_method_def:
  sod_method (SODOp (v,f) n A B) = npair v (npair f n)
End
Definition sod_question_def:
  sod_question (c,f) slot (SODBinding opid (p,g) epoch) arg =
    [c;f;slot;p;npair g epoch;sod_method opid;arg]
End
Definition sod_live_def:
  sod_live cut b h <=> cut.declared (sod_name b) /\
    cut.handlers (sod_site b) (sod_name b) = SOME h /\ sod_bound h = b
End
Definition sod_routed_def:
  sod_routed route cut direction src dst body (SODTransit sender receiver r n words) <=>
    sender = src /\ receiver = dst /\ words = body /\
    route (cut.channels direction src dst) r (cut.permitted r) (cut.prior r) n
End
Definition sod_event_def:
  sod_event bound incoming grant prior cursor <=> iplan bound incoming grant prior cursor T = 2
End
Definition sod_rows_def:
  sod_rows rows = EVERY (λr:num list. LENGTH r = 8) rows
End
Definition sod_packet_def:
  sod_packet head rows = head ++ LENGTH rows::FLAT rows
End
Definition sod_share_def:
  sod_share cut src dst rows <=> sod_rows rows /\
    EVERY (λrow. ?old. cut.origins row = SOME old /\ cut.forwarded src dst old) rows
End
Definition sod_suspended_def:
  sod_suspended cut stack <=> EVERY (λ(src,b). (?h. sod_live cut b h) /\
    cut.allowed F src (sod_site b) b) stack
End
Definition sod_open_def:
  sod_open route cut stack caller links alias A B arg b h past q out <=>
    sod_suspended cut stack /\
    ALOOKUP links alias = SOME b /\ sod_signature (sod_name b) = (A,B) /\ cut.knows caller b /\
    sod_live cut b h /\ cut.allowed F caller (sod_site b) b /\
    q = sod_question caller (cut.serial caller) b arg /\ sod_share cut caller (sod_site b) past /\
    sod_routed route cut F caller (sod_site b) (sod_packet q past) out
End
Definition sod_home_def:
  sod_home route admit cut publication stack caller b answer q subrows row back <=>
    sod_suspended cut ((caller,b)::stack) /\ sod_share cut (sod_site b) caller subrows /\
    (?h. sod_live cut b h) /\ cut.allowed T (sod_site b) caller b /\
    row = q ++ [answer] /\ LENGTH row = 8 /\ admit q row /\
    sod_routed route cut T (sod_site b) caller (sod_packet row subrows) back /\
    ?h. sod_live publication b h
End

Theorem sod_generative:
  sod_method (SODOp i n A B) = sod_method (SODOp j m C D) <=> i = j /\ n = m
Proof Cases_on `i` >> Cases_on `j` >> simp[sod_method_def]
QED
Theorem sod_question_pins:
  sod_question c i (SODBinding op1 p e) arg = sod_question d j (SODBinding op2 q f) arg' <=>
  c = d /\ i = j /\ p = q /\ e = f /\ sod_method op1 = sod_method op2 /\ arg = arg'
Proof Cases_on `c` >> Cases_on `d` >> Cases_on `p` >> Cases_on `q` >> simp[sod_question_def] >> metis_tac[]
QED
Theorem sod_routed_exact:
  sod_routed sod_event cut dir src dst words (SODTransit a b r n payload) <=>
  a = src /\ b = dst /\ payload = words /\ cut.channels dir src dst = SOME r /\
  cut.permitted r /\ (case cut.prior r of NONE => T | SOME prior => prior < n)
Proof simp[sod_routed_def,sod_event_def,iplan_def] >> BasicProvers.every_case_tac >> simp[] >> metis_tac[]
QED
Theorem sod_shadow:
  b <> fresh ==> ~sod_open route cut stack caller ((alias,fresh)::links) alias A B arg b h past q out
Proof simp[sod_open_def,ALOOKUP_def]
QED
Theorem sod_rebound:
  cut.handlers (sod_site b) (sod_name b) = SOME h' /\ sod_bound h' <> b ==>
  (~sod_open route cut stack caller links alias A B arg b h past q out /\
   ~sod_home route admit cut publication stack caller b ans q subrows row back /\
   ~sod_home route admit earlier cut stack caller b ans q subrows row back)
Proof simp[sod_open_def,sod_home_def,sod_live_def] >> metis_tac[]
QED
Theorem sod_wrong_fork:
  caller <> other ==> ~sod_open route cut stack caller links alias A B arg b h past q
       (SODTransit other dst r n payload)
Proof simp[sod_open_def,sod_routed_def] >> metis_tac[]
QED
Theorem sod_withdrawn:
  ~cut.declared (sod_name b) ==> ~sod_home route admit earlier cut stack caller b ans q subrows row back
Proof simp[sod_home_def,sod_live_def]
QED

(* An execution is a finite derivation, so separately installed handlers may
   call one another, including recursively. The route book supplies the three
   independently inspected cuts for an occurrence. subrows are in completion
   order: the parent sees nested receipts before the outer return receipt. *)
Inductive sod_exec:
  (!eval route admit cuts stack caller links cells rows p A v.
    so_run_with eval cells rows [] p = SOValue A v ==>
    sod_exec eval route admit cuts stack caller links cells rows p A v [] []) /\
  (!eval route admit cuts stack caller links cells rows p alias A B arg saved past tail
      b pre post inner handler q out back children subrows answer row more rest C v.
    so_run_with eval cells rows [] p = SORequest alias A B arg saved past tail /\
    sod_open route (FST (cuts out)) stack caller links alias A B arg b
      (SODHandler b pre post inner handler) past q out /\
    sod_exec eval route admit cuts ((caller,b)::stack) (sod_site b) inner (pre ++ so_leaves A arg ++ post)
      past handler B answer children subrows /\
    sod_home route admit (FST (cuts back)) (SND (cuts back)) stack caller b answer q subrows row back /\
    so_value B answer /\
    sod_exec eval route admit cuts stack caller links (saved ++ so_leaves B answer)
      (past ++ subrows ++ [row]) (so_capture 0 (LENGTH past) (LENGTH (subrows ++ [row])) tail) C v more rest ==>
    sod_exec eval route admit cuts stack caller links cells rows p C v
      (SODReceipt b out back children::more) (subrows ++ row::rest))
End

(* Inverting the first completed operation identifies the independently
   running handler and the particular client resumption its answer produced. *)
Theorem sod_receipt_inversion:
  sod_exec eval route admit cuts stack caller links cells rows p C v (SODReceipt b out back kids::more) journal ==>
  ?alias A B arg saved past tail pre post inner handler q subrows answer row rest.
    so_run_with eval cells rows [] p = SORequest alias A B arg saved past tail /\
    sod_open route (FST (cuts out)) stack caller links alias A B arg b (SODHandler b pre post inner handler) past q out /\
    sod_exec eval route admit cuts ((caller,b)::stack) (sod_site b) inner (pre ++ so_leaves A arg ++ post)
      past handler B answer kids subrows /\
    sod_home route admit (FST (cuts back)) (SND (cuts back)) stack caller b answer q subrows row back /\
    so_value B answer /\ journal = subrows ++ row::rest /\
    sod_exec eval route admit cuts stack caller links (saved ++ so_leaves B answer)
      (past ++ subrows ++ [row]) (so_capture 0 (LENGTH past) (LENGTH (subrows ++ [row])) tail) C v more rest
Proof
  simp[Once sod_exec_cases] >> metis_tac[]
QED

Definition sod_evaluators_def:
  sod_evaluators e f <=> !cells rows p. sod_rows rows ==>
    so_run_with e cells rows [] p = so_run_with f cells rows [] p
End

Triviality sod_replace_eval:
  !e rt ad cuts stack owner names cells rows p A v rs js.
    sod_exec e rt ad cuts stack owner names cells rows p A v rs js ==>
    !f. sod_rows rows /\ sod_evaluators e f ==>
      sod_exec f rt ad cuts stack owner names cells rows p A v rs js
Proof
  ho_match_mp_tac sod_exec_ind >> conj_tac
  >- (rpt strip_tac >> irule (CONJUNCT1 sod_exec_rules) >> metis_tac[sod_evaluators_def]) >>
  rpt strip_tac >>
  qpat_assum `sod_open _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE[sod_open_def,sod_share_def]) >>
  qpat_assum `sod_home _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE[sod_home_def,sod_share_def]) >>
  `sod_rows (rows' ++ js ++ [row])` by fs[sod_rows_def] >>
  `so_run_with f cells rows [] p = SORequest alias A A' arg saved rows' tail` by
    (qpat_assum `sod_evaluators _ _`
       (qspecl_then [`cells`,`rows`,`p`] mp_tac o REWRITE_RULE[sod_evaluators_def]) >> simp[]) >>
  qspecl_then [`f`,`rt`,`ad`,`cuts`,`stack`,`owner`,`names`,`cells`,`rows`,`p`,`alias`,`A`,`A'`,`arg`,
               `saved`,`rows'`,`tail`,`b`,`pre`,`post`,`names'`,`p'`,`q`,`out`,`back`,`rs`,`js`,
               `v`,`row`,`rs'`,`js'`,`A''`,`v'`] match_mp_tac (CONJUNCT2 sod_exec_rules) >>
  simp[]
QED

Theorem sod_exec_transport:
  (!cells rows p. sod_rows rows ==> so_run_with e cells rows [] p = so_run_with f cells rows [] p) /\
  route1 = route2 /\ admit1 = admit2 /\ sod_rows rows ==>
  (sod_exec e route1 admit1 cuts stack caller links cells rows p A v receipts journal <=>
   sod_exec f route2 admit2 cuts stack caller links cells rows p A v receipts journal)
Proof rw[] >> metis_tac[sod_replace_eval,sod_evaluators_def]
QED
