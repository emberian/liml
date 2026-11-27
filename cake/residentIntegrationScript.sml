Theory residentIntegration
Ancestors
  vatWire residentChecker calculusWire witnessTransport residentExpr commonWitness regraftGuard

(* The quote has two formal parameters, newest first: an admitted reply
   at the chosen port, and the port itself. The result type mentions the
   port. Its value selects the object whose grant is checked at regraft. *)
Definition release_context_def:
  release_context = [RGround (RLit 81) (RVar 0); RNat]
End
Definition release_term_def:
  release_term = RSeal (RLit 81) (RVar 1) (RVar 0)
End
Definition release_type_def:
  release_type = RGround (RLit 81) (RVar 1)
End
Definition release_args_def:
  release_args q w = [RKnown 81 q w; RLit q]
End

(* The source reader for calculus/examples/growing-cut-release.json emits
   these words. This is the packet to which release_quote_checks applies. *)
Theorem release_source_packet:
  17::rc_check_packet [] release_context release_term release_type =
  [17;0;6;1;81;0;0;7;1;81;0;1;0;0;5;1;81;0;1;7]
Proof
  EVAL_TAC
QED

Theorem release_quote_checks:
  vat_wire (17::rc_check_packet facts release_context release_term release_type) = [1]
Proof
  simp[wire_contextual_check,release_context_def,release_term_def,release_type_def,
       rc_answer_def,rc_decide_def,rc_infer_def,rc_context_check_def,rc_type_check_def]
QED

(* Even when facts contain a receipt for a different port with precisely
   this answer, neither that receipt nor a relabelled result type suffices. *)
Theorem release_sub_one[local]:
  rc_list_sub (a::xs) 1 = rc_list_sub xs 0
Proof
  REWRITE_TAC[arithmeticTheory.ONE,rc_list_sub_def]
QED

Theorem release_substitution_iff:
  (vat_wire (18::rc_inst_packet facts [] release_context
             [RKnown 81 received w; RLit q] release_term release_type
             (RGround (RLit 81) (RLit expected))) = [1]) <=>
  MEM (81,received,w) facts /\ received = q /\ expected = q
Proof
  simp[wire_contextual_instantiate,release_context_def,release_term_def,release_type_def,
       rc_inst_check_def,rc_decide_def,rc_context_check_def,rc_type_check_def,
       rc_infer_def,rc_admits_def,rc_list_sub_def,rc_check_args_def,
       rc_answer_def,release_sub_one] >> rw[] >> fs[]
QED

Theorem release_body_returns_evidence:
  rc_eval env (rc_sub (rc_list_sub (release_args q w)) release_term) = w
Proof
  simp[release_term_def,release_args_def,rc_list_sub_def]
QED

(* Run the same first-slot resident over an issued receipt. The query is
   taken from the worker answer, and no endpoint indexes the continuation. *)
Definition release_at_def:
  release_at issuing history =
    case vat_wire (1::0::1::2::issuing) of
      1::receipt =>
        (case vat_wire (5::0::1::1::9::(history ++ 9::receipt)) of
          [1;q] => SOME q | _ => NONE)
    | _ => NONE
End

Definition release_query_def:
  release_query history = release_at history history
End

Theorem crossing_route_receipts_fails:
  release_at [2;0;1] [2;1;0] = NONE /\ release_at [2;1;0] [2;0;1] = NONE
Proof
  EVAL_TAC
QED

Theorem equal_fibers_different_queries:
  vat_wire [0;0;1;0;1] = [1;0] /\ vat_wire [0;0;1;1;0] = [1;0] /\
  vat_wire [0;0;1;2;0;1] = [1;0;2] /\
  vat_wire [0;0;1;2;1;0] = [1;0;2] /\
  release_query [2;0;1] = SOME 0 /\ release_query [2;1;0] = SOME 1
Proof
  EVAL_TAC
QED

Definition release_question_def:
  release_question q = [4n;6;0;8;81;5;q]
End

(* Pinned rows are supplied by the custodian. The row checker matches the
   full addressed question before its answer can enter the typing profile. *)
Definition release_pin_def:
  release_pin q [] = NONE /\
  release_pin q (row::rows) =
    if vat_wire (7::(release_question q ++ row)) = [1] then
      SOME (LAST row)
    else release_pin q rows
End

Theorem release_pin_single:
  release_pin q [release_question r ++ [w]] = if q = r then SOME w else NONE
Proof
  EVAL_TAC >> rw[] >> fs[]
QED

Theorem release_checked_run:
  vat_wire (20::rc_inst_packet [(81,q,w)] [] release_context (release_args q w)
            release_term release_type (RGround (RLit 81) (RLit q))) = [1;w]
Proof
  simp[wire_contextual_run,rc_run_inst_exact,release_body_returns_evidence] >>
  simp[release_args_def,rc_inst_check_def,rc_decide_def,release_context_def,
       release_term_def,release_type_def,rc_infer_def,rc_context_check_def,
       rc_type_check_def,rc_check_args_def,rc_admits_def,rc_list_sub_def,release_sub_one]
QED

Definition release_seal_def:
  release_seal q w =
    let fs = [(81,q,w)]; args = release_args q w; ty = RGround (RLit 81) (RLit q) in
    if vat_wire (17::rc_check_packet fs release_context release_term release_type) = [1] /\
       vat_wire (18::rc_inst_packet fs [] release_context args release_term release_type ty) = [1]
    then case vat_wire (20::rc_inst_packet fs [] release_context args
                         release_term release_type ty) of
           [1;v] => SOME v | _ => NONE
    else NONE
End

Theorem release_seal_value:
  release_seal q w = SOME w
Proof
  simp[release_seal_def,LET_THM,release_quote_checks,release_checked_run] >>
  simp[release_args_def,release_substitution_iff]
QED

Definition release_reply_def:
  release_reply history rows =
    OPTION_BIND (release_query history) (\q.
      OPTION_BIND (release_pin q rows) (\w. release_seal q w))
End

Theorem path_selects_one_of_two_replies:
  let rows = [release_question 0 ++ [a];release_question 1 ++ [b]] in
  release_reply [2;0;1] rows = SOME a /\ release_reply [2;1;0] rows = SOME b
Proof
  simp[LET_THM,release_reply_def,equal_fibers_different_queries,release_seal_value] >>
  EVAL_TAC
QED

(* For this source term the payload erases to "read row 0, field 7".
   This equality ties the result used below to the numeric packet the
   expression machine executes. *)
Theorem release_value_on_worker:
  vat_wire (8::1::(release_question q ++ [w;1;0;7])) =
    [1;rc_eval env (rc_sub (rc_list_sub (release_args q w)) release_term)]
Proof
  simp[release_body_returns_evidence,release_question_def]
  >> EVAL_TAC
QED

Datatype:
  release_result = NoReply | NeedsCases ((num # num list) list)
                 | BadClaim | GrantRefused num | CanWrite num
End

(* A service response is a scope with its replayed contract rows. The
   caller is responsible for proof replay before supplying this premise.
   The old archive is already trusted at its origin. The current vat
   independently recomputes debt, checks the response at this cut, then
   checks coverage and the live stamp before admitting the value. *)
Definition release_finish_def:
  release_finish history w collected target active =
    let missing = transport_debt collected target in
    if vat_wire (transport_packet w collected target) <> 1::transport_mask collected target
    then BadClaim
    else if missing <> [] then NeedsCases missing
    else
      let ready = (vat_wire (common_packet w history history target) = [1;0]) in
      case vat_wire [11;8;4;w;1;8;4;w;if active then 1 else 2;
                      if active then 1 else 0;0;0;if ready then 1 else 0] of
        [1;answer] => if answer = 0 then CanWrite w else GrantRefused answer
      | _ => BadClaim
End

Definition release_cut_def:
  release_cut history w archive target donor active =
    if vat_wire (transport_packet w archive target) <> 1::transport_mask archive target
    then BadClaim
    else case donor of
        NONE => release_finish history w archive target active
      | SOME (scope,offered) =>
        if vat_wire (common_packet w scope history offered) = [1;0] then
          release_finish history w (archive ++ offered) target active
        else BadClaim
End

(* A partial donor covers precisely the matching rows it supplied. A
   donor may also cover more cases than requested, provided its entire
   claim was admitted at the current cut. *)
Theorem release_with_partial_donor:
  common_value archive w /\ offered <> [] /\ common_value offered w /\
  transport_debt (archive ++ offered) target <> [] ==>
    release_cut hist w archive target (SOME (hist,offered)) active =
    NeedsCases (transport_debt (archive ++ offered) target)
Proof
  simp[release_cut_def,release_finish_def,wire_transport,wire_common_witness,
       common_decision_def,common_value_def,LET_THM]
QED

Definition release_transition_def:
  release_transition history rows archive target donor active =
    case release_reply history rows of
      NONE => NoReply
    | SOME w => release_cut history w archive target donor active
End

(* Growth copies the old contract exactly. The new arrival is a separate
   obligation even when its list of acceptable answers coincides. *)
Definition release_old_def:
  release_old offers = [(0n,offers:num list)]
End
Definition release_arrival_def:
  release_arrival offers = [(2n,offers:num list)]
End

Theorem growth_exposes_exactly_arrival:
  transport_debt (release_old old) (release_old old ++ release_arrival fresh) =
  release_arrival fresh /\
  (MEM w old ==>
    vat_wire (transport_packet w (release_old old) (release_old old ++ release_arrival fresh)) =
    [1;1;0])
Proof
  simp[release_old_def,release_arrival_def,wire_transport,common_value_def,
       transport_mask_def,transport_debt_def]
QED

Theorem release_after_growth:
  release_cut hist w (release_old old) (release_old old ++ release_arrival fresh)
              (OPTION_MAP (\scope. (scope,release_arrival fresh)) donor_scope) active =
    if ~MEM w old then BadClaim
    else case donor_scope of
      NONE => NeedsCases (release_arrival fresh)
    | SOME scope =>
        if scope <> hist \/ ~MEM w fresh then BadClaim
        else if active then CanWrite w else GrantRefused 2
Proof
  Cases_on `MEM w old` >> Cases_on `donor_scope` >>
  simp[release_cut_def,release_finish_def,release_old_def,release_arrival_def,LET_THM,
       wire_transport,wire_common_witness,common_value_def,common_decision_def,
       transport_mask_def,transport_debt_def] >>
  Cases_on `x = hist` >> gvs[] >> Cases_on `MEM w fresh` >> gvs[] >>
  Cases_on `active` >> gvs[] >> EVAL_TAC
QED

(* Both arms have the same screenshot and offers. Supplying no repair
   suspends. Replaying a proof from the other history fails, even though
   it names the correct new case. Revoking the reply-selected key rejects
   regraft after a successful current-cut repair. *)
Theorem living_release_at_two_cuts:
  let left = [2n;0;1]; right = [2n;1;0];
      rows = [release_question 0 ++ [23];release_question 1 ++ [29]];
      archive = release_old [23;29]; extra = release_arrival [23;29];
      target = archive ++ extra in
    release_transition left rows archive target NONE T = NeedsCases extra /\
    release_transition left rows archive target (SOME (right,extra)) T = BadClaim /\
    release_transition left rows archive target (SOME (left,extra)) T = CanWrite 23 /\
    release_transition right rows archive target (SOME (right,extra)) T = CanWrite 29 /\
    release_transition right rows archive target (SOME (right,extra)) F = GrantRefused 2
Proof
  EVAL_TAC
QED

val _ = List.app (fn (name,th) => if null (hyp th) then () else raise Fail name)
                 (DB.thms "residentIntegration");
