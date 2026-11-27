Theory escrowLedger
Ancestors
  regraftGuard witnessTransport commonWitness arithmetic list option pair

(* One owner-serialized offer. Its terms are fixed across the trace. A fill
   binds a quote to a certificate identity. The owner supplies the facts in
   each view, including the currently validated (quote,certificate) pair.
   Authentication, persistence and the proof checker are host operations. *)
Datatype:
  escrow_terms = <| payer_id : num; deadline : num; captured : num list;
                    base_version : num; quotes : num -> (num # num) option |>
End

Datatype:
  escrow_fill = <| selection : num; beneficiary : num; price : num;
                   certificate : num |>
End

Datatype:
  escrow_view = <| owner_tick : num; live_stamp : num list; live_version : num;
                   live_policy : bool; admitted : (num # num) option |>
End

Datatype:
  escrow_phase = Vacant | Held num | Ready num escrow_fill num |
                 Disbursed escrow_fill | Returned
End

Datatype:
  escrow_book = Book escrow_phase num ((num # num) list)
End

Datatype:
  escrow_action = Reserve num | RecordFill escrow_fill escrow_view |
                  Publish escrow_fill escrow_view | Release escrow_view
End

Definition claimable_def:
  claimable terms ceiling fill view <=>
    terms.quotes fill.selection = SOME (fill.beneficiary,fill.price) /\
    terms.payer_id <> fill.beneficiary /\ fill.price <= ceiling /\
    regraft_decision terms.captured view.live_stamp terms.base_version
      view.live_version view.live_policy
      (view.admitted = SOME (fill.selection,fill.certificate)) = 0
End

Definition authority_lost_def:
  authority_lost terms view <=>
    regraft_decision terms.captured view.live_stamp terms.base_version
      view.live_version view.live_policy T = 2
End

Definition escrow_step_def:
  escrow_step terms action (Book phase free credits) =
    case (phase,action) of
      (Vacant,Reserve ceiling) =>
        if ceiling <= free then Book (Held ceiling) (free - ceiling) credits
        else Book phase free credits
    | (Held ceiling, RecordFill fill view) =>
        if view.owner_tick <= terms.deadline /\ claimable terms ceiling fill view
        then Book (Ready ceiling fill view.owner_tick) free credits
        else Book phase free credits
    | (Held ceiling, Release view) =>
        if authority_lost terms view \/ terms.deadline < view.owner_tick
        then Book Returned (free + ceiling) credits else Book phase free credits
    | (Ready ceiling stored accepted, RecordFill fill view) =>
        if fill <> stored /\ accepted <= view.owner_tick /\ view.owner_tick <= terms.deadline /\
           claimable terms ceiling fill view
        then Book (Ready ceiling fill view.owner_tick) free credits
        else Book phase free credits
    | (Ready ceiling stored accepted, Publish fill view) =>
        if fill = stored /\ accepted <= terms.deadline /\ accepted <= view.owner_tick /\
           claimable terms ceiling fill view
        then Book (Disbursed fill) (free + (ceiling - fill.price))
                  ((fill.beneficiary,fill.price)::credits)
        else Book phase free credits
    | (Ready ceiling stored accepted, Release view) =>
        if authority_lost terms view \/
           (terms.deadline < view.owner_tick /\ ~claimable terms ceiling stored view)
        then Book Returned (free + ceiling) credits else Book phase free credits
    | _ => Book phase free credits
End

Definition reserved_def:
  reserved (Held ceiling) = ceiling /\ reserved (Ready ceiling fill t) = ceiling /\
  reserved Vacant = 0 /\ reserved (Disbursed fill) = 0 /\ reserved Returned = 0
End

Definition escrow_total_def:
  escrow_total (Book phase free credits) = free + reserved phase + SUM (MAP SND credits)
End

Theorem claimable_at_current_cut:
  terms.captured = [w;a;k;e] /\ view.live_stamp = [wc;ac;kc;ec] ==>
  (claimable terms ceiling fill view <=>
    terms.quotes fill.selection = SOME (fill.beneficiary,fill.price) /\
    terms.payer_id <> fill.beneficiary /\ fill.price <= ceiling /\
    w = wc /\ a = ac /\ k = kc /\ e = ec /\ view.live_policy /\
    terms.base_version = view.live_version /\
    view.admitted = SOME (fill.selection,fill.certificate))
Proof
  simp[claimable_def,admit_regraft_iff]
QED

Theorem claimable_excludes_grant_loss:
  claimable terms ceiling fill view ==> ~authority_lost terms view
Proof
  rw[claimable_def,authority_lost_def] >>
  Cases_on `view.admitted = SOME (fill.selection,fill.certificate)` >>
  gvs[regraft_decision_def,AllCaseEqs()]
QED

Theorem funds_conserved_step:
  !phase free credits action.
    escrow_total (escrow_step terms action (Book phase free credits)) =
    escrow_total (Book phase free credits)
Proof
  Cases >> Cases_on `action` >>
  rw[escrow_step_def,escrow_total_def,reserved_def] >>
  fs[claimable_def] >> decide_tac
QED

Theorem funds_conserved_trace:
  !actions book. escrow_total (FOLDL (λb a. escrow_step terms a b) book actions) =
                 escrow_total book
Proof
  Induct >> simp[] >> rpt gen_tac >> Cases_on `book` >> simp[funds_conserved_step]
QED

Theorem escrow_terminal_replay:
  !actions free credits.
    FOLDL (λb a. escrow_step terms a b) (Book Returned free credits) actions =
      Book Returned free credits /\
    FOLDL (λb a. escrow_step terms a b) (Book (Disbursed fill) free credits) actions =
      Book (Disbursed fill) free credits
Proof
  Induct >> simp[] >> Cases_on `h` >> simp[escrow_step_def]
QED

(* With no timely receipt on file, any later first fill is ineligible. *)
Theorem no_first_receipt_after_expiry:
  terms.deadline < observed /\ observed <= view.owner_tick ==>
    escrow_step terms (RecordFill fill view) (Book (Held ceiling) free credits) =
                Book (Held ceiling) free credits /\
    escrow_step terms (Release view) (Book (Held ceiling) free credits) =
                Book Returned (free + ceiling) credits
Proof
  strip_tac >> `terms.deadline < view.owner_tick` by decide_tac >>
  simp[escrow_step_def,NOT_LESS_EQUAL]
QED

(* Timely acceptance survives a restart or a delayed publishing turn. Live
   evidence must still authorize that very fill. An expiry reaper cannot take
   the funds ahead of an admissible recorded fill. No scheduling is assumed. *)
Theorem timely_ready_survives_delay:
  accepted.owner_tick <= terms.deadline /\ terms.deadline < later.owner_tick /\
  claimable terms ceiling fill accepted /\ claimable terms ceiling fill later ==>
    let ready = escrow_step terms (RecordFill fill accepted) (Book (Held ceiling) free credits)
    in ready = Book (Ready ceiling fill accepted.owner_tick) free credits /\
       escrow_step terms (Release later) ready = ready /\
       escrow_step terms (Publish fill later) ready =
         Book (Disbursed fill) (free + (ceiling - fill.price))
              ((fill.beneficiary,fill.price)::credits)
Proof
  strip_tac >> `accepted.owner_tick <= later.owner_tick` by decide_tac >>
  imp_res_tac claimable_excludes_grant_loss >> simp[LET_THM,escrow_step_def]
QED

Theorem stale_ready_refunds_at_expiry:
  terms.deadline < view.owner_tick /\ ~claimable terms ceiling fill view ==>
    escrow_step terms (Publish fill view) (Book (Ready ceiling fill t) free credits) =
                Book (Ready ceiling fill t) free credits /\
    escrow_step terms (Release view) (Book (Ready ceiling fill t) free credits) =
                Book Returned (free + ceiling) credits
Proof
  simp[escrow_step_def]
QED

Theorem ready_cannot_substitute_proposal:
  other <> stored ==>
    escrow_step terms (Publish other view) (Book (Ready ceiling stored t) free credits) =
                Book (Ready ceiling stored t) free credits
Proof
  simp[escrow_step_def]
QED

Theorem escrow_revoked_even_after_regrant:
  !edits. terms.captured = [w;a;k;e] /\
    view.live_stamp = [w;a;k;FST (run_policy (F::edits) (e,initially))] /\
    view.live_policy = SND (run_policy (F::edits) (e,initially)) ==>
    ~claimable terms ceiling fill view /\
    escrow_step terms (Publish fill view) (Book (Ready ceiling fill t) free credits) =
                Book (Ready ceiling fill t) free credits /\
    escrow_step terms (Release view) (Book (Ready ceiling fill t) free credits) =
                Book Returned (free + ceiling) credits
Proof
  simp[escrow_step_def,claimable_def,authority_lost_def,regraft_decision_def,policy_generation]
QED

Theorem ready_duplicate_preserves_accepted_time:
  escrow_step terms (RecordFill fill view) (Book (Ready ceiling fill accepted) free credits) =
    Book (Ready ceiling fill accepted) free credits
Proof
  simp[escrow_step_def]
QED

Theorem ready_can_replace_quote_on_time:
  fill <> stored /\ accepted <= view.owner_tick /\ view.owner_tick <= terms.deadline /\
  claimable terms ceiling fill view ==>
    escrow_step terms (RecordFill fill view) (Book (Ready ceiling stored accepted) free credits) =
      Book (Ready ceiling fill view.owner_tick) free credits
Proof
  simp[escrow_step_def]
QED

Theorem no_renewal_after_deadline:
  terms.deadline < view.owner_tick ==>
    escrow_step terms (RecordFill fill view) (Book (Ready ceiling stored accepted) free credits) =
      Book (Ready ceiling stored accepted) free credits
Proof
  simp[escrow_step_def,NOT_LESS_EQUAL]
QED

(* Specialize the owner’s admitted field to the finite, fixed-witness transport.
   `checked` is the inventory of current service-checked case proofs for this
   witness, and `bound` represents successful envelope, service and scope checks.
   An admissible value without the new case’s receipt cannot renew the offer. *)
Definition joined_view_def:
  joined_view bound archive checked target fill view =
    view with admitted := if bound /\ common_value archive fill.selection /\
      IS_SOME (transport_hop fill.selection archive target) /\
      EVERY (λrow. MEM row checked) (transport_debt archive target)
    then SOME (fill.selection,fill.certificate) else NONE
End

Theorem debt_one_new_case[local]:
  ~MEM fresh archive ==> transport_debt archive (archive ++ [fresh]) = [fresh]
Proof
  `transport_debt archive archive = []` by simp[transport_identity] >>
  fs[transport_debt_def,FILTER_APPEND_DISTRIB]
QED

Theorem renew_after_single_case_growth:
  ~MEM (i,choices) archive /\ common_value archive fill.selection /\
  fill.selection = old.selection /\ fill.certificate <> old.certificate /\
  terms.captured = [w;a;k;e] /\ view.live_stamp = [w;a;k;e] /\ view.live_policy /\
  view.live_version = terms.base_version /\ terms.quotes fill.selection = SOME (fill.beneficiary,fill.price) /\
  terms.payer_id <> fill.beneficiary /\ fill.price <= ceiling /\
  accepted <= view.owner_tick /\ view.owner_tick <= terms.deadline ==>
    let live = joined_view T archive checked (archive ++ [(i,choices)]) fill view in
    escrow_step terms (RecordFill fill live) (Book (Ready ceiling old accepted) free credits) =
      if MEM fill.selection choices /\ MEM (i,choices) checked
      then Book (Ready ceiling fill view.owner_tick) free credits
      else Book (Ready ceiling old accepted) free credits
Proof
  strip_tac >> `fill <> old` by metis_tac[] >>
  `transport_debt archive (archive ++ [(i,choices)]) = [(i,choices)]`
    by simp[debt_one_new_case] >>
  rw[LET_THM,escrow_step_def,claimable_def,joined_view_def,transport_hop_def,
     common_value_def,regraft_decision_def] >> gvs[common_value_def]
QED

(* Quote numbers, ship stamp and charges match the maintenance vat example. *)
Theorem repair_after_restart_example:
  let terms = <| payer_id := 1; deadline := 10; captured := [10;1;50;1]; base_version := 0;
                 quotes := (λi. if i = 17 then SOME (3,5) else
                               if i = 23 then SOME (4,8) else NONE) |>;
      fill = <| selection := 17; beneficiary := 3; price := 5; certificate := 99 |>;
      accepted = <| owner_tick := 10; live_stamp := [10;1;50;1]; live_version := 0;
                    live_policy := T; admitted := SOME (17,99) |>;
      inspection = <| selection := 23; beneficiary := 4; price := 8; certificate := 47 |>;
      dry = accepted with admitted := SOME (23,47);
      late = accepted with owner_tick := 11 in
    FOLDL (λb a. escrow_step terms a b) (Book Vacant 12 [])
      [Reserve 8; RecordFill fill accepted; Release late; Publish fill late;
       Publish inspection (dry with owner_tick := 11); Publish fill late; Release late] = Book (Disbursed fill) 7 [(3,5)] /\
    FOLDL (λb a. escrow_step terms a b) (Book Vacant 12 [])
      [Reserve 8; RecordFill inspection dry; Publish inspection dry; Publish fill accepted] =
        Book (Disbursed inspection) 4 [(4,8)] /\
    FOLDL (λb a. escrow_step terms a b) (Book Vacant 12 [])
      [Reserve 8; RecordFill fill late; Publish fill late; Release late] =
        Book Returned 12 []
Proof
  EVAL_TAC
QED

val _ = List.app (fn (n,th) => if null (hyp th) then () else raise Fail n)
  (DB.thms "escrowLedger");
