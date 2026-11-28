Theory residentChannelObservation
Ancestors
  residentSubscription requestMoveExecution residentSource residentExpr list arithmetic option

(* The subscriber's long-lived slot identifies the stream. Each generation
   has its own issue ticket. The actual observation cites the published
   generation root even when the author's logical read names another root. *)
Datatype:
  rs_subscription = RSFeed num num num num num num num
End

Definition rs_selector_def:
  rs_selector (RSFeed caller branch slot world channel method arg) =
    [world;channel;method;arg]
End

Definition rs_issue_def:
  rs_issue (RSFeed caller branch slot world channel method arg) ticket root =
    [caller;branch;ticket;world;root;method;arg]
End

(* The donor ledger supplies the subscription, ticket, root, generation and
   optional row. A present row goes through opcode 7; an absent generation
   advances the subscription without producing a statement for the telescope. *)
Definition rs_observed_def:
  rs_observed env es subject q ticket root generation observation <=>
    rs_address env es subject /\ DROP 2 subject = DROP 2 (rs_selector q) /\
    0 < generation /\
    (case observation of NONE => T | SOME row => rs_admit (rs_issue q ticket root) row)
End

Theorem rs_channel_present:
  rs_observed env es [lw;lr;m;a] (RSFeed c b s w ch m' a') ticket root g (SOME row) <=>
  rs_address env es [lw;lr;m;a] /\ m = m' /\ a = a' /\ 0 < g /\
  ?v. row = [c;b;ticket;w;root;m;a;v]
Proof
  simp[rs_observed_def,rs_selector_def,rs_issue_def,rs_admit_exact] >> metis_tac[]
QED

Theorem rs_channel_absent:
  rs_observed env es [lw;lr;m;a] (RSFeed c b s w ch m' a') ticket root g NONE <=>
  rs_address env es [lw;lr;m;a] /\ m = m' /\ a = a' /\ 0 < g
Proof simp[rs_observed_def,rs_selector_def,CONJ_ASSOC]
QED

Triviality rs_operand_single:
  rs_operand env e x /\ rs_operand env e y ==> x = y
Proof simp[rs_operand_def,worker_returns_exact] >> metis_tac[CONS_11]
QED

Triviality rs_operands_single:
  !es xs ys. LIST_REL (rs_operand env) es xs /\ LIST_REL (rs_operand env) es ys ==>
    xs = ys
Proof
  Induct >> rpt gen_tac >> Cases_on `xs` >> Cases_on `ys` >>
  simp[] >> metis_tac[rs_operand_single]
QED

Theorem rs_subject_changed:
  rs_address env es current /\ subject <> current ==>
  ~rs_observed env es subject q ticket root generation observation
Proof rw[rs_observed_def] >> fs[rs_address_def] >> metis_tac[rs_operands_single]
QED

(* First issue at birth starts at zero; carrying a positive cursor requires
   a recorded predecessor on the same provider, channel, method and argument.
   Its caller/branch/slot and even its issue ticket stay historical. *)
Definition rs_after_def:
  rs_after q (NONE : (rs_subscription # num) option) = SOME 0 /\
  rs_after q (SOME (previous,generation)) =
    if 0 < generation /\ rs_selector q = rs_selector previous then SOME generation else NONE
End

Theorem rs_retain_addressed:
  rs_after (RSFeed c b s w ch m a) (SOME (RSFeed c' b' s' w' ch' m' a',g)) = SOME n <=>
    0 < g /\ w = w' /\ ch = ch' /\ m = m' /\ a = a' /\ n = g
Proof
  simp[rs_after_def,rs_selector_def] >> rw[] >> gvs[]
QED

(* Each materialized present or absent delivery consumes exactly the next
   generation. Caught-up and an exact retry leave the consumed cursor alone. *)
Definition rs_generations_def:
  rs_generations (after:num) [] = T /\
  rs_generations after (g::gs) = (g = SUC after /\ rs_generations g gs)
End

Theorem rs_generations_exact:
  !gs after. rs_generations after gs <=>
    gs = GENLIST (\i. SUC (after + i)) (LENGTH gs)
Proof
  Induct >> simp[rs_generations_def,GENLIST_CONS] >>
  rpt gen_tac >> Cases_on `h = SUC after` >> gvs[combinTheory.o_DEF,ADD_CLAUSES]
QED

Theorem rs_capture_then_extend:
  !xs after ys. rs_generations after (xs ++ ys) <=>
    rs_generations after xs /\ rs_generations (after + LENGTH xs) ys
Proof
  Induct >> simp[rs_generations_def] >> rpt gen_tac >>
  Cases_on `h = SUC after` >> gvs[ADD_CLAUSES,CONJ_ASSOC]
QED

(* A concrete address can depend on the originating branch even after it has
   been redirected to a fixed physical channel. Equal upstream answer words
   across two branches leave the argument unchanged but do not preserve the
   saved logical root. The physical observation keeps its own new ticket. *)
Theorem rs_branch_dependent_read:
  rs_observed [[c0;b0;s0;w0;r0;m0;a0;answer]]
    [Number lw;Field 0 1;Number m;Field 0 7] [lw;saved;m;answer]
    (RSFeed c b slot provider channel m answer) ticket root g (SOME row) <=>
  saved = b0 /\ 0 < g /\
    ?v. row = [c;b;ticket;provider;root;m;answer;v]
Proof
  simp[rs_channel_present,rs_address_exact,interpret_def,read_field_def,safe_index_def] >>
  metis_tac[]
QED
