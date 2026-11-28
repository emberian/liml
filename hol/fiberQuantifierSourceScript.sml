Theory fiberQuantifierSource
Ancestors
  derivedQueryQualification derivedQueryRanked derivedQueryLexical frontierReplay
  scopedOperationProgram residentSource residentExpr numpair list option arithmetic pair

(* Lexical source of calculus/fiber_quantifier.py with operation names resolved
   to slots. In a walker the cells are index, row.present, row.value, answer,
   tail. In the entry the ignored input still occupies cell zero. *)
Definition fqs_word_def:
  fqs_word (b:bool) = if b then 1:num else 0
End
Definition fqs_expr_def:
  fqs_expr e = SOExpr 0 [e]
End
Definition fqs_return_def:
  fqs_return e = SOReturn SOBool (fqs_expr e)
End
Definition fqs_op_def:
  fqs_op alias B e p = SOPerform alias SONat B (fqs_expr e) p
End
Definition fqs_walker_def:
  fqs_walker neutral reader pred self =
    let tail = fqs_op self SOBool (SOAdd (SOCell 0) (SOLit 1)) (fqs_return (SOCell 4));
        stop = fqs_return (SOLit (fqs_word (~neutral)));
        visit = fqs_op pred SOBool (SOCell 2)
              (if neutral then SOBranch (fqs_expr (SOCell 3)) tail stop
                          else SOBranch (fqs_expr (SOCell 3)) stop tail)
    in fqs_op reader (SOPair SOBool SONat) (SOCell 0)
         (SOBranch (fqs_expr (SOCell 1)) visit (fqs_return (SOLit (fqs_word neutral))))
End
Definition fqs_public_def:
  fqs_public neutral previous current fresh lost =
    let grow = fqs_op fresh SOBool (SOLit 0) (fqs_return (SOCell 2));
        rescan = fqs_op current SOBool (SOLit 0) (fqs_return (SOCell 4));
        reconsider = fqs_op lost (SOPair SOBool SONat) (SOLit 0)
          (SOBranch (fqs_expr (SOCell 2)) rescan (fqs_return (SOLit (fqs_word (~neutral)))))
    in fqs_op previous SOBool (SOLit 0)
         (if neutral then SOBranch (fqs_expr (SOCell 1)) grow reconsider
                     else SOBranch (fqs_expr (SOCell 1)) reconsider grow)
End

Datatype:
  fqs_observation = FQSValue so_type num | FQSFault | FQSAwait num so_type so_type num
End
Definition fqs_observe_def:
  fqs_observe SOFault = FQSFault /\
  fqs_observe (SOValue A v) = FQSValue A v /\
  fqs_observe (SORequest n A B i _ _ _) = FQSAwait n A B i
End
Definition fqs_machine_def:
  fqs_machine n db state =
    let (t,u) = af_walk (dql_step so_terms) db n state in (t,fqs_observe u)
End

(* All answered keys, including malformed returns, enter the trace. An
   unanswered key is visible as the frontier. This is the tape of one
   authored activation, so its recursive calls remain observable. *)
Definition fqs_ask_def:
  fqs_ask db opid B arg k =
    let key = (opid,SONat,B,arg)
    in case db key of
       NONE => ([],FQSAwait opid SONat B arg)
     | SOME w => let (t,u) = (if so_value B w then k w else ([],FQSFault))
                 in ((key,w)::t,u)
End
Definition fqs_result_def:
  fqs_result w = ([],FQSValue SOBool w)
End
Definition fqs_walk_dialog_def:
  fqs_walk_dialog db neutral reader pred self i =
    fqs_ask db reader (SOPair SOBool SONat) i (λrow.
      if nfst row = 0 then fqs_result (fqs_word neutral)
      else fqs_ask db pred SOBool (nsnd row) (λa.
        if a = fqs_word neutral then fqs_ask db self SOBool (i+1) fqs_result
        else fqs_result (fqs_word (~neutral))))
End
Definition fqs_port_dialog_def:
  fqs_port_dialog db neutral previous current fresh lost =
    fqs_ask db previous SOBool 0 (λa.
      if a = fqs_word neutral then fqs_ask db fresh SOBool 0 fqs_result
      else fqs_ask db lost (SOPair SOBool SONat) 0 (λrow.
        if nfst row = 0 then fqs_result (fqs_word (~neutral))
        else fqs_ask db current SOBool 0 fqs_result))
End

Theorem fqs_terminal[simp]:
  (!k. fqs_machine k db (SOValue B a) = ([],FQSValue B a)) /\
  (!k. fqs_machine k db SOFault = ([],FQSFault))
Proof
  conj_tac >> Cases >>
  simp[fqs_machine_def,af_walk_def,af_transition_def,dql_step_def,fqs_observe_def]
QED

(* A callee in the recursive-query interface contributes a value with no
   evidence rows. The lexical frame grows by the return's typed leaves. *)
Theorem fqs_machine_request:
  fqs_machine (SUC k) db (SORequest alias SONat B arg cells [] body) =
  fqs_ask db alias B arg (λw. fqs_machine k db
    (so_run_with so_terms (cells ++ so_leaves B w) [] [] (so_capture 0 0 0 body)))
Proof
  Cases_on `db (alias,SONat,B,arg)` >>
  simp[fqs_machine_def,dql_step_def,af_walk_def,af_transition_def,
       fqs_observe_def,fqs_ask_def,LET_THM] >>
  Cases_on `so_value B x` >> simp[]
  >- (Cases_on `af_walk (dql_step so_terms) db k
       (so_run_with so_terms (cells ++ so_leaves B x) [] [] (so_capture 0 0 0 body))` >> simp[]) >>
  Cases_on `k` >> simp[dql_step_def,af_walk_def,af_transition_def,fqs_observe_def]
QED

Triviality fqs_ask_cong:
  (!w. so_value B w ==> k w = h w) ==>
  fqs_ask db a B i k = fqs_ask db a B i h
Proof strip_tac >> Cases_on `db (a,SONat,B,i)` >> simp[fqs_ask_def] >>
  Cases_on `so_value B x` >> simp[]
QED

local
  val lexical = simp[so_run_with_def,so_capture_def,so_read_def,so_terms_def,
     so_one_def,so_take_def,so_bind_expression_def,so_lower_def,interpret_def,
     so_env_def,so_cell_def,read_field_def,safe_index_def,so_leaves_def,
     fqs_walker_def,fqs_public_def,fqs_op_def,fqs_return_def,fqs_expr_def,
     fqs_word_def,fqs_result_def,LET_THM,fqs_machine_request];
  val branch = irule fqs_ask_cong >> gen_tac >> simp[so_value_def] >> strip_tac;
in
Theorem fqs_walker_source:
  fqs_machine (SUC (SUC (SUC k))) db
    (so_run_with so_terms [i] [] [] (fqs_walker neutral reader pred self)) =
  fqs_walk_dialog db neutral reader pred self i
Proof
  Cases_on `neutral` >> simp[fqs_walk_dialog_def] >> lexical >>
  branch >> Cases_on `nfst w = 0` >> lexical >>
  `nfst w = 1` by decide_tac >> lexical >>
  branch >> Cases_on `w' = 0` >> lexical >>
  TRY (`w' = 1` by decide_tac >> lexical) >>
  branch >> Cases_on `w'' = 0` >> lexical >>
  TRY (`w'' = 1` by decide_tac >> lexical)
QED

Theorem fqs_public_source:
  fqs_machine (SUC (SUC (SUC k))) db
    (so_run_with so_terms [ignored] [] [] (fqs_public neutral previous current fresh lost)) =
  fqs_port_dialog db neutral previous current fresh lost
Proof
  Cases_on `neutral` >> simp[fqs_port_dialog_def] >> lexical >>
  branch >> Cases_on `w = 0` >> lexical >>
  TRY (`w = 1` by decide_tac >> lexical) >>
  branch >> TRY (Cases_on `nfst w' = 0` >> lexical >>
                 `nfst w' = 1` by decide_tac >> lexical >> branch) >>
  lexical
QED
end

Definition fqs_publish_def:
  fqs_publish (FQSValue B w) = (if B = SOBool /\ w <= 1 then SOME w else NONE) /\
  fqs_publish FQSFault = NONE /\
  fqs_publish (FQSAwait f A B x) = NONE
End

Triviality fqs_finish:
  dqr_finish (dqq_admit (slot,SONat,SOBool,i)) (dql_step so_terms)
      (af_walk (dql_step so_terms) db n state) =
  fqs_publish (SND (fqs_machine n db state))
Proof
  Cases_on `af_walk (dql_step so_terms) db n state` >> rename1 `af_walk _ _ _ _ = (t,u)` >>
  Cases_on `u` >> simp[fqs_machine_def,fqs_publish_def,dqr_finish_def,LET_THM,
    dqq_admit_def,dql_step_def,fqs_observe_def,so_value_def] >> rw[] >> gvs[dqq_admit_def]
QED

Triviality fqs_worker:
  dqq_worker so_terms primitives methods dqq_admit (dqq_budget methods) distance physical
       (slot,SONat,SOBool,i) =
  fqs_publish (SND (fqs_machine (so_depth (methods slot))
    (physical o dqr_import (primitives o FST) distance)
    (so_run_with so_terms [i] [] [] (methods slot))))
Proof
  simp[dqq_worker_refines,dqr_lower_body,dqr_eval_def,dqq_entry_def,dqq_budget_def,
       so_leaves_def,fqs_finish]
QED

local
  val depth = simp[fqs_walker_def,fqs_public_def,fqs_op_def,fqs_return_def,LET_THM,so_depth_def];
in
Triviality fqs_walker_budget:
  ?k. so_depth (fqs_walker neutral reader pred self) = SUC (SUC (SUC k))
Proof Cases_on `neutral` >> depth >> simp[GSYM ADD1] >> decide_tac
QED
Triviality fqs_public_budget:
  ?k. so_depth (fqs_public neutral previous current fresh lost) = SUC (SUC (SUC k))
Proof Cases_on `neutral` >> depth >> simp[GSYM ADD1] >> decide_tac
QED
end

(* Rank qualification routes internal imports through the next physical panel
   and primitive imports through the shared receiving cut. The actual worker
   publishes the same result as the local dialogue at that routed database. *)
Theorem fqs_walker_worker:
  methods slot = fqs_walker neutral reader pred self ==>
  dqq_worker so_terms primitives methods dqq_admit (dqq_budget methods) distance physical
       (slot,SONat,SOBool,i) =
  fqs_publish (SND (fqs_walk_dialog (physical o dqr_import (primitives o FST) distance)
                        neutral reader pred self i))
Proof
  strip_tac >>
  qspecl_then [`neutral`,`reader`,`pred`,`self`] strip_assume_tac
    (Q.GENL [`neutral`,`reader`,`pred`,`self`] fqs_walker_budget) >>
  simp[fqs_worker,fqs_walker_source]
QED

Theorem fqs_public_worker:
  methods slot = fqs_public neutral previous current fresh lost ==>
  dqq_worker so_terms primitives methods dqq_admit (dqq_budget methods) distance physical
       (slot,SONat,SOBool,ignored) =
  fqs_publish (SND (fqs_port_dialog (physical o dqr_import (primitives o FST) distance)
                        neutral previous current fresh lost))
Proof
  strip_tac >>
  qspecl_then [`neutral`,`previous`,`current`,`fresh`,`lost`] strip_assume_tac
    (Q.GENL [`neutral`,`previous`,`current`,`fresh`,`lost`] fqs_public_budget) >>
  simp[fqs_worker,fqs_public_source]
QED
