Theory fiberQuantifierPeek
Ancestors fiberQuantifierSource fiberQuantifierEvidence derivedQueryQualification
  derivedQueryRanked derivedQueryLexical frontierReplay scopedOperationProgram
  residentSource residentExpr numpair list rich_list option arithmetic pair

Definition fqp_width_def:
  fqp_width SONat = 1n /\ fqp_width SOBool = 1 /\
  fqp_width (SOPair A B) = fqp_width A + fqp_width B
End
Theorem fqp_leaf_width[simp]:
  !A v. LENGTH (so_leaves A v) = fqp_width A
Proof Induct >> simp[so_leaves_def,fqp_width_def]
QED
Definition fqp_vars_def:
  fqp_vars i 0 = [] /\ fqp_vars i (SUC n) = SOCell i::fqp_vars (SUC i) n
End
Triviality fqp_ix:
  !cs i. safe_index cs i = oEL i cs
Proof Induct >> Cases_on `i` >> simp[safe_index_def,oEL_def]
QED
Triviality fqp_cell_read:
  interpret (so_env cs []) (Field j 7) = oEL j cs
Proof
  simp[interpret_def,so_env_def,read_field_def,fqp_ix,oEL_THM] >>
  Cases_on `j < LENGTH cs` >> simp[EL_MAP,so_cell_def,oEL_def]
QED
Triviality fqp_oappend:
  oEL i (xs ++ ys) = if i < LENGTH xs then oEL i xs else oEL (i-LENGTH xs) ys
Proof
  Cases_on `i < LENGTH xs` >> simp[oEL_THM,EL_APPEND_EQN] >> rw[] >> fs[] >> decide_tac
QED
Triviality fqp_vars_run:
  !xs i. (!j. j < LENGTH xs ==> oEL (i+j) cs = SOME (EL j xs)) ==>
    so_terms cs [] (fqp_vars i (LENGTH xs)) = SOME xs
Proof
  Induct >- simp[fqp_vars_def,so_terms_def] >> rpt gen_tac >> strip_tac >>
  `oEL i cs = SOME h` by (first_x_assum (qspec_then `0` mp_tac) >> simp[]) >>
  `!j. j < LENGTH xs ==> oEL (SUC i+j) cs = SOME (EL j xs)`
    by (rpt strip_tac >> qpat_x_assum `!j. j < LENGTH (h::_) ==> _`
       (qspec_then `SUC j` mp_tac) >> simp[ADD_CLAUSES]) >>
  `so_terms cs [] (fqp_vars (SUC i) (LENGTH xs)) = SOME xs` by metis_tac[] >>
  simp[fqp_vars_def,so_terms_def,so_lower_def,fqp_cell_read]
QED
Triviality fqp_subject:
  so_terms (i::tag::so_leaves A key) [] (fqp_vars 2 (fqp_width A)) =
    SOME (so_leaves A key)
Proof
  mp_tac (Q.SPECL [`so_leaves A key`,`2`]
    (Q.INST [`cs` |-> `i::tag::so_leaves A key`] fqp_vars_run)) >>
  simp[oEL_THM,EL_CONS,DECIDE ``!j. PRE (PRE (j+2)) = j``]
QED

Definition fqp_status_def:
  fqp_status = SOPair SOBool SOBool
End
Definition fqp_encode_def:
  fqp_encode NONE = npair 0 0 /\
  fqp_encode (SOME b) = npair 1 (fqs_word b)
End
Definition fqp_return_def:
  fqp_return k v = SOReturn fqp_status (SOExpr 0 [k;v])
End
Definition fqp_eq_def:
  fqp_eq start a = fqs_expr
    (SOIf (SOEq (SOCell start) (SOLit 1))
          (SOEq (SOCell (start+1)) (SOLit (fqs_word a))) (SOLit 0))
End

(* Lexical elaboration of partial_declarations, after resolving the three
   import slots. Product equality compares the present bit first. A member
   with nested product type occupies exactly width A consecutive cells. *)
Definition fqp_source_def:
  fqp_source A a reader peek self =
    let known = fqp_width A + 2; tail = known + 2;
        absent = fqp_return (SOLit 0) (SOLit 0);
        answer = fqp_return (SOCell tail) (SOCell (tail+1));
        merge = SOBranch (fqs_expr (SOCell known)) answer
                  (SOBranch (fqp_eq tail a) answer absent);
        later = fqs_op self fqp_status (SOAdd (SOCell 0) (SOLit 1)) merge;
        hit = fqp_return (SOLit 1) (SOLit (fqs_word a));
        visit = SOPerform peek A fqp_status (SOExpr 0 (fqp_vars 2 (fqp_width A)))
                  (SOBranch (fqp_eq known a) hit later)
    in fqs_op reader (SOPair SOBool A) (SOCell 0)
         (SOBranch (fqs_expr (SOCell 1)) visit
           (fqp_return (SOLit 1) (SOLit (fqs_word (~a)))))
End

Definition fqp_ask_def:
  fqp_ask db opid A B arg k =
    let key = (opid,A,B,arg) in
    case db key of
      NONE => ([],FQSAwait opid A B arg)
    | SOME w => let (t,u) = (if so_value B w then k w else ([],FQSFault))
                in ((key,w)::t,u)
End
Definition fqp_result_def:
  fqp_result w = ([],FQSValue fqp_status w)
End
Definition fqp_hit_def:
  fqp_hit a w <=> nfst w = 1 /\ nsnd w = fqs_word a
End
Definition fqp_merge_def:
  fqp_merge a known tail =
    if nfst known = 1 \/ fqp_hit a tail then tail else fqp_encode NONE
End
Definition fqp_dialog_def:
  fqp_dialog A a db reader peek self i =
    fqp_ask db reader SONat (SOPair SOBool A) i (λrow.
      if nfst row = 0 then fqp_result (fqp_encode (SOME (~a)))
      else fqp_ask db peek A fqp_status (nsnd row) (λknown.
        if fqp_hit a known then fqp_result (fqp_encode (SOME a))
        else fqp_ask db self SONat fqp_status (i+1) (λtail.
               fqp_result (fqp_merge a known tail))))
End

Theorem fqp_machine_request:
  fqs_machine (SUC k) db (SORequest alias A B arg cells [] body) =
  fqp_ask db alias A B arg (λw. fqs_machine k db
    (so_run_with so_terms (cells ++ so_leaves B w) [] [] (so_capture 0 0 0 body)))
Proof
  Cases_on `db (alias,A,B,arg)` >>
  simp[fqs_machine_def,dql_step_def,af_walk_def,af_transition_def,
       fqs_observe_def,fqp_ask_def,LET_THM] >>
  Cases_on `so_value B x` >> simp[]
  >- (Cases_on `af_walk (dql_step so_terms) db k
       (so_run_with so_terms (cells ++ so_leaves B x) [] [] (so_capture 0 0 0 body))` >> simp[]) >>
  Cases_on `k` >> simp[dql_step_def,af_walk_def,af_transition_def,fqs_observe_def]
QED
Theorem fqp_ask_cong:
  (!w. so_value B w ==> k w = h w) ==>
  fqp_ask db n A B i k = fqp_ask db n A B i h
Proof strip_tac >> Cases_on `db (n,A,B,i)` >> simp[fqp_ask_def] >>
  Cases_on `so_value B x` >> simp[]
QED

Triviality fqp_roundtrip:
  so_value A w ==> so_one A (so_leaves A w) = SOME w
Proof simp[so_one_exact]
QED

Triviality fqp_take_self:
  so_value A w ==> so_take A (so_leaves A w) = SOME (w,[])
Proof simp[so_take_exact]
QED

Triviality fqp_offsets:
  (oEL (fqp_width A+2) (i::tag::(so_leaves A v ++ rest)) = oEL 0 rest) /\
  (oEL (fqp_width A+3) (i::tag::(so_leaves A v ++ rest)) = oEL 1 rest) /\
  (oEL (fqp_width A+4) (i::tag::(so_leaves A v ++ rest)) = oEL 2 rest) /\
  (oEL (fqp_width A+5) (i::tag::(so_leaves A v ++ rest)) = oEL 3 rest)
Proof
  simp[DECIDE ``!k. k+2=SUC(SUC k) /\ k+3=SUC(SUC(SUC k)) /\
         k+4=SUC(SUC(SUC(SUC k))) /\ k+5=SUC(SUC(SUC(SUC(SUC k))))``,
       oEL_def,fqp_oappend,DECIDE ``!k. SUC(SUC k)-k=2 /\ SUC(SUC(SUC k))-k=3``]
QED

local
  val lexical = simp[so_run_with_def,so_capture_def,so_read_def,so_terms_def,
     so_one_def,so_take_def,so_bind_expression_def,so_lower_def,interpret_def,
     fqp_cell_read,fqp_oappend,so_leaves_def,fqp_source_def,fqp_status_def,
     fqp_eq_def,fqp_return_def,fqs_op_def,fqs_expr_def,fqs_word_def,
     fqp_result_def,fqp_encode_def,fqp_hit_def,fqp_merge_def,LET_THM,
     fqp_machine_request,fqp_subject,fqp_roundtrip,fqp_take_self,fqp_offsets,oEL_def,npair];
  val branch = irule fqp_ask_cong >> gen_tac >> simp[so_value_def] >> strip_tac;
in
Theorem fqp_source_run:
  fqs_machine (SUC (SUC (SUC k))) db
    (so_run_with so_terms [i] [] [] (fqp_source A a reader peek self)) =
  fqp_dialog A a db reader peek self i
Proof
  Cases_on `a` >> simp[fqp_dialog_def] >> lexical >> branch >>
  Cases_on `nfst w = 0` >> lexical >>
  `nfst w = 1` by decide_tac >> lexical >>
  branch >> Cases_on `nfst w' = 0` >> Cases_on `nsnd w' = 0` >>
  TRY (`nfst w' = 1` by decide_tac) >> TRY (`nsnd w' = 1` by decide_tac) >>
  lexical >> branch >> Cases_on `nfst w'' = 0` >> Cases_on `nsnd w'' = 0` >>
  TRY (`nfst w'' = 1` by decide_tac) >> TRY (`nsnd w'' = 1` by decide_tac) >>
  lexical
QED
end

Definition fqp_publish_def:
  fqp_publish (FQSValue B w) =
    (if B = fqp_status /\ so_value B w then SOME w else NONE) /\
  fqp_publish FQSFault = NONE /\
  fqp_publish (FQSAwait id A B arg) = NONE
End
Triviality fqp_finish:
  dqr_finish (dqq_admit (slot,SONat,fqp_status,i)) (dql_step so_terms)
    (af_walk (dql_step so_terms) db n state) =
  fqp_publish (SND (fqs_machine n db state))
Proof
  Cases_on `af_walk (dql_step so_terms) db n state` >> rename1 `af_walk _ _ _ _ = (t,u)` >>
  Cases_on `u` >> simp[fqs_machine_def,fqp_publish_def,dqr_finish_def,LET_THM,
       dqq_admit_def,dql_step_def,fqs_observe_def,so_value_def] >> rw[] >> gvs[dqq_admit_def]
QED
Triviality fqp_budget:
  ?k. so_depth (fqp_source A a reader peek self) = SUC (SUC (SUC k))
Proof simp[fqp_source_def,fqs_op_def,fqp_return_def,LET_THM,so_depth_def,GSYM ADD1]
QED
Theorem fqp_worker:
  methods slot = fqp_source A a reader peek self ==>
  dqq_worker so_terms primitives methods dqq_admit (dqq_budget methods) distance physical
    (slot,SONat,fqp_status,i) =
  fqp_publish (SND (fqp_dialog A a (physical o dqr_import (primitives o FST) distance)
    reader peek self i))
Proof
  strip_tac >>
  qspecl_then [`A`,`a`,`reader`,`peek`,`self`] strip_assume_tac
    (Q.GENL [`A`,`a`,`reader`,`peek`,`self`] fqp_budget) >>
  simp[dqq_worker_refines,dqr_lower_body,dqr_eval_def,dqq_entry_def,dqq_budget_def,
       so_leaves_def,fqp_finish,fqp_source_run]
QED
