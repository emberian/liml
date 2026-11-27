Theory residentExpr
Ancestors
  arithmetic list option

(* Fields 0..6 are caller, branch, slot, world, root, method and argument.
   Field 7 is the answer. These definitions say what a statement claims;
   the caller's evidence profile supplies its provenance. *)
Definition row_matches_def:
  row_matches ([]:num list) (row:num list) = (LENGTH row = 1) /\
  row_matches (h::t) row =
    (case row of [] => F | x::xs => h = x /\ row_matches t xs)
End

Definition admit_row_def:
  admit_row (question:num list) row =
    (LENGTH question = 7 /\ row_matches question row)
End

Definition safe_index_def:
  safe_index [] (i:num) = NONE /\
  safe_index (h::t) i =
    if i = 0 then SOME h else safe_index t (i - 1)
End

Definition read_field_def:
  read_field (env:num list list) i f =
    if f < 8 then
      (case safe_index env i of NONE => NONE | SOME row => safe_index row f)
    else NONE
End

(* The phase tracks how many operand words remain in the current instruction.
   One machine step consumes one natural, including immediate operands. *)
Datatype:
  expr_phase = OpPhase | LiteralPhase | RowPhase | FieldPhase num
End

Definition expr_step_def:
  expr_step env phase (stk:num list) (tok:num) =
    case phase of
      OpPhase =>
        if tok = 0 then SOME (LiteralPhase,stk)
        else if tok = 1 then SOME (RowPhase,stk)
        else if tok = 2 then
          (case stk of b::a::xs => SOME (OpPhase,(a+b)::xs) | _ => NONE)
        else if tok = 3 then
          (case stk of b::a::xs => SOME (OpPhase,(if a = b then 1 else 0)::xs)
                     | _ => NONE)
        else if tok = 4 then
          (case stk of e::t::c::xs => SOME (OpPhase,(if c = 0 then e else t)::xs)
                     | _ => NONE)
        else NONE
    | LiteralPhase => SOME (OpPhase,tok::stk)
    | RowPhase => SOME (FieldPhase tok,stk)
    | FieldPhase i =>
        (case read_field env i tok of
           NONE => NONE
         | SOME v => SOME (OpPhase,v::stk))
End

Definition expr_run_def:
  expr_run [] env phase stk =
    (if phase = OpPhase then (case stk of [v] => SOME v | _ => NONE) else NONE) /\
  expr_run (tok::rest) env phase stk =
    (case expr_step env phase stk tok of
       NONE => NONE
     | SOME (next,values) => expr_run rest env next values)
End

Definition eval_expr_def:
  eval_expr env code = expr_run code env OpPhase []
End

Theorem row_matches_exact:
  !q row. row_matches q row <=> ?v. row = q ++ [v]
Proof
  Induct >> Cases_on `row` >> simp[row_matches_def]
  >> Cases_on `t` >> simp[] >> metis_tac[]
QED

Theorem admission_exact:
  admit_row q row <=> LENGTH q = 7 /\ ?v. row = q ++ [v]
Proof
  simp[admit_row_def, row_matches_exact]
QED

Theorem wrong_question_same_answer:
  q <> q' ==> ~admit_row q (q' ++ [v])
Proof
  simp[admission_exact]
QED

(* The single-step fill and composition with the whole remaining expression.
   Both a malformed row and a correctly shaped answer to another question
   fail before the continuation can inspect any value. *)
Definition fill_reply_def:
  fill_reply q env row = if admit_row q row then SOME (env ++ [row]) else NONE
End

Theorem resume_expression_exact:
  OPTION_BIND (fill_reply q env row) (\env'. eval_expr env' code) = SOME result <=>
    LENGTH q = 7 /\ ?v. row = q ++ [v] /\
      eval_expr (env ++ [q ++ [v]]) code = SOME result
Proof
  rw[fill_reply_def, admission_exact] >> metis_tac[]
QED

Theorem projected_field:
  eval_expr env [1; i; f] = read_field env i f
Proof
  simp[eval_expr_def, expr_run_def, expr_step_def] >>
  Cases_on `read_field env i f` >> simp[expr_run_def]
QED

Theorem step_read_agreement:
  (!i f. read_field e i f = read_field e' i f) ==>
  expr_step e phase stk tok = expr_step e' phase stk tok
Proof
  Cases_on `phase` >> simp[expr_step_def]
QED

Theorem run_read_agreement:
  !code env other phase stk.
    (!i f. read_field env i f = read_field other i f) ==>
    expr_run code env phase stk = expr_run code other phase stk
Proof
  Induct >> rw[expr_run_def] >>
  `expr_step env phase stk h = expr_step other phase stk h`
    by metis_tac[step_read_agreement] >>
  pop_assum SUBST1_TAC >>
  Cases_on `expr_step other phase stk h` >> simp[] >>
  PairCases_on `x` >> simp[]
QED

Theorem all_expressions_agree_iff_fields_agree:
  (!c. eval_expr env c = eval_expr other c) <=>
  (!i f. read_field env i f = read_field other i f)
Proof
  eq_tac >- metis_tac[projected_field] >>
  rw[eval_expr_def] >> irule run_read_agreement >> simp[]
QED

(* Already-returned expressions are stable as new replies arrive. The result
   is directional: a previously unavailable field can become available. *)
Theorem safe_index_append_some:
  !xs i v suffix. safe_index xs i = SOME v ==>
    safe_index (xs ++ suffix) i = SOME v
Proof
  Induct >> rw[safe_index_def] >> gvs[AllCaseEqs()] >> metis_tac[]
QED

Theorem read_field_append_some:
  !env i f v suffix. read_field env i f = SOME v ==>
    read_field (env ++ suffix) i f = SOME v
Proof
  rw[read_field_def] >> gvs[AllCaseEqs()] >> metis_tac[safe_index_append_some]
QED

Theorem expr_step_read_extension:
  !env other phase stk tok next.
    (!i f v. read_field env i f = SOME v ==> read_field other i f = SOME v) /\
    expr_step env phase stk tok = SOME next ==>
    expr_step other phase stk tok = SOME next
Proof
  Cases_on `phase` >> rw[expr_step_def] >> gvs[AllCaseEqs()] >> metis_tac[]
QED

Theorem expr_run_read_extension:
  !code env other phase stk v.
    (!i f n. read_field env i f = SOME n ==> read_field other i f = SOME n) /\
    expr_run code env phase stk = SOME v ==> expr_run code other phase stk = SOME v
Proof
  Induct >> simp[expr_run_def] >> rw[] >> gvs[AllCaseEqs()] >>
  metis_tac[expr_step_read_extension]
QED

Theorem eval_expr_append_evidence:
  !env code v suffix. eval_expr env code = SOME v ==>
    eval_expr (env ++ suffix) code = SOME v
Proof
  rw[eval_expr_def] >> metis_tac[expr_run_read_extension, read_field_append_some]
QED

Theorem new_evidence_enables_read:
  eval_expr [] [1;0;7] = NONE /\
  eval_expr [[0;0;0;1;0;0;0;23]] [1;0;7] = SOME 23
Proof
  EVAL_TAC
QED
