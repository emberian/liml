Theory scopedOperationProgram
Ancestors residentSource residentExpr numpair option list pair arithmetic

Datatype:
  so_type = SONat | SOBool | SOPair so_type so_type
End

(* A single word travels in a statement. The declared boundary type determines
   how to expose its leaves to independently authored scalar code. *)
Definition so_value_def:
  so_value SONat n = T /\ so_value SOBool n = (n <= 1) /\
  so_value (SOPair A B) n = (so_value A (nfst n) /\ so_value B (nsnd n))
End
Definition so_leaves_def:
  so_leaves SONat n = [n] /\ so_leaves SOBool n = [n] /\
  so_leaves (SOPair A B) n = so_leaves A (nfst n) ++ so_leaves B (nsnd n)
End
Definition so_take_def:
  so_take SONat ws = (case ws of [] => NONE | x::rest => SOME(x,rest)) /\
  so_take SOBool ws = (case ws of [] => NONE | x::rest => if x <= 1 then SOME(x,rest) else NONE) /\
  so_take (SOPair A B) ws = OPTION_BIND (so_take A ws) (λ(x,rest).
      OPTION_MAP (λ(y,r). (npair x y,r)) (so_take B rest))
End
Definition so_one_def:
  so_one A ws = case so_take A ws of SOME (n,[]) => SOME n | _ => NONE
End
Theorem so_cantor:
  npair x y = ((x+y)*(x+y+1)) DIV 2 + y
Proof simp[npair_def,tri_formula]
QED
Theorem so_take_exact:
  !A ws n rest. so_take A ws = SOME(n,rest) <=> so_value A n /\ ws = so_leaves A n ++ rest
Proof
  Induct >> rpt gen_tac
  >- (Cases_on `ws` >> simp[so_take_def,so_value_def,so_leaves_def])
  >- (Cases_on `ws` >> simp[so_take_def,so_value_def,so_leaves_def] >> metis_tac[]) >>
  simp[so_take_def,so_value_def,so_leaves_def,AllCaseEqs(),EXISTS_PROD,OPTION_BIND_SOME,OPTION_MAP_EQ_SOME] >>
  eq_tac >> rpt strip_tac >> gvs[] >> metis_tac[npair,APPEND_ASSOC]
QED
Theorem so_one_exact:
  so_one A leaves = SOME n <=> so_value A n /\ leaves = so_leaves A n
Proof simp[so_one_def,AllCaseEqs(),EXISTS_PROD,so_take_exact]
QED

Datatype:
  so_scalar = SOLit num | SOCell num | SOEvidence num num | SOAdd so_scalar so_scalar
            | SOEq so_scalar so_scalar | SOIf so_scalar so_scalar so_scalar
End
Definition so_cell_def:
  so_cell (n:num) = [0;0;0;0;0;0;0;n]
End
Definition so_env_def:
  so_env cells evidence = MAP so_cell cells ++ evidence
End
Definition so_lower_def:
  so_lower n (SOLit x) = Number x /\
  so_lower n (SOCell i) = Field i 7 /\
  so_lower n (SOEvidence i f) = Field (n+i) f /\
  so_lower n (SOAdd a b) = AddExpr (so_lower n a) (so_lower n b) /\
  so_lower n (SOEq a b) = EqualExpr (so_lower n a) (so_lower n b) /\
  so_lower n (SOIf t a b) = SelectExpr (so_lower n t) (so_lower n a) (so_lower n b)
End
Definition so_scoped_def:
  so_scoped n (SOLit x) = T /\ so_scoped n (SOCell i) = (i < n) /\
  so_scoped n (SOEvidence i f) = (f < 8) /\
  so_scoped n (SOAdd a b) = (so_scoped n a /\ so_scoped n b) /\
  so_scoped n (SOEq a b) = (so_scoped n a /\ so_scoped n b) /\
  so_scoped n (SOIf t a b) = (so_scoped n t /\ so_scoped n a /\ so_scoped n b)
End
Definition so_terms_def:
  so_terms cells evidence [] = SOME [] /\
  so_terms cells evidence (p::ps) =
    OPTION_BIND (interpret (so_env cells evidence) (so_lower (LENGTH cells) p))
      (λv. OPTION_MAP (CONS v) (so_terms cells evidence ps))
End

(* The source compiler resolves each lexical operation alias to a slot. Each
   true/false branch has its own continuation. At a performance the elaborated
   argument is evaluated before examining the supplied chronological replies. *)
(* Lexical row selectors are resolved when their own call returns. The
   optional row index is NONE for the outer return, SOME i for row i in
   that demand's own postorder journal. Pending slots count call binders
   from the innermost. Absolute slots remain stable when the journal grows. *)
Datatype:
  so_selector = SOPending num (num option) | SOAt num | SOMissing
End
Definition so_bind_selector_def:
  so_bind_selector d base n (SOPending i which) =
    (if i <> d then SOPending i which else
      case which of NONE => if n = 0 then SOMissing else SOAt (base + (n-1))
                  | SOME j => if j < n then SOAt (base+j) else SOMissing) /\
  so_bind_selector d base n (SOAt j) = SOAt j /\
  so_bind_selector d base n SOMissing = SOMissing
End
Definition so_gather_def:
  so_gather rows [] = SOME [] /\
  so_gather rows (SOAt j::js) = OPTION_BIND (oEL j rows) (λr. OPTION_MAP (CONS r) (so_gather rows js)) /\
  so_gather rows (SOPending d i::js) = NONE /\ so_gather rows (SOMissing::js) = NONE
End
Datatype:
  so_expression = SOExpr num (so_scalar list) | SOSelect num (so_selector list) (so_scalar list)
End
Definition so_read_def:
  so_read eval cells rows (SOExpr need ts) =
    (if need <= LENGTH rows then eval cells (TAKE need rows) ts else NONE) /\
  so_read eval cells rows (SOSelect need js ts) =
    (if need <= LENGTH rows then OPTION_BIND (so_gather rows js)
      (λselection. eval cells (TAKE need rows ++ selection) ts) else NONE)
End
Definition so_bind_expression_def:
  so_bind_expression d base n (SOExpr need ts) = SOExpr need ts /\
  so_bind_expression d base n (SOSelect need js ts) =
    SOSelect need (MAP (so_bind_selector d base n) js) ts
End
Datatype:
  so_program = SOReturn so_type so_expression | SOBranch so_expression so_program so_program
             | SOPerform num so_type so_type so_expression so_program
End
Definition so_capture_def:
  so_capture d base n (SOReturn A x) = SOReturn A (so_bind_expression d base n x) /\
  so_capture d base n (SOBranch x l r) = SOBranch (so_bind_expression d base n x)
      (so_capture d base n l) (so_capture d base n r) /\
  so_capture d base n (SOPerform alias A B x k) = SOPerform alias A B (so_bind_expression d base n x)
      (so_capture (SUC d) base n k)
End
Definition so_depth_def:
  so_depth (SOReturn A x) = 0 /\
  so_depth (SOBranch x l r) = SUC (so_depth l + so_depth r) /\
  so_depth (SOPerform alias A B x k) = SUC (so_depth k)
End
Theorem so_capture_depth[simp]:
  !p d start n. so_depth (so_capture d start n p) = so_depth p
Proof Induct >> simp[so_depth_def,so_capture_def]
QED
Datatype:
  so_result = SOFault | SOValue so_type num
            | SORequest num so_type so_type num (num list) (num list list) so_program
End
Definition so_run_with_def:
  so_run_with eval cells rows replies (SOReturn A ts) =
    (case replies of [] =>
       (case OPTION_BIND (so_read eval cells rows ts) (so_one A) of NONE => SOFault | SOME n => SOValue A n)
     | _ => SOFault) /\
  so_run_with eval cells rows replies (SOBranch b yes no) =
    (case so_read eval cells rows b of SOME [0] => so_run_with eval cells rows replies no
     | SOME [1] => so_run_with eval cells rows replies yes | _ => SOFault) /\
  so_run_with eval cells rows replies (SOPerform alias A B ts tail) =
    (case OPTION_BIND (so_read eval cells rows ts) (so_one A) of NONE => SOFault | SOME arg =>
      case replies of [] => SORequest alias A B arg cells rows tail
      | (answer,newRows)::rest => if so_value B answer then
          so_run_with eval (cells ++ so_leaves B answer) (rows ++ newRows) rest
             (so_capture 0 (LENGTH rows) (LENGTH newRows) tail) else SOFault)
Termination
  WF_REL_TAC `measure (λ(eval,cells,rows,replies,p). so_depth p)` >> simp[so_depth_def]
End
Definition so_run_def:
  so_run = so_run_with so_terms
End

(* Rerunning source with an extended answer history resumes its exact lexical
   continuation. External evidence is appended separately from its bound leaves. *)
Theorem so_resume_request:
  !eval cells rows history p. !alias A B arg saved evidence tail.
    so_run_with eval cells rows history p = SORequest alias A B arg saved evidence tail ==>
    !answer newRows rest.
      so_run_with eval cells rows (history ++ (answer,newRows)::rest) p =
        if so_value B answer then
          so_run_with eval (saved ++ so_leaves B answer) (evidence ++ newRows) rest
            (so_capture 0 (LENGTH evidence) (LENGTH newRows) tail) else SOFault
Proof
  recInduct so_run_with_ind >> rpt conj_tac >> rpt gen_tac
  >- (Cases_on `replies` >> simp[so_run_with_def] >> BasicProvers.every_case_tac >> simp[])
  >- (Cases_on `so_read eval cells rows b` >> simp[so_run_with_def] >> Cases_on `x` >> simp[] >>
      Cases_on `t` >> simp[] >> Cases_on `h=0` >> simp[] >> Cases_on `h=1` >> simp[]) >>
  Cases_on `OPTION_BIND (so_read eval cells rows ts) (so_one A)` >> simp[so_run_with_def] >>
  Cases_on `replies` >> simp[] >> PairCases_on `h` >> Cases_on `so_value B h0` >> simp[]
QED
