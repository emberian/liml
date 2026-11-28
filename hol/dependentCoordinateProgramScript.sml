Theory dependentCoordinateProgram
Ancestors
  openImage alist list option pair arithmetic

(* Row 0 contains the candidate in its first field and the current call in
   its tail. The remaining rows form an immutable history. All indexing is
   checked. An absent field can be recovered explicitly by an authored term. *)
Datatype:
  dcp_term = DCPFail | DCPConst num | DCPField num num
           | DCPLookup ((num # num) list) dcp_term
           | DCPIf dcp_term dcp_term dcp_term dcp_term
           | DCPThen dcp_term dcp_term | DCPOrElse dcp_term dcp_term
           | DCPRows | DCPWidth num
End

Definition dcp_focus_def:
  dcp_focus x [] = [[x]] /\
  dcp_focus x ([]::past) = [x]::past /\
  dcp_focus x ((y::row)::past) = (x::row)::past
End

Definition dcp_eval_def:
  dcp_eval DCPFail (rows:num list list) = NONE /\
  dcp_eval (DCPConst n) rows = SOME n /\
  dcp_eval (DCPField i j) rows =
    OPTION_BIND (oi_fetch rows i) (λrow. oi_fetch row j) /\
  dcp_eval (DCPLookup table p) rows =
    OPTION_BIND (dcp_eval p rows) (ALOOKUP table) /\
  dcp_eval (DCPIf p q yes no) rows =
    (case dcp_eval p rows of NONE => NONE | SOME x =>
     case dcp_eval q rows of NONE => NONE | SOME y =>
       if x = y then dcp_eval yes rows else dcp_eval no rows) /\
  dcp_eval (DCPThen p q) rows =
    OPTION_BIND (dcp_eval p rows) (λx. dcp_eval q (dcp_focus x rows)) /\
  dcp_eval (DCPOrElse p q) rows =
    (case dcp_eval p rows of NONE => dcp_eval q rows | SOME x => SOME x) /\
  dcp_eval DCPRows rows = SOME (LENGTH rows) /\
  dcp_eval (DCPWidth i) rows = OPTION_MAP LENGTH (oi_fetch rows i)
End

Theorem dcp_focus_twice[simp]:
  dcp_focus y (dcp_focus x rows) = dcp_focus y rows
Proof Cases_on `rows` >> simp[dcp_focus_def] >> Cases_on `h` >> simp[dcp_focus_def]
QED

Theorem dcp_focus_value[simp]:
  dcp_eval (DCPField 0 0) (dcp_focus x rows) = SOME x
Proof
  Cases_on `rows` >> simp[dcp_focus_def,dcp_eval_def,oi_fetch_def] >>
  Cases_on `h` >> simp[dcp_focus_def,dcp_eval_def,oi_fetch_def]
QED

Theorem dcp_compose:
  dcp_eval (DCPThen p q) ((x::fields)::past) =
    OPTION_BIND (dcp_eval p ((x::fields)::past)) (λy. dcp_eval q ((y::fields)::past))
Proof simp[dcp_eval_def,dcp_focus_def]
QED

Theorem dcp_associative:
  dcp_eval (DCPThen (DCPThen p q) r) rows =
  dcp_eval (DCPThen p (DCPThen q r)) rows
Proof
  simp[dcp_eval_def] >> Cases_on `dcp_eval p rows` >> simp[] >>
  Cases_on `dcp_eval q (dcp_focus x rows)` >> simp[]
QED

Theorem dcp_identities:
  dcp_eval (DCPThen p (DCPField 0 0)) rows = dcp_eval p rows /\
  dcp_eval (DCPThen (DCPField 0 0) p) ((x::fields)::past) = dcp_eval p ((x::fields)::past)
Proof
  conj_tac >- (simp[Once dcp_eval_def] >> Cases_on `dcp_eval p rows` >> simp[]) >>
  simp[dcp_compose,dcp_eval_def,oi_fetch_def]
QED

(* A chart may become undefined at an intermediate presentation even when
   a later program ignores the candidate. The short-circuit is observable. *)
Theorem dcp_partial_composite:
  dcp_eval p rows = NONE ==> dcp_eval (DCPThen p q) rows = NONE
Proof simp[dcp_eval_def]
QED
