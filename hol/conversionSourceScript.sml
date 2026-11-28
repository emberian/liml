Theory conversionSource
Ancestors
  list option pair sum arithmetic openImage

(* A phase selects an input from a newest-first history of actual conversion cuts.
   The most recent cut is also given to the primitive, whichever source it selects. *)
Datatype:
  cs_phase = CSNow | CSPast num
End

Datatype:
  cs_prog = CSId | CSDo cs_phase 'a | CSSeq cs_prog cs_prog
          | CSIf cs_phase num num cs_prog cs_prog
End

Datatype:
  cs_tree = CSStop | CSNext cs_phase 'a cs_tree
          | CSCase cs_phase num num cs_tree cs_tree
End

Datatype:
  cs_state = <| cs_history : 's list ;
                cs_path : (cs_phase # 'a # 's # 's) list ;
                cs_fuel : num |>
End

Datatype:
  cs_status = CSOK | CSNoCut cs_phase | CSPaused cs_phase 'a
            | CSRefused cs_phase 'a 'e
End

Definition cs_at_def:
  cs_at CSNow hs = oi_fetch hs 0 /\
  cs_at (CSPast i) hs = oi_fetch hs (SUC i)
End

Definition cs_condition_def:
  cs_condition read ph ix v st =
    OPTION_MAP (λs. read s ix = SOME v) (cs_at ph st.cs_history)
End

(* A refusal spends an attempted operation. A missing past or an exhausted
   budget spends nothing. Only a successful conversion appends a new cut. *)
Definition cs_step_def:
  cs_step act ph op st =
    case cs_at ph st.cs_history of NONE => (CSNoCut ph, st)
    | SOME origin =>
      if st.cs_fuel = 0 then (CSPaused ph op, st)
      else let spent = st with cs_fuel := PRE st.cs_fuel in
        case act (HD st.cs_history) origin op of
          INL err => (CSRefused ph op err, spent)
        | INR next => (CSOK, spent with
            <| cs_history := next::st.cs_history ;
               cs_path := (ph,op,origin,next)::st.cs_path |>)
End

Definition cs_bind_def:
  cs_bind f (status,st) = if status = CSOK then f st else (status,st)
End

Definition cs_branch_def:
  cs_branch test ph yes no st =
    case test of NONE => (CSNoCut ph,st)
    | SOME b => if b then yes st else no st
End

Definition cs_eval_def:
  cs_eval read act CSId st = (CSOK,st) /\
  cs_eval read act (CSDo ph op) st = cs_step act ph op st /\
  cs_eval read act (CSSeq p q) st =
    cs_bind (cs_eval read act q) (cs_eval read act p st) /\
  cs_eval read act (CSIf ph ix v p q) st =
    cs_branch (cs_condition read ph ix v st) ph (cs_eval read act p)
              (cs_eval read act q) st
End

Definition cs_exec_def:
  cs_exec read act CSStop st = (CSOK,st) /\
  cs_exec read act (CSNext ph op k) st =
    cs_bind (cs_exec read act k) (cs_step act ph op st) /\
  cs_exec read act (CSCase ph ix v p q) st =
    cs_branch (cs_condition read ph ix v st) ph (cs_exec read act p)
              (cs_exec read act q) st
End

(* Compile against an explicit continuation. Only CSNext performs work or
   consumes fuel. Cases retain the cut and word inspected by the author. *)
Definition cs_lower_def:
  cs_lower CSId k = k /\
  cs_lower (CSDo ph op) k = CSNext ph op k /\
  cs_lower (CSSeq p q) k = cs_lower p (cs_lower q k) /\
  cs_lower (CSIf ph ix v p q) k =
    CSCase ph ix v (cs_lower p k) (cs_lower q k)
End

Definition cs_compile_def:
  cs_compile p = cs_lower p CSStop
End

Theorem cs_bind_left[simp]:
  cs_bind f (CSOK,st) = f st
Proof
  simp[cs_bind_def]
QED

Theorem cs_bind_right[simp]:
  cs_bind (λs. (CSOK,s)) r = r
Proof
  Cases_on `r` >> rw[cs_bind_def]
QED

Theorem cs_bind_assoc:
  cs_bind f (cs_bind g r) = cs_bind (λs. cs_bind f (g s)) r
Proof
  Cases_on `r` >> rw[cs_bind_def]
QED

Theorem cs_lower_exact:
  !p k st. cs_exec read act (cs_lower p k) st =
           cs_bind (cs_exec read act k) (cs_eval read act p st)
Proof
  Induct >> simp[cs_lower_def,cs_eval_def,cs_exec_def,cs_bind_assoc]
  >- (rpt gen_tac >> AP_THM_TAC >> AP_TERM_TAC >> simp[FUN_EQ_THM])
  >> rpt gen_tac >> rw[cs_branch_def] >> CASE_TAC >> gvs[cs_bind_def] >>
  CASE_TAC >> gvs[]
QED

Theorem cs_compile_exact:
  cs_exec read act (cs_compile p) st = cs_eval read act p st
Proof
  `cs_exec read act CSStop = (λs. (CSOK,s))` by simp[FUN_EQ_THM,cs_exec_def] >>
  simp[cs_compile_def,cs_lower_exact]
QED
