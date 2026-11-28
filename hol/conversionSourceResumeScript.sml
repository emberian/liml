Theory conversionSourceResume
Ancestors
  conversionSource list pair sum option arithmetic

(* A paused machine can leave the selected branch and its continuation inside
   the carried image. Refueling starts at precisely that remaining operation. *)
Definition csr_drive_def:
  csr_drive rd act CSStop st = (CSOK,st,CSStop) /\
  csr_drive rd act (CSNext ph op k) st =
    (case cs_step act ph op st of
       (status,next) =>
        if status = CSOK then csr_drive rd act k next
        else (status,next,CSNext ph op k)) /\
  csr_drive rd act (CSCase ph ix v p q) st =
    (case cs_condition rd ph ix v st of NONE => (CSNoCut ph,st,CSCase ph ix v p q)
       | SOME b => if b then csr_drive rd act p st else csr_drive rd act q st)
End

Definition csr_view_def:
  csr_view (out,st,rest) = (out,st)
End

Theorem csr_drive_view:
  !code st. csr_view (csr_drive rd act code st) = cs_exec rd act code st
Proof
  Induct >> rw[csr_drive_def,csr_view_def,cs_exec_def,cs_branch_def] >>
  rpt (CASE_TAC >> gvs[csr_view_def,cs_bind_def])
QED

Theorem csr_source_view:
  csr_view (csr_drive rd act (cs_compile p) st) = cs_eval rd act p st
Proof
  simp[csr_drive_view,cs_compile_exact]
QED

Definition csr_credit_def:
  csr_credit n st = st with cs_fuel := st.cs_fuel + n
End

Theorem csr_credit_history[simp]:
  (csr_credit n st).cs_history = st.cs_history
Proof
  simp[csr_credit_def]
QED

Theorem csr_credit_condition[simp]:
  cs_condition rd ph ix v (csr_credit n st) = cs_condition rd ph ix v st
Proof
  simp[cs_condition_def]
QED

Theorem csr_step_credit:
  cs_step act ph op st = (status,next) /\ status <> CSPaused ph op ==>
  cs_step act ph op (csr_credit n st) = (status,csr_credit n next)
Proof
  Cases_on `st.cs_fuel` >> simp[cs_step_def,csr_credit_def,LET_THM] >>
  CASE_TAC >> simp[] >> TRY (strip_tac >> gvs[] >> NO_TAC) >>
  CASE_TAC >> simp[] >> rw[] >> simp[cs_state_component_equality]
QED

Theorem csr_pause_stable:
  cs_step act ph op st = (CSPaused r a,t) ==>
  r = ph /\ a = op /\ t = st /\ st.cs_fuel = 0
Proof
  Cases_on `cs_at ph st.cs_history` >> simp[cs_step_def] >>
  Cases_on `st.cs_fuel = 0` >> simp[LET_THM] >>
  CASE_TAC >> simp[]
QED

Definition csr_continue_def:
  csr_continue rd act extra (status,st,left) =
    case status of CSPaused ph op => csr_drive rd act left (csr_credit extra st)
    | _ => (status,csr_credit extra st,left)
End

Theorem csr_refuel_exact:
  !p st. csr_drive rd act p (csr_credit extra st) =
         csr_continue rd act extra (csr_drive rd act p st)
Proof
  Induct
  >- simp[csr_drive_def,csr_continue_def]
  >- (rpt gen_tac >> Cases_on `cs_step act c0 a st` >>
      `q <> CSPaused c0 a ==> cs_step act c0 a (csr_credit extra st) =
                                 (q,csr_credit extra r)` by metis_tac[csr_step_credit] >>
      Cases_on `q` >> gvs[csr_drive_def,csr_continue_def] >>
      imp_res_tac csr_pause_stable >> gvs[])
  >> rpt gen_tac >> simp[csr_drive_def] >>
  Cases_on `cs_condition rd c1 n0 n st` >> simp[csr_continue_def] >>
  Cases_on `x` >> simp[]
QED
