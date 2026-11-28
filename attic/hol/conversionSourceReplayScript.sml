Theory conversionSourceReplay
Ancestors
  conversionScriptMachine conversionSourceCode conversionSource openImage
  list option pair sum arithmetic

(* Reconstruct the PC from a known entry and a journal of successful acts.
   An imported seed may already contain older cuts. A verifier can check
   each supplied output against the issuing cut's evidence. *)
Definition csa_validate_def:
  csa_validate rd admit [] hs tape =
    (if tape = [] then SOME ([],hs) else NONE) /\
  csa_validate rd admit (CSCJump n::rows) hs tape =
    csa_validate rd admit (DROP n rows) hs tape /\
  csa_validate rd admit (CSCGuard ph i v n::rows) hs tape =
    (case cs_at ph hs of
       NONE => if tape = [] then SOME (CSCGuard ph i v n::rows,hs) else NONE
     | SOME f => csa_validate rd admit
           (if rd f i = SOME v then rows else DROP n rows) hs tape) /\
  csa_validate rd admit (CSCAct ph op::rows) hs tape =
    (case tape of
       [] => SOME (CSCAct ph op::rows,hs)
     | (r,a,chosen,result)::ts =>
       if ph = r /\ op = a /\ cs_at ph hs = SOME chosen /\
          admit (HD hs) chosen op result
       then csa_validate rd admit rows (result::hs) ts else NONE)
Termination
  WF_REL_TAC `measure (λ(rd,admit,code,hs,tape). LENGTH code)` >>
  rpt strip_tac >> simp[] >> rw[] >> simp[] >> decide_tac
End

Theorem csa_drive_act:
  csw_drive rd act (CSCAct ph op::rows) st =
    case cs_step act ph op st of (status,next) =>
      if status = CSOK then csw_drive rd act rows next
      else (status,next,CSCAct ph op::rows)
Proof simp[Once csw_drive_def,csc_step_def,csw_ok_iff,csw_drop_eq] >>
  Cases_on `cs_step act ph op st` >> simp[]
QED

Theorem csa_drive_jump:
  csw_drive rd act (CSCJump n::rows) st = csw_drive rd act (DROP n rows) st
Proof simp[Once csw_drive_def,csc_step_def,csw_ok_def,csw_drop_eq]
QED

Theorem csa_drive_guard:
  csw_drive rd act (CSCGuard ph i v n::rows) st =
    case cs_at ph st.cs_history of
      NONE => (CSNoCut ph,st,CSCGuard ph i v n::rows)
    | SOME f => csw_drive rd act
         (if rd f i = SOME v then rows else DROP n rows) st
Proof
  Cases_on `cs_at ph st.cs_history` >>
  simp[Once csw_drive_def,csc_step_def,cs_condition_def,csw_ok_def,csw_drop_eq] >>
  rw[] >> simp[]
QED

Theorem csa_step_reject:
  cs_step act ph op st = (status,next) /\ status <> CSOK ==>
  next.cs_history = st.cs_history /\ next.cs_path = st.cs_path
Proof
  simp[csw_step_total] >> rpt (CASE_TAC >> gvs[LET_THM]) >> rw[] >> simp[]
QED

Theorem csa_step_commit:
  cs_step act ph op st = (CSOK,next) ==>
  ?origin result. cs_at ph st.cs_history = SOME origin /\
          act (HD st.cs_history) origin op = INR result /\
          next.cs_history = result::st.cs_history /\
          next.cs_path = (ph,op,origin,result)::st.cs_path
Proof
  simp[cs_step_def] >> rpt (CASE_TAC >> gvs[LET_THM]) >> rw[] >> simp[]
QED

(* Read every guard at the same historical cut as the VM, including tests
   after its final successful action. A potential refusal is attached to
   the unconsumed row, so an auditor need not misrecord it as a new cut. *)
Theorem csa_authentic_checkpoint:
  !n code st why final left.
  LENGTH code = n /\ csw_drive rd act code st = (why,final,left) ==>
  ?tape. final.cs_path = REVERSE tape ++ st.cs_path /\
    csa_validate rd (λlive chosen op new. act live chosen op = INR new)
                 code st.cs_history tape = SOME (left,final.cs_history)
Proof
  completeInduct_on `n` >> rpt gen_tac >> strip_tac >>
  Cases_on `code`
  >- (qexists_tac `[]` >> gvs[Once csw_drive_def,Once csa_validate_def]) >>
  Cases_on `h`
  >- (fs[csa_drive_act] >> Cases_on `cs_step act c a st` >>
      Cases_on `q` >> gvs[]
      >- (imp_res_tac csa_step_commit >>
          first_x_assum (qspec_then `LENGTH t` mp_tac) >> simp[] >>
          disch_then (qspecl_then [`t`,`r`,`why`,`final`,`left`] mp_tac) >>
          simp[] >> strip_tac >>
          qexists_tac `(c,a,origin,result)::tape` >>
          simp[Once csa_validate_def,REVERSE_DEF]) >>
      qexists_tac `[]` >> simp[Once csa_validate_def] >> metis_tac[csa_step_reject,cs_status_distinct])
  >- (fs[csa_drive_guard] >> Cases_on `cs_at c st.cs_history` >> gvs[]
      >- simp[Once csa_validate_def] >>
      reverse (Cases_on `rd x n' = SOME n0`) >> gvs[]
      >> simp[Once csa_validate_def] >> metis_tac[LENGTH_DROP,
                DECIDE ``x - n < SUC x``,prim_recTheory.LESS_SUC_REFL])
  >> fs[csa_drive_jump] >> simp[Once csa_validate_def] >>
  metis_tac[LENGTH_DROP,DECIDE ``x - n < SUC x``]
QED

Theorem csa_validate_weaken:
  !rd admit code hs tape. !admit' left final.
  (!live origin op next. admit live origin op next ==> admit' live origin op next) /\
  csa_validate rd admit code hs tape = SOME (left,final) ==>
  csa_validate rd admit' code hs tape = SOME (left,final)
Proof
  recInduct csa_validate_ind >> rpt conj_tac >> rpt gen_tac
  >- simp[csa_validate_def]
  >- (simp[csa_validate_def] >> metis_tac[])
  >- (strip_tac >> Cases_on `cs_at ph hs` >> simp[csa_validate_def] >> metis_tac[])
  >> strip_tac >> Cases_on `tape` >> simp[csa_validate_def] >>
  PairCases_on `h` >> simp[] >> rpt gen_tac >> strip_tac >>
  fs[AllCaseEqs()] >> gvs[] >> metis_tac[]
QED

Triviality csa_relax:
  csa_validate rd admit code h tape = SOME (r,hs) ==>
  csa_validate rd (λl s a v. T) code h tape = SOME (r,hs)
Proof
  strip_tac >> irule csa_validate_weaken >> qexists_tac `admit` >> simp[]
QED

(* Receivers can disagree on whether an individual outcome was authorized.
   Once they accept all the events, the reconstructed continuation is unique. *)
Theorem csa_residual_unique:
  csa_validate rd admit code h tape = SOME (r,h1) /\
  csa_validate rd other code h tape = SOME (s,h2) ==>
  r = s /\ h1 = h2
Proof
  strip_tac >> imp_res_tac csa_relax >> gvs[]
QED

Definition csa_audit_def:
  csa_audit rd admit code entry seeds pc hs tape <=>
    entry <= LENGTH code /\
    case csa_validate rd admit (DROP entry code) seeds tape of
      NONE => F | SOME (rest,final) => pc = LENGTH code - LENGTH rest /\ hs = final
End

Theorem csa_recover_events:
  csw_drive rd act code st = (why,final,left) ==>
  ?tape. final.cs_path = REVERSE tape ++ st.cs_path /\
    csa_validate rd (λlive chosen op new. act live chosen op = INR new)
                 code st.cs_history tape = SOME (left,final.cs_history)
Proof metis_tac[csa_authentic_checkpoint]
QED

Theorem csa_worker_pc:
  entry <= LENGTH code /\ csw_drive rd act (DROP entry code) seed = (why,final,rest) ==>
  csa_audit rd (λlive chosen op new. act live chosen op = INR new) code entry
    seed.cs_history (LENGTH code - LENGTH rest) final.cs_history
    (REVERSE (TAKE (LENGTH final.cs_path - LENGTH seed.cs_path) final.cs_path))
Proof
  strip_tac >>
  drule_then strip_assume_tac csa_recover_events >>
  `REVERSE (TAKE (LENGTH final.cs_path - LENGTH seed.cs_path) final.cs_path) = tape`
    by simp[TAKE_APPEND1,TAKE_LENGTH_ID_rwt] >>
  simp[csa_audit_def]
QED


(* Both candidate PCs are in range. One would skip a primitive in a branch
   selected by the archived frame. A structurally valid PC alone cannot
   establish its provenance from this entry. *)
Theorem csa_known_entry_separates:
  let code = [CSCGuard CSNow 0 7 1; CSCAct CSNow 10; CSCAct CSNow 20] in
    csa_audit (λ(s:num) i. SOME s) (λlive origin op result. T) code 0 [7] 1 [7] [] /\
    ~csa_audit (λ(s:num) i. SOME s) (λlive origin op result. T) code 0 [7] 2 [7] []
Proof EVAL_TAC
QED
