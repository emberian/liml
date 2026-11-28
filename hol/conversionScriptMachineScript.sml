Theory conversionScriptMachine
Ancestors
  conversionSourceCode conversionSource openImage list option pair sum arithmetic

(* The worker may receive an empty history. Matching its head explicitly
   gives the translation a total primitive at every input. *)
Theorem csw_step_total:
  cs_step act ph op st =
    case st.cs_history of [] => (CSNoCut ph,st)
    | live::older =>
      case cs_at ph (live::older) of NONE => (CSNoCut ph,st)
      | SOME origin =>
        if st.cs_fuel = 0 then (CSPaused ph op,st)
        else let spent = st with cs_fuel := st.cs_fuel - 1 in
          case act live origin op of
            INL err => (CSRefused ph op err,spent)
          | INR next => (CSOK,spent with
              <| cs_history := next::live::older;
                 cs_path := (ph,op,origin,next)::st.cs_path |>)
Proof
  Cases_on `st.cs_history` >> Cases_on `ph` >>
  simp[cs_step_def,cs_at_def,oi_fetch_def,LET_THM,PRE_SUB1] >>
  rpt (CASE_TAC >> simp[])
QED

Definition csw_ok_def:
  csw_ok CSOK = T /\
  csw_ok (CSNoCut ph) = F /\
  csw_ok (CSPaused ph op) = F /\
  csw_ok (CSRefused ph op err) = F
End

Theorem csw_ok_iff:
  csw_ok status <=> status = CSOK
Proof Cases_on `status` >> simp[csw_ok_def]
QED

(* A forward jump past the last row exhausts the program exactly as DROP
   does. The executable equations never take a partial tail. *)
Definition csw_drop_def:
  csw_drop 0 xs = xs /\
  csw_drop (SUC n) [] = [] /\
  csw_drop (SUC n) (x::xs) = csw_drop n xs
End

Theorem csw_drop_eq:
  !n xs. csw_drop n xs = DROP n xs
Proof Induct >> Cases >> simp[csw_drop_def]
QED

Definition csw_drive_def:
  csw_drive rd act [] st = (CSOK,st,[]) /\
  csw_drive rd act (row::rows) st =
    case csc_step rd act row st of
      (skip,status,next) =>
        if csw_ok status then csw_drive rd act (csw_drop skip rows) next
        else (status,next,row::rows)
Termination
  WF_REL_TAC `measure (λ(rd,act,code,st). LENGTH code)` >>
  simp[csw_drop_eq] >> decide_tac
End

Definition csw_view_def:
  csw_view (status,st,residual) = (status,st)
End

Theorem csw_drive_exact:
  !rd act code st. csw_view (csw_drive rd act code st) = csc_run rd act code st
Proof
  recInduct csw_drive_ind >> rpt conj_tac >> rpt gen_tac >>
  simp[Once csw_drive_def,Once csc_run_def,csw_view_def] >>
  Cases_on `csc_step rd act row st` >> Cases_on `r` >>
  rw[csw_ok_iff] >> gvs[csw_ok_iff,csw_drop_eq,csw_view_def]
QED

Theorem csw_compile_exact:
  csw_view (csw_drive rd act (csc_compile p) st) = cs_eval rd act p st /\
  csw_view (csw_drive rd act (csc_compile p) st) = cs_exec rd act (cs_compile p) st
Proof simp[csw_drive_exact,csc_compile_exact,cs_compile_exact]
QED

(* On a refused attempt the spent fuel is recorded while the residual
   still points to that very attempt; a different receiver may retry it. *)
Definition csw_spent_def:
  csw_spent initial final =
    if final.cs_fuel <= initial.cs_fuel then initial.cs_fuel - final.cs_fuel else 0
End

Theorem csw_residual_suffix:
  !rd act code st status final rest.
    csw_drive rd act code st = (status,final,rest) ==>
    ?prefix. code = prefix ++ rest
Proof
  recInduct csw_drive_ind >> rpt conj_tac >> rpt gen_tac >>
  simp[Once csw_drive_def] >>
  Cases_on `csc_step rd act row st` >> Cases_on `r` >>
  Cases_on `csw_ok q'` >> simp[] >> rpt strip_tac >> gvs[] >>
  qexists_tac `row :: (TAKE q rows ++ prefix)` >>
  pure_rewrite_tac[APPEND,CONS_11,GSYM APPEND_ASSOC] >>
  qpat_x_assum `csw_drop _ _ = _` (SUBST1_TAC o SYM) >>
  simp[csw_drop_eq]
QED

Theorem csw_absolute_pc:
  csw_drive rd act (DROP pc code) st = (status,final,rest) ==>
  DROP (LENGTH code - LENGTH rest) code = rest
Proof
  strip_tac >> drule csw_residual_suffix >> strip_tac >>
  qspecl_then [`pc`,`code`] mp_tac TAKE_DROP >>
  asm_rewrite_tac[APPEND_ASSOC] >>
  qabbrev_tac `front = TAKE pc code ++ prefix` >>
  disch_then (fn th => ONCE_REWRITE_TAC [SYM th]) >>
  simp[DROP_APPEND2]
QED

Definition csw_refusal_debit_def:
  csw_refusal_debit (CSRefused ph op err) = 1n /\
  csw_refusal_debit _ = 0
End

Triviality csw_step_account:
  cs_step act ph op st = (status,next) ==>
  next.cs_fuel <= st.cs_fuel /\
  next.cs_fuel + LENGTH next.cs_path + csw_refusal_debit status =
    st.cs_fuel + LENGTH st.cs_path
Proof
  simp[csw_step_total] >> rpt (CASE_TAC >> gvs[LET_THM,csw_refusal_debit_def]) >>
  rw[] >> simp[csw_refusal_debit_def] >> decide_tac
QED

Triviality csw_row_account:
  csc_step rd act instr st = (skip,status,next) ==>
  next.cs_fuel <= st.cs_fuel /\
  next.cs_fuel + LENGTH next.cs_path + csw_refusal_debit status =
    st.cs_fuel + LENGTH st.cs_path
Proof
  Cases_on `instr`
  >- (simp[csc_step_def] >> strip_tac >> imp_res_tac csw_step_account >> simp[])
  >- (Cases_on `cs_condition rd c n n0 st` >> simp[csc_step_def,csw_refusal_debit_def] >>
      rw[] >> simp[csw_refusal_debit_def]) >>
  rw[csc_step_def] >> simp[csw_refusal_debit_def]
QED

(* Exactly the successful actions extend the path. The sole other possible
   debit is the final refused action, whose row is still present for retry. *)
Theorem csw_drive_account:
  !rd act code st status final rest.
    csw_drive rd act code st = (status,final,rest) ==>
    final.cs_fuel <= st.cs_fuel /\
    final.cs_fuel + LENGTH final.cs_path + csw_refusal_debit status =
      st.cs_fuel + LENGTH st.cs_path
Proof
  recInduct csw_drive_ind >> rpt conj_tac >> rpt gen_tac >>
  simp[Once csw_drive_def,csw_refusal_debit_def] >>
  Cases_on `csc_step rd act row st` >> Cases_on `r` >>
  imp_res_tac csw_row_account >>
  Cases_on `csw_ok q'` >> simp[] >> rpt strip_tac >> gvs[csw_ok_iff,csw_refusal_debit_def] >>
  decide_tac
QED

Theorem csw_spent_exact:
  csw_drive rd act code st = (status,final,rest) ==>
  csw_spent st final + LENGTH st.cs_path =
    LENGTH final.cs_path + csw_refusal_debit status
Proof strip_tac >> drule csw_drive_account >> rw[csw_spent_def] >> decide_tac
QED
