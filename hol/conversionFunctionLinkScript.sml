Theory conversionFunctionLink
Ancestors
  conversionFunctionLinkView conversionFunctionLinkSyntax conversionSourceCode
  conversionSource arithmetic list option pair sum

(* The lexical interpreter keeps the capture pool separate from mutable
   history. A primitive always receives the current live frame as its first
   input, even if its author selected a pinned origin as its second input. *)
Definition cfl_step_def:
  cfl_step act pool r op st =
    case cfl_lookup st.cf_live pool r of NONE => (CFNoCut r,st)
    | SOME origin =>
      if st.cf_fuel = 0 then (CFPaused r op,st)
      else let spent = st with cf_fuel := PRE st.cf_fuel in
        case act (HD st.cf_live) origin op of
          INL err => (CFRefused r op err,spent)
        | INR next => (CFOK,spent with
            <| cf_live := next::st.cf_live ;
               cf_path := (r,op,origin,next)::st.cf_path |>)
End

Definition cfl_bind_def:
  cfl_bind f (status,st) = if status = CFOK then f st else (status,st)
End

Definition cfl_condition_def:
  cfl_condition read pool r ix v st =
    OPTION_MAP (λs. read s ix = SOME v) (cfl_lookup st.cf_live pool r)
End

Definition cfl_exec_def:
  cfl_exec read act pool CFStop st = (CFOK,st) /\
  cfl_exec read act pool (CFNext r op k) st =
    cfl_bind (cfl_exec read act pool k) (cfl_step act pool r op st) /\
  cfl_exec read act pool (CFCase r ix v t f) st =
    case cfl_condition read pool r ix v st of
      NONE => (CFNoCut r,st)
    | SOME b => if b then cfl_exec read act pool t st
                else cfl_exec read act pool f st
End

Definition cfl_scoped_def[simp]:
  (cfl_scoped m CFStop <=> T) /\
  (cfl_scoped m (CFNext r op k) <=> cfl_valid m r /\ cfl_scoped m k) /\
  (cfl_scoped m (CFCase r ix v t f) <=>
     cfl_valid m r /\ cfl_scoped m t /\ cfl_scoped m f)
End

(* A continuation is entered only after a successful primitive. A guard
   preserves depth and each arm gets its own subsequent action depths. *)
Definition cfl_link_def:
  cfl_link n m CFStop = CSId /\
  cfl_link n m (CFNext r op k) =
    CSSeq (CSDo (cfl_address n m r) op) (cfl_link (SUC n) m k) /\
  cfl_link n m (CFCase r ix v t f) =
    CSIf (cfl_address n m r) ix v (cfl_link n m t) (cfl_link n m f)
End

Definition cfl_raw_def:
  cfl_raw live pool path fuel =
    <| cs_history := live ++ pool; cs_path := path; cs_fuel := fuel |>
End

Theorem cfl_bind_assoc:
  cfl_bind f (cfl_bind g r) = cfl_bind (λs. cfl_bind f (g s)) r
Proof Cases_on `r` >> rw[cfl_bind_def]
QED

Theorem cfl_exec_join:
  !t k st. cfl_exec read act pool (cf_join t k) st =
           cfl_bind (cfl_exec read act pool k) (cfl_exec read act pool t st)
Proof
  Induct >> simp[cf_join_def,cfl_exec_def,cfl_bind_def,cfl_bind_assoc]
  >- (rpt gen_tac >> AP_THM_TAC >> AP_TERM_TAC >> simp[FUN_EQ_THM]) >>
  rpt gen_tac >> BasicProvers.every_case_tac >> simp[cfl_bind_def]
QED

Theorem cfl_scoped_join[simp]:
  !t k. cfl_scoped m (cf_join t k) <=> cfl_scoped m t /\ cfl_scoped m k
Proof Induct >> simp[cf_join_def] >> metis_tac[]
QED

Triviality cfl_raw_step:
  live <> [] ==>
  cs_step act (cfl_address (LENGTH live) (LENGTH pool) r) op
          (cfl_raw live pool es fuel) =
    let ph = cfl_address (LENGTH live) (LENGTH pool) r in
    case cfl_lookup live pool r of
      NONE => (CSNoCut ph,cfl_raw live pool es fuel)
    | SOME origin => if fuel = 0 then (CSPaused ph op,cfl_raw live pool es fuel)
      else case act (HD live) origin op of
        INL err => (CSRefused ph op err,cfl_raw live pool es (PRE fuel))
      | INR next => (CSOK,cfl_raw (next::live) pool ((ph,op,origin,next)::es) (PRE fuel))
Proof
  strip_tac >> simp[cs_step_def,cfl_raw_def,cfl_address_lookup,LET_THM] >>
  Cases_on `live` >> gvs[] >> BasicProvers.every_case_tac >> simp[]
QED

Triviality cfl_raw_condition:
  cs_condition read (cfl_address (LENGTH live) (LENGTH pool) r) ix v
    (cfl_raw live pool es fuel) =
  OPTION_MAP (λs. read s ix = SOME v) (cfl_lookup live pool r)
Proof simp[cs_condition_def,cfl_raw_def,cfl_address_lookup]
QED

Triviality cfl_raw_view[simp]:
  cfl_view (LENGTH pool) (cfl_raw live pool es fuel) =
    <|cf_live := live; cf_path := cfl_path (LENGTH live) (LENGTH pool) es;
      cf_fuel := fuel|>
Proof simp[cfl_raw_def]
QED

Triviality cfl_raw_result[simp]:
  cfl_result (LENGTH pool) (s,cfl_raw live pool es fuel) =
    (cfl_status (LENGTH live) (LENGTH pool) s,
     <|cf_live := live; cf_path := cfl_path (LENGTH live) (LENGTH pool) es;
       cf_fuel := fuel|>)
Proof simp[cfl_raw_def]
QED

Theorem cfl_link_correct:
  !t live path fuel. live <> [] /\ cfl_scoped (LENGTH pool) t ==>
    cfl_result (LENGTH pool)
      (cs_eval read act (cfl_link (LENGTH live) (LENGTH pool) t)
        (cfl_raw live pool path fuel)) =
    cfl_exec read act pool t (cfl_view (LENGTH pool) (cfl_raw live pool path fuel))
Proof
  Induct >> rpt gen_tac >> simp[cfl_link_def,cs_eval_def,cfl_exec_def] >> strip_tac >>
  rename1 `cfl_valid (LENGTH pool) r`
  >- (simp[cfl_raw_step,cfl_step_def,LET_THM] >>
      Cases_on `cfl_lookup live pool r` >> simp[cs_bind_def,cfl_bind_def,cfl_decode_address] >>
      Cases_on `fuel = 0` >> simp[cs_bind_def,cfl_bind_def,cfl_decode_address] >>
      Cases_on `act (HD live) x a` >> simp[cs_bind_def,cfl_bind_def,cfl_decode_address] >>
      first_x_assum (qspecl_then [`y::live`,
        `(cfl_address (LENGTH live) (LENGTH pool) r,a,x,y)::path`,`PRE fuel`] mp_tac) >>
      simp[cfl_decode_address])
  >> simp[cfl_raw_condition,cfl_condition_def,cs_branch_def] >>
     Cases_on `cfl_lookup live pool r` >> simp[cfl_decode_address] >>
     rw[] >> metis_tac[cfl_raw_view]
QED

Theorem cfl_compile_exact:
  !t live path fuel. live <> [] /\ cfl_scoped (LENGTH pool) t ==>
    cfl_result (LENGTH pool)
      (csc_run read act (csc_compile (cfl_link (LENGTH live) (LENGTH pool) t))
        (cfl_raw live pool path fuel)) =
    cfl_exec read act pool t (cfl_view (LENGTH pool) (cfl_raw live pool path fuel))
Proof simp[csc_compile_exact,cfl_link_correct]
QED
