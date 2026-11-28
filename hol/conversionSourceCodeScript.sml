Theory conversionSourceCode
Ancestors
  conversionSource list option pair arithmetic relation

(* Each offset counts instructions after the current row. Falling through
   has offset zero, and the end of the table is a successful return. *)
Datatype:
  csc_instr = CSCAct cs_phase 'a | CSCGuard cs_phase num num num | CSCJump num
End

Definition csc_layout_def:
  csc_layout CSId = [] /\
  csc_layout (CSDo ph op) = [CSCAct ph op] /\
  csc_layout (CSSeq p q) = csc_layout p ++ csc_layout q /\
  csc_layout (CSIf ph ix v t f) =
    let yes = csc_layout t; no = csc_layout f in
    CSCGuard ph ix v (SUC (LENGTH yes)) ::
      (yes ++ CSCJump (LENGTH no) :: no)
End

(* The emitter writes from the join backwards. The addresses returned by
   its recursive calls give both jump distances without scanning the code. *)
Definition csc_emit_def:
  csc_emit CSId n k = (n,k) /\
  csc_emit (CSDo ph op) n k = (SUC n, CSCAct ph op :: k) /\
  csc_emit (CSSeq p q) n k =
    (let (m,qs) = csc_emit q n k in csc_emit p m qs) /\
  csc_emit (CSIf ph ix v t f) n k =
    let (m,fs) = csc_emit f n k;
        (h,ts) = csc_emit t (SUC m) (CSCJump (m - n) :: fs)
    in (SUC h, CSCGuard ph ix v (h - m) :: ts)
End

Definition csc_compile_def:
  csc_compile p = SND (csc_emit p 0 [])
End

Theorem csc_emit_layout:
  !p n k. csc_emit p n k = (n + LENGTH (csc_layout p), csc_layout p ++ k)
Proof
  Induct >> simp[csc_emit_def,csc_layout_def,Excl "APPEND_ASSOC",GSYM APPEND_ASSOC,ADD1,LET_THM] >>
  simp[AC ADD_ASSOC ADD_COMM]
QED

Theorem csc_compile_layout:
  csc_compile p = csc_layout p
Proof simp[csc_compile_def,csc_emit_layout]
QED

Definition csc_step_def:
  csc_step read act (CSCAct ph op) st = (0n,cs_step act ph op st) /\
  csc_step read act (CSCJump n) st = (n,CSOK,st) /\
  csc_step read act (CSCGuard ph ix v n) st =
    case cs_condition read ph ix v st of
      NONE => (0,CSNoCut ph,st)
    | SOME b => (if b then 0 else n,CSOK,st)
End

Definition csc_run_def:
  csc_run read act [] st = (CSOK,st) /\
  csc_run read act (instr::rest) st =
    case csc_step read act instr st of
      (n,status,next) => if status = CSOK
        then csc_run read act (DROP n rest) next else (status,next)
Termination
  WF_REL_TAC `measure (λ(read,act,code,st). LENGTH code)` >> simp[] >> decide_tac
End

Theorem csc_run_act:
  csc_run read act (CSCAct ph op::rest) st =
  cs_bind (csc_run read act rest) (cs_step act ph op st)
Proof
  Cases_on `cs_step act ph op st` >> simp[csc_run_def,csc_step_def,cs_bind_def]
QED

Theorem csc_run_jump:
  csc_run read act (CSCJump n::rest) st = csc_run read act (DROP n rest) st
Proof simp[csc_run_def,csc_step_def]
QED

Theorem csc_run_guard:
  csc_run read act (CSCGuard ph ix v n::rest) st =
    cs_branch (cs_condition read ph ix v st) ph (csc_run read act rest)
              (csc_run read act (DROP n rest)) st
Proof
  Cases_on `cs_condition read ph ix v st` >> simp[csc_run_def,csc_step_def,cs_branch_def] >>
  Cases_on `x` >> simp[]
QED

Theorem csc_drop_join[simp]:
  DROP (LENGTH p) (p ++ k) = k /\
  DROP (SUC (LENGTH p)) (p ++ row::k) = k
Proof simp[DROP_APPEND2,ADD1]
QED

Theorem csc_layout_exact:
  !p k st. csc_run read act (csc_layout p ++ k) st =
    cs_bind (csc_run read act k) (cs_eval read act p st)
Proof
  Induct >> simp[csc_layout_def,cs_eval_def,LET_THM,csc_run_act,
                 Excl "APPEND_ASSOC",GSYM APPEND_ASSOC,cs_bind_assoc,csc_run_guard]
  >- (rpt gen_tac >> AP_THM_TAC >> AP_TERM_TAC >> simp[FUN_EQ_THM])
  >> rpt gen_tac >> Cases_on `cs_condition read c1 n0 n st` >>
     simp[cs_branch_def,cs_bind_def] >> Cases_on `x` >> simp[] >>
     AP_THM_TAC >> AP_TERM_TAC >> simp[FUN_EQ_THM,csc_run_jump]
QED

Theorem csc_run_end:
  csc_run read act [] = (λs. (CSOK,s))
Proof simp[FUN_EQ_THM,csc_run_def]
QED

Theorem csc_compile_exact =
  SIMP_RULE (srw_ss()) [GSYM csc_compile_layout,csc_run_end,cs_bind_right]
    (Q.SPECL [`p`,`[]`,`st`] csc_layout_exact);

(* Source actions occupy one row each and guards occupy two. Sequencing
   only wires the fallthrough, even when its left operand has many exits. *)
Definition csc_counts_def:
  csc_counts CSId = (0n,0n) /\
  csc_counts (CSDo ph op) = (1n,0n) /\
  csc_counts (CSSeq p q) =
    (let (a,b) = csc_counts p; (c,d) = csc_counts q in (a+c,b+d)) /\
  csc_counts (CSIf ph ix v p q) =
    let (a,b) = csc_counts p; (c,d) = csc_counts q in (a+c,SUC (b+d))
End

Theorem csc_code_size:
  !p. LENGTH (csc_compile p) = FST (csc_counts p) + 2 * SND (csc_counts p)
Proof
  simp[csc_compile_layout] >> Induct >> simp[csc_layout_def,csc_counts_def,LET_THM] >>
  rpt gen_tac >> Cases_on `csc_counts p` >> Cases_on `csc_counts p'` >> gvs[] >> decide_tac
QED

(* A configuration keeps the unexecuted suffix. A successful instruction
   advances it; a stopped instruction supplies its own terminal result. *)
Definition csc_move_def:
  csc_move read act (code,st) (tail,next) <=>
    ?i rest n. code = i::rest /\
      csc_step read act i st = (n,CSOK,next) /\ tail = DROP n rest
End

Definition csc_terminal_def:
  (csc_terminal read act ([],st) r <=> r = (CSOK,st)) /\
  (csc_terminal read act (i::rest,st) r <=>
    ?n. csc_step read act i st = (n,r) /\ FST r <> CSOK)
End

Theorem csc_move_preserves:
  !x y. csc_move read act x y ==>
    UNCURRY (csc_run read act) x = UNCURRY (csc_run read act) y
Proof
  PairCases >> PairCases >> rw[csc_move_def] >> simp[csc_run_def]
QED

Theorem csc_moves_preserve:
  !x y. RTC (csc_move read act) x y ==>
    UNCURRY (csc_run read act) x = UNCURRY (csc_run read act) y
Proof ho_match_mp_tac RTC_INDUCT >> metis_tac[csc_move_preserves]
QED

Theorem csc_terminal_run:
  !x r. csc_terminal read act x r ==> UNCURRY (csc_run read act) x = r
Proof
  PairCases >> Cases_on `x0` >> PairCases >> rw[csc_terminal_def] >>
  simp[csc_run_def]
QED

Theorem csc_reaches_terminal:
  !read act code st. ?y. RTC (csc_move read act) (code,st) y /\
                          csc_terminal read act y (csc_run read act code st)
Proof
  recInduct csc_run_ind >> conj_tac
  >- (rpt gen_tac >> qexists_tac `([],st)` >> simp[csc_terminal_def,csc_run_def])
  >> rpt gen_tac >> strip_tac >>
     Cases_on `csc_step read act instr st` >> Cases_on `r` >>
     rename1 `csc_step read act instr st = (n,status,next)` >>
     Cases_on `status = CSOK` >> gvs[csc_run_def]
  >- (qexists_tac `y` >> simp[] >>
      `csc_move read act (instr::rest,st) (DROP n rest,next)` by
        (simp[csc_move_def] >> metis_tac[]) >> metis_tac[RTC_RULES])
  >> qexists_tac `(instr::rest,st)` >> simp[csc_terminal_def]
QED

Theorem csc_small_step_exact:
  (?y. RTC (csc_move read act) (csc_compile p,st) y /\ csc_terminal read act y r)
  <=> cs_eval read act p st = r
Proof
  eq_tac >- (rpt strip_tac >> drule csc_moves_preserve >> simp[csc_compile_exact] >>
             metis_tac[csc_terminal_run]) >>
  metis_tac[csc_reaches_terminal,csc_compile_exact]
QED
