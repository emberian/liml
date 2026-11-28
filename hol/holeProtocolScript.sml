Theory holeProtocol
Ancestors
  replyProtocolObservation replyProtocolCut replyProtocol requestTransport
  residentCalculus residentChecker presentationAdmission residentConversion
  arithmetic list option pair combin

(* A word is a list of expressions in an arbitrary parameter environment.
   Literals pin slots irrespective of arrival order. Reusing a variable or
   an affine expression ties slots together without enumerating their values.
   The expressions here describe possible numbers. All evidence required by
   the original protocol is still collected at its original read site. *)
Definition hp_env_def:
  hp_env [] = K (RLit 0) /\ hp_env (t::ts) = rc_cons t (hp_env ts)
End

Theorem hp_eval_env:
  rc_eval e o hp_env terms = rq_env (MAP (rc_eval e) terms)
Proof
  Induct_on `terms` >- simp[hp_env_def,rq_env_def,FUN_EQ_THM] >>
  rw[FUN_EQ_THM,hp_env_def,rq_env_def] >> Cases_on `x` >> fs[FUN_EQ_THM]
QED

Definition hp_term_def:
  hp_term env t = rc_sub (hp_env env) t
End

Theorem hp_term_eval[simp]:
  rc_eval e (hp_term env t) = rc_eval (rq_env (MAP (rc_eval e) env)) t
Proof simp[hp_term_def,rc_eval_sub,hp_eval_env]
QED

Definition hp_type_def:
  hp_type env RNat = RNat /\ hp_type env (RGround r k) = RGround (hp_term env r) (hp_term env k)
End

Definition hp_ground_def:
  hp_ground (r,k,v) = (RLit r,RLit k,RLit v)
End

Definition hp_fact_def:
  hp_fact e (r,k,v) = (rc_eval e r,rc_eval e k,rc_eval e v)
End

Theorem hp_ground_eval[simp]:
  MAP (hp_fact e) (MAP hp_ground fs) = fs
Proof Induct_on `fs` >> simp[] >> gen_tac >> PairCases_on `h` >> simp[hp_fact_def,hp_ground_def]
QED

Definition hp_field_def:
  hp_field env RNat x = [] /\
  hp_field env (RGround r k) x = [(hp_term env r,hp_term env k,x)]
End

Theorem hp_field_eval[simp]:
  MAP (hp_fact e) (hp_field env A x) = rp_field_facts (MAP (rc_eval e) env) A (rc_eval e x)
Proof Cases_on `A` >> simp[hp_field_def,hp_fact_def]
QED

(* The original run before removal of duplicate demands. A symbolic fact
   may coincide with another only after the parameters are specialized. *)
Definition hp_push_def:
  hp_push ds NONE = NONE /\ hp_push ds (SOME (h,es)) = SOME (h,ds ++ es)
End

Theorem hp_push_append[simp]:
  hp_push a (hp_push b r) = hp_push (a ++ b) r
Proof Cases_on `r` >> simp[hp_push_def] >> PairCases_on `x` >> simp[hp_push_def]
QED

Definition hp_raw_def:
  hp_raw p vs xs = case rp_walk (p,vs) xs of NONE => NONE | SOME ((q,ws),ds) =>
    let (h,es) = rp_peek q ws in SOME (rpo_event ws h, ds ++ es)
End

Theorem hp_raw_nil:
  hp_raw p vs [] = let (h,es) = rp_peek p vs in SOME (rpo_event vs h,es)
Proof simp[hp_raw_def,rp_walk_def,LET_THM] >> pairarg_tac >> simp[]
QED

Theorem hp_raw_cons:
  hp_raw p vs (x::xs) = case rp_step (p,vs) x of NONE => NONE | SOME ((q,ws),ds) =>
    hp_push ds (hp_raw q ws xs)
Proof
  simp[hp_raw_def,rp_walk_def] >> Cases_on `rp_step (p,vs) x` >> simp[] >>
  PairCases_on `x'` >> simp[] >> Cases_on `rp_walk (x'0,x'1) xs` >> simp[hp_push_def] >>
  PairCases_on `x'` >> simp[] >> pairarg_tac >> simp[hp_push_def]
QED

Theorem hp_raw_return:
  hp_raw (RPReturn A t) vs xs = if NULL xs then
    SOME (RPOResult (rpo_address vs A) (rc_eval (rq_env vs) t),pa_tyfacts A ++ rc_facts t) else NONE
Proof Cases_on `xs` >> simp[hp_raw_nil,hp_raw_cons,rp_step_def,rp_peek_def]
QED

Theorem hp_raw_read:
  hp_raw (RPRead A p) vs [] = SOME (RPOField (rpo_address vs A),pa_tyfacts A) /\
  hp_raw (RPRead A p) vs (x::xs) = hp_push (pa_tyfacts A ++ rp_field_facts vs A x)
      (hp_raw p (x::vs) xs)
Proof simp[hp_raw_nil,hp_raw_cons,rp_step_def,rp_peek_def]
QED

Theorem hp_raw_if:
  hp_raw (RPIf a b p q) vs xs = hp_push (rc_facts a ++ rc_facts b)
    (if rc_eval (rq_env vs) a = rc_eval (rq_env vs) b then hp_raw p vs xs else hp_raw q vs xs)
Proof
  Cases_on `rp_peek p vs` >> Cases_on `rp_peek q vs` >>
  Cases_on `rc_eval (rq_env vs) a = rc_eval (rq_env vs) b` >> Cases_on `xs` >>
  simp[hp_raw_nil,hp_raw_cons,rp_step_def,rp_peek_def,hp_push_def] >>
  BasicProvers.every_case_tac >> simp[hp_push_def]
QED

Datatype:
  hp_head = HPInvalid | HPRead rc_ty | HPV rc_ty rc_term
End
Datatype:
  hp_tree = HPLeaf hp_head ((rc_term # rc_term # rc_term) list)
          | HPTest rc_term rc_term hp_tree hp_tree
End

Definition hp_addr_def:
  hp_addr e RNat = NONE /\ hp_addr e (RGround r k) = SOME (rc_eval e r,rc_eval e k)
End

Theorem hp_type_addr[simp]:
  hp_addr e (hp_type env A) = rpo_address (MAP (rc_eval e) env) A
Proof Cases_on `A` >> simp[hp_addr_def,hp_type_def]
QED

Definition hp_expose_def:
  hp_expose e HPInvalid ds = NONE /\
  hp_expose e (HPRead A) ds = SOME (RPOField (hp_addr e A),MAP (hp_fact e) ds) /\
  hp_expose e (HPV A t) ds = SOME (RPOResult (hp_addr e A) (rc_eval e t),MAP (hp_fact e) ds)
End

Definition hp_run_def:
  hp_run e (HPLeaf h ds) = hp_expose e h ds /\
  hp_run e (HPTest a b yes no) = if rc_eval e a = rc_eval e b then hp_run e yes else hp_run e no
End

Definition hp_build_def:
  hp_build (RPReturn A t) env slots ds =
    (if NULL slots then HPLeaf (HPV (hp_type env A) (hp_term env t))
       (ds ++ MAP hp_ground (pa_tyfacts A ++ rc_facts t)) else HPLeaf HPInvalid []) /\
  hp_build (RPRead A p) env slots ds =
    (case slots of [] => HPLeaf (HPRead (hp_type env A)) (ds ++ MAP hp_ground (pa_tyfacts A))
     | x::xs => hp_build p (x::env) xs (ds ++ MAP hp_ground (pa_tyfacts A) ++ hp_field env A x)) /\
  hp_build (RPIf a b p q) env slots ds =
    (let demands = ds ++ MAP hp_ground (rc_facts a ++ rc_facts b) in
       HPTest (hp_term env a) (hp_term env b) (hp_build p env slots demands) (hp_build q env slots demands))
End

Theorem hp_build_exact:
  !p env slots ds. hp_run e (hp_build p env slots ds) =
    hp_push (MAP (hp_fact e) ds) (hp_raw p (MAP (rc_eval e) env) (MAP (rc_eval e) slots))
Proof
  Induct >> rpt gen_tac
  >- (Cases_on `slots` >> simp[hp_build_def,hp_run_def,hp_expose_def,hp_raw_return,hp_push_def])
  >- (Cases_on `slots` >> simp[hp_build_def,hp_run_def,hp_expose_def,hp_raw_read,hp_push_def]) >>
  simp[hp_build_def,hp_run_def,hp_raw_if,LET_THM] >> rw[] >> simp[]
QED

Definition hp_compile_def:
  hp_compile G env p slots =
    if rp_check_code G p then hp_build p env slots [] else HPLeaf HPInvalid []
End

Definition hp_pack_def:
  hp_pack NONE = NONE /\ hp_pack (SOME (event,needs)) = SOME (event,nub needs)
End

Theorem hp_filling:
  hp_pack (hp_run e (hp_compile G env p slots)) =
    rpo_describe G (MAP (rc_eval e) env) p (MAP (rc_eval e) slots)
Proof
  Cases_on `rp_check_code G p` >> simp[hp_compile_def,hp_build_exact,rpo_describe_def,hp_raw_def] >>
  BasicProvers.every_case_tac >> simp[hp_pack_def,hp_run_def,hp_expose_def,hp_push_def] >>
  pairarg_tac >> simp[hp_pack_def,hp_push_def]
QED

Theorem hp_filling_at_cut:
  rpo_at fs (hp_pack (hp_run e (hp_compile G env p slots))) =
    rpo_screen (REVERSE (MAP (rc_eval e) slots) ++ MAP (rc_eval e) env)
       (rp_inspect G (MAP (rc_eval e) env) p (MAP (rc_eval e) slots) fs)
Proof simp[hp_filling,rpo_adequate]
QED
