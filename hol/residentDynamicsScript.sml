Theory residentDynamics
Ancestors
  list pair option arithmetic

(* Finite dynamic terms use their most recent successful answer at index 0.
   A call's interpreter supplies its world transition and an actual proof,
   waiting ticket or refusal. Only successful answers enter the lexical scope. *)
Datatype:
  dexpr = DLit num | DVar num
End
Datatype:
  dcmd = DAsk | DAwait | DReclock | DRegraft
End
Datatype:
  dprog = DReturn dexpr | DCall dcmd dexpr | DTest dexpr dexpr
        | DAlt dprog dprog | DBind dprog dprog
End
Datatype:
  dresponse = Granted num num | Deferred num | Denied num
End
Datatype:
  dresult = Returned num | Parked num | Refused num | BadScope
End
Datatype:
  dmark = Arm bool | Performed dcmd num dresponse
End

Definition dget_def:
  dget (env:num list) (DLit v) = SOME v /\
  dget env (DVar i) = if i < LENGTH env then SOME (EL i env) else NONE
End
Definition descope_def:
  descope n (DLit v) = T /\ descope n (DVar i) = (i < n)
End
Definition dscoped_def:
  dscoped n (DReturn t) = descope n t /\
  dscoped n (DCall c t) = descope n t /\
  dscoped n (DTest a b) = (descope n a /\ descope n b) /\
  dscoped n (DAlt p q) = (dscoped n p /\ dscoped n q) /\
  dscoped n (DBind p q) = (dscoped n p /\ dscoped (SUC n) q)
End
Definition outcome_of_def:
  outcome_of (Granted v cert) = Returned v /\
  outcome_of (Deferred ticket) = Parked ticket /\
  outcome_of (Denied reason) = Refused reason
End
Definition dprefixes_def:
  dprefixes history (xs:(dmark list # 'w # dresult) list) =
    MAP (λ(tr,s,r). (history ++ tr,s,r)) xs
End
Definition dprefix_def:
  dprefix m xs = dprefixes [m] xs
End
Definition dnext_def:
  dnext k (tr,s,Returned v) = dprefixes tr (k s v) /\
  dnext k (tr,s,Parked t) = [(tr,s,Parked t)] /\
  dnext k (tr,s,Refused r) = [(tr,s,Refused r)] /\
  dnext k (tr,s,BadScope) = [(tr,s,BadScope)]
End
Definition dexec_def:
  dexec H (DReturn t) env s =
    [( [], s, case dget env t of NONE => BadScope | SOME v => Returned v)] /\
  dexec H (DCall c t) env s =
    (case dget env t of NONE => [([],s,BadScope)] | SOME x =>
      let (s',a) = H s c x in [([Performed c x a],s',outcome_of a)]) /\
  dexec H (DTest a b) env s =
    [([],s,case (dget env a,dget env b) of
       (SOME x,SOME y) => if x = y then Returned 0 else Refused 0 | _ => BadScope)] /\
  dexec H (DAlt p q) env s =
    dprefix (Arm F) (dexec H p env s) ++ dprefix (Arm T) (dexec H q env s) /\
  dexec H (DBind p q) env s =
    FLAT (MAP (dnext (λw v. dexec H q (v::env) w)) (dexec H p env s))
End
Definition drun_def:
  drun H p env s tr w r <=> MEM (tr,w,r) (dexec H p env s)
End

Theorem member_prefix:
  MEM (tr,w,r) (dprefixes t runs) <=>
    ?rest. tr = t ++ rest /\ MEM (rest,w,r) runs
Proof
  simp[dprefixes_def,MEM_MAP,EXISTS_PROD] >> metis_tac[]
QED

Theorem run_alt:
  drun H (DAlt a b) env s tr u r <=>
    (?tl. tr = Arm F::tl /\ drun H a env s tl u r) \/
    (?tl. tr = Arm T::tl /\ drun H b env s tl u r)
Proof
  simp[drun_def,dexec_def,dprefix_def,member_prefix]
QED

Theorem dnext_observe:
  MEM (l,u,r) (dnext k (tr,s,y)) <=>
    (?v tl. y = Returned v /\ l = tr ++ tl /\ MEM (tl,u,r) (k s v)) \/
    ((!v. y <> Returned v) /\ (l,u,r) = (tr,s,y))
Proof
  Cases_on `y` >> simp[dnext_def,member_prefix] >> metis_tac[]
QED

Theorem run_bind:
  drun H (DBind p q) env s l u r <=>
    (?t w v tl. drun H p env s t w (Returned v) /\
                drun H q (v::env) w tl u r /\ l = t ++ tl) \/
    ((!v. r <> Returned v) /\ drun H p env s l u r)
Proof
  simp[drun_def,dexec_def,MEM_FLAT,MEM_MAP,EXISTS_PROD,PULL_EXISTS,dnext_observe] >>
  metis_tac[]
QED

Theorem dget_scoped:
  descope (LENGTH env) t <=> IS_SOME (dget env t)
Proof
  Cases_on `t` >> rw[dget_def,descope_def]
QED

Theorem scoped_runs_safe:
  !p env s t u. dscoped (LENGTH env) p ==> ~drun H p env s t u BadScope
Proof
  Induct >> simp[dscoped_def,run_alt,run_bind] >>
  rpt gen_tac >> strip_tac >>
  gvs[dget_scoped,IS_SOME_EXISTS,drun_def,dexec_def,AllCaseEqs()] >>
  TRY (Cases_on `H s d x` >> Cases_on `r` >> gvs[outcome_of_def]) >>
  metis_tac[listTheory.LENGTH]
QED

Theorem every_program_has_an_outcome:
  !p env s. ?tr w r. drun H p env s tr w r
Proof
  Induct
  >- simp[drun_def,dexec_def]
  >- (rpt gen_tac >> simp[drun_def,dexec_def] >> Cases_on `dget env d0` >> simp[] >>
      Cases_on `H s d x` >> simp[])
  >- simp[drun_def,dexec_def]
  >- (simp[run_alt] >> metis_tac[]) >>
  simp[run_bind] >> rpt gen_tac >>
  qpat_x_assum `!env s. ?t u r. drun H p env s t u r`
    (qspecl_then [`env`,`s`] strip_assume_tac) >>
  Cases_on `r` >> gvs[] >> metis_tac[TypeBase.distinct_of ``:dresult``]
QED

(* Postconditions receive the complete proof-carrying trace. dbox and ddia
   speak about successful runs; dall quantifies also over suspended/refused
   outcomes. No fairness or network-availability assumption is built in. *)
Definition dbox_def:
  dbox H p env s Q <=> !tr w v. drun H p env s tr w (Returned v) ==> Q tr w v
End
Definition ddia_def:
  ddia H p env s Q <=> ?tr w v. drun H p env s tr w (Returned v) /\ Q tr w v
End
Definition dall_def:
  dall H p env s Q <=> !tr w r. drun H p env s tr w r ==> Q tr w r
End

Theorem dynamic_box_bind:
  dbox H (DBind p q) env s Q <=>
  dbox H p env s (λt w v. dbox H q (v::env) w (λu z y. Q (t ++ u) z y))
Proof
  simp[dbox_def,run_bind] >> metis_tac[]
QED
Theorem dynamic_diamond_bind:
  ddia H (DBind p q) env s Q <=>
  ddia H p env s (λt w v. ddia H q (v::env) w (λu z y. Q (t ++ u) z y))
Proof
  simp[ddia_def,run_bind] >> metis_tac[]
QED
Theorem dynamic_box_alt:
  dbox H (DAlt p q) env s Q <=>
   dbox H p env s (λt w v. Q (Arm F::t) w v) /\
   dbox H q env s (λt w v. Q (Arm T::t) w v)
Proof
  simp[dbox_def,run_alt] >> metis_tac[]
QED
Theorem dynamic_safety:
  dscoped (LENGTH env) p ==>
    dall H p env s (λtr w r. r <> BadScope) /\ ?tr w r. drun H p env s tr w r
Proof
  simp[dall_def] >> metis_tac[scoped_runs_safe,every_program_has_an_outcome]
QED

Theorem duplicate_choice_records_control:
  let skip = DReturn (DLit 0); twice = DAlt skip skip in
    (!v. ddia H twice env s (λt w x. x = v) <=> ddia H skip env s (λt w x. x = v)) /\
    ddia H twice env s (λt w x. t = [Arm T]) /\
    ~ddia H skip env s (λt w x. t = [Arm T])
Proof
  simp[LET_THM,ddia_def,run_alt,drun_def,dexec_def,dget_def,dprefix_def,dprefixes_def] >>
  metis_tac[]
QED

val _ = List.app (fn (n,th) => if null (hyp th) then () else raise Fail n)
  (DB.thms "residentDynamics");
