Theory dynamicMachine
Ancestors
  residentDynamics dynamicVatModel witnessHole vatReceiptContext commonWitness regraftGuard list pair option arithmetic

(* Environments belong to the suspended frame. The value returned by its
   left operand goes in slot zero of THAT environment when its frame pops. *)
Datatype:
  mcontrol = MRun dprog (num list) | MEnd dresult | MWait dcmd num num
End

Definition after_call_def:
  after_call cmd arg (Granted v pf) = MEnd (Returned v) /\
  after_call cmd arg (Deferred ticket) = MWait cmd arg ticket /\
  after_call cmd arg (Denied reason) = MEnd (Refused reason)
End

(* A local transition performs one dispatch or one administrative stack edit.
   It does not invoke the big-step evaluator, even for a sequence or choice. *)
Definition mnext_def:
  mnext H (MRun (DReturn t) env) fs w =
    [([],w,MEnd (case dget env t of NONE => BadScope | SOME v => Returned v),fs)] /\
  mnext H (MRun (DTest a b) env) fs w =
    [([],w,MEnd (case (dget env a,dget env b) of
        (SOME x,SOME y) => if x = y then Returned 0 else Refused 0
       | _ => BadScope),fs)] /\
  mnext H (MRun (DCall cmd t) env) fs w =
    (case dget env t of
       NONE => [([],w,MEnd BadScope,fs)]
     | SOME arg => let (z,reply) = H w cmd arg in
         [([Performed cmd arg reply],z,after_call cmd arg reply,fs)]) /\
  mnext H (MRun (DAlt p q) env) fs w =
    [([Arm F],w,MRun p env,fs); ([Arm T],w,MRun q env,fs)] /\
  mnext H (MRun (DBind p q) env) fs w =
    [([],w,MRun p env,(q,env)::fs)] /\
  mnext H (MEnd (Returned v)) [] w = [] /\
  mnext H (MEnd (Returned v)) ((p,env)::fs) w =
    [([],w,MRun p (v::env),fs)] /\
  mnext H (MEnd (Parked t)) fs w = [] /\
  mnext H (MEnd (Refused reason)) fs w = [] /\
  mnext H (MEnd BadScope) fs w = [] /\
  mnext H (MWait cmd arg ticket) fs w = []
End

Definition mterminal_def:
  mterminal (MRun p env) fs = NONE /\
  mterminal (MEnd (Returned v)) fs = (if fs = [] then SOME (Returned v) else NONE) /\
  mterminal (MEnd (Refused r)) fs = SOME (Refused r) /\
  mterminal (MEnd (Parked t)) fs = SOME (Parked t) /\
  mterminal (MEnd BadScope) fs = SOME BadScope /\
  mterminal (MWait cmd arg ticket) fs = SOME (Parked ticket)
End

(* The machine can stop at any prefix including at its exact parked stack. *)
Inductive mpath:
  (!w c k. mpath H w c k [] w c k) /\
  (!s c k x w a fs t z b gs.
    MEM (x,w,a,fs) (mnext H c k s) /\ mpath H w a fs t z b gs ==>
    mpath H s c k (x ++ t) z b gs)
End

Definition mrun_def:
  mrun H c fs s t z r <=>
    ?last stack. mpath H s c fs t z last stack /\ mterminal last stack = SOME r
End

(* The potential is strictly consumed even when a returned value pops a
   frame and resumes a larger suspended body. This finite fragment runs
   until a value, refusal, unbound read, or external pending request. *)
Definition mweight_def:
  mweight (DReturn t) = 1n /\ mweight (DTest a b) = 1 /\
  mweight (DCall c t) = 1 /\
  mweight (DAlt a b) = 1 + mweight a + mweight b /\
  mweight (DBind a b) = 2 + mweight a + mweight b
End
Definition cweight_def:
  cweight (MRun p env) = mweight p /\ cweight (MEnd r) = 0n /\
  cweight (MWait c a n) = 0
End
Definition fweight_def:
  fweight ([]:(dprog # num list) list) = 0n /\
  fweight ((p,env)::fs) = 1 + mweight p + fweight fs
End

Theorem weight_after_call[simp]:
  cweight (after_call cmd arg reply) = 0
Proof
  Cases_on `reply` >> simp[cweight_def,after_call_def]
QED

Theorem mnext_decreases:
  !c fs. MEM (piece,z,d,gs) (mnext H c fs s) ==>
    cweight d + fweight gs < cweight c + fweight fs
Proof
  Cases >> rpt gen_tac
  >- (rename1 `mnext H (MRun p env) fs s` >> Cases_on `p` >>
      simp[mnext_def,cweight_def,mweight_def,fweight_def] >>
      rpt CASE_TAC >> gvs[] >> rw[] >> gvs[cweight_def,mweight_def,fweight_def] >>
      TRY decide_tac >> Cases_on `H s d' x` >> gvs[])
  >- (rename1 `mnext H (MEnd res) fs s` >> Cases_on `res` >> Cases_on `fs` >> simp[mnext_def] >>
      PairCases_on `h` >> simp[mnext_def] >> rw[] >> simp[cweight_def,fweight_def])
  >- simp[mnext_def]
QED

(* Reattach a saved stack to the denotation of an arbitrary term. Only
   Returned introduces a binder; every other outcome keeps its own trace. *)
Definition mframes_def:
  (mframes H [] w a tr z r <=> tr = [] /\ z = w /\ r = a) /\
  (mframes H ((p,env)::fs) w a tr z r <=>
    (case a of Returned v =>
       ?u s b t. drun H p (v::env) w u s b /\ mframes H fs s b t z r /\ tr = u ++ t
     | _ => tr = [] /\ z = w /\ r = a))
End

Theorem mframes_blocked:
  (!v. a <> Returned v) ==>
  (mframes H fs w a tr z r <=> tr = [] /\ z = w /\ r = a)
Proof
  Cases_on `fs` >> simp[mframes_def] >> PairCases_on `h` >>
  Cases_on `a` >> simp[mframes_def]
QED

Definition mmeaning_def:
  (mmeaning H (MRun p env) fs w tr z r <=>
    (?x s a y. drun H p env w x s a /\ mframes H fs s a y z r /\ tr = x ++ y)) /\
  (mmeaning H (MEnd a) fs w tr z r <=> mframes H fs w a tr z r) /\
  (mmeaning H (MWait cmd arg ticket) fs w tr z r <=>
    tr = [] /\ z = w /\ r = Parked ticket)
End

Theorem push_meaning:
  mmeaning H (MRun (DBind p q) e) fs w t z out <=>
  mmeaning H (MRun p e) ((q,e)::fs) w t z out
Proof
  simp[mmeaning_def,run_bind,mframes_def] >> eq_tac >> strip_tac >> gvs[]
  >- (map_every qexists_tac [`t'`,`w'`,`Returned v`,`tl ++ y`] >> simp[] >> metis_tac[])
  >- (map_every qexists_tac [`x`,`s`,`a`,`y`] >> gvs[mframes_blocked] >> Cases_on `a` >> gvs[])
  >> Cases_on `a` >> gvs[]
  >- (map_every qexists_tac [`x ++ u`,`s'`,`b`,`t`] >> simp[] >> metis_tac[])
  >- (map_every qexists_tac [`x`,`s`,`Parked n`,`[]`] >> simp[mframes_blocked])
  >- (map_every qexists_tac [`x`,`s`,`Refused n`,`[]`] >> simp[mframes_blocked])
  >- (map_every qexists_tac [`x`,`s`,`BadScope`,`[]`] >> simp[mframes_blocked])
QED

Theorem mmeaning_advance:
  !c fs. mmeaning H c fs s tr z r <=>
   (tr = [] /\ z = s /\ mterminal c fs = SOME r) \/
   (?piece u d gs t. MEM (piece,u,d,gs) (mnext H c fs s) /\
        mmeaning H d gs u t z r /\ tr = piece ++ t)
Proof
  Cases >> rpt gen_tac
  >- (Cases_on `d`
      >- simp[mmeaning_def,drun_def,dexec_def,mnext_def,mterminal_def]
      >- (simp[mmeaning_def,drun_def,dexec_def,mnext_def,mterminal_def] >>
          rpt CASE_TAC >> gvs[mmeaning_def,after_call_def,outcome_of_def,mframes_blocked] >>
          Cases_on `H s d' x` >> rename1 `H s d' x = (world,reply)` >> Cases_on `reply` >>
          gvs[mmeaning_def,after_call_def,outcome_of_def,mframes_blocked])
      >- simp[mmeaning_def,drun_def,dexec_def,mnext_def,mterminal_def]
      >- (simp[mmeaning_def,run_alt,mnext_def,mterminal_def,LEFT_AND_OVER_OR,RIGHT_AND_OVER_OR,EXISTS_OR_THM,PULL_EXISTS] >> metis_tac[])
      >- simp[mnext_def,mterminal_def,push_meaning])
  >- (Cases_on `d` >> Cases_on `fs` >>
      simp[mnext_def,mterminal_def,mmeaning_def,mframes_def] >>
      TRY (PairCases_on `h`) >> simp[mnext_def,mterminal_def,mmeaning_def,mframes_def] >> metis_tac[])
  >- (simp[mmeaning_def,mnext_def,mterminal_def] >> metis_tac[])
QED

Theorem mrun_unfold:
  mrun H c fs s tr z r <=>
   (tr = [] /\ z = s /\ mterminal c fs = SOME r) \/
   (?piece u d gs t. MEM (piece,u,d,gs) (mnext H c fs s) /\
        mrun H d gs u t z r /\ tr = piece ++ t)
Proof
  rw[mrun_def,EQ_IMP_THM] >-
    (qpat_x_assum `mpath _ _ _ _ _ _ _ _` (strip_assume_tac o ONCE_REWRITE_RULE[mpath_cases]) >> gvs[] >> metis_tac[]) >>
  metis_tac[mpath_rules]
QED

Theorem machine_exact:
  !n c fs s tr z r. n = cweight c + fweight fs ==>
    (mrun H c fs s tr z r <=> mmeaning H c fs s tr z r)
Proof
  completeInduct_on `n` >> rpt strip_tac >>
  once_rewrite_tac[mrun_unfold,mmeaning_advance] >> metis_tac[mnext_decreases]
QED

Theorem machine_meaning:
  mrun H ctrl stack w tr z r <=> mmeaning H ctrl stack w tr z r
Proof
  metis_tac[machine_exact]
QED

Theorem operational_adequacy:
  drun H p env s tr z r <=>
    ?last stack. mpath H s (MRun p env) [] tr z last stack /\ mterminal last stack = SOME r
Proof
  simp[GSYM mrun_def] >>
  `mrun H (MRun p env) [] s tr z r = mmeaning H (MRun p env) [] s tr z r`
    by metis_tac[machine_exact] >>
  simp[mmeaning_def,mframes_def]
QED

(* Offer admission is an external world transition. The offer's check is
   performed in the current world, then the machine returns to its own
   immutable stack. An offer supplies no continuation or replacement stack. *)
Definition resume_offer_def:
  resume_offer admit live (MRun p env) fs cmd arg ticket v pf = NONE /\
  resume_offer admit live (MEnd r) fs cmd arg ticket v pf = NONE /\
  resume_offer admit live (MWait waiting request slot) fs cmd arg ticket v pf =
    if (cmd,arg,ticket) = (waiting,request,slot) then
      OPTION_MAP (λnow. ([Performed cmd arg (Granted v pf)],now,MEnd (Returned v),fs))
                 (admit live cmd arg ticket v pf)
    else NONE
End

Theorem checked_resume_exact:
  resume_offer admit live control fs cmd arg ticket v pf = SOME (log,z,ctl,ks) <=>
    control = MWait cmd arg ticket /\ admit live cmd arg ticket v pf = SOME z /\
    log = [Performed cmd arg (Granted v pf)] /\ ctl = MEnd (Returned v) /\ ks = fs
Proof
  Cases_on `control` >> simp[resume_offer_def] >>
  rw[] >> metis_tac[]
QED

Theorem parked_cannot_advance:
  mnext H (MWait cmd arg ticket) frames w = [] /\
  (mpath H w (MWait cmd arg ticket) frames tr u c k <=>
     tr = [] /\ u = w /\ c = MWait cmd arg ticket /\ k = frames)
Proof
  simp[mnext_def] >> once_rewrite_tac[mpath_cases] >> simp[mnext_def]
QED

Theorem checkpoint_path_append:
  !s c fs p w at cut. mpath H s c fs p w at cut ==>
    !q z final ks. mpath H w at cut q z final ks ==>
      mpath H s c fs (p ++ q) z final ks
Proof
  ho_match_mp_tac mpath_ind >> simp[] >> metis_tac[mpath_rules,APPEND_ASSOC]
QED

Theorem accepted_resumes_own_frame:
  resume_offer admit live suspended ((body,env)::tail) cmd arg ticket v pf =
      SOME (log,now,ctrl,stack) ==>
  (mrun H ctrl stack now tr z r <=> mrun H (MRun body (v::env)) tail now tr z r)
Proof
  simp[checked_resume_exact] >> rw[] >> simp[machine_meaning,mmeaning_def,mframes_def]
QED

Theorem machine_one_step:
  MEM (x,w,d,gs) (mnext H c fs s) ==> mpath H s c fs x w d gs
Proof
  metis_tac[mpath_rules,APPEND_NIL]
QED

Theorem bind_await_checkpoint:
  H w DAwait arg = (z,Deferred ticket) ==>
  mpath H w (MRun (DBind (DCall DAwait (DLit arg)) body) env) frames
        [Performed DAwait arg (Deferred ticket)] z
        (MWait DAwait arg ticket) ((body,env)::frames)
Proof
  strip_tac >>
  `mpath H w (MRun (DBind (DCall DAwait (DLit arg)) body) env) frames []
     w (MRun (DCall DAwait (DLit arg)) env) ((body,env)::frames)`
    by (irule machine_one_step >> simp[mnext_def]) >>
  `mpath H w (MRun (DCall DAwait (DLit arg)) env) ((body,env)::frames)
     [Performed DAwait arg (Deferred ticket)] z (MWait DAwait arg ticket) ((body,env)::frames)`
    by (irule machine_one_step >> simp[mnext_def,dget_def,after_call_def]) >>
  metis_tac[checkpoint_path_append,APPEND]
QED

(* A concrete admission binds the instruction argument and returned ticket
   to the question, then replays the offered certificate against the live
   claim and checks every choice at the receiving cut. *)
Definition cut_admit_def:
  cut_admit replay issued (pending,live) cmd arg ticket value cert =
    if cmd = DAwait /\ IS_SOME (return_guard replay pending live
          ([arg;ticket],issued) value cert) then SOME (pending,live) else NONE
End

Theorem guarded_checkpoint_use:
  resume_offer (cut_admit replay (issued,old)) (pending,(scope,cases))
    (MWait DAwait arg slot) frames DAwait arg slot v pf =
    SOME ([Performed DAwait arg (Granted v pf)],(pending,(scope,cases)),MEnd (Returned v),frames)
  <=> pending = ([arg;slot],issued,old) /\ (issued,old) = (scope,cases) /\
      replay (scope,cases) v pf /\ cases <> [] /\
      (!id allowed. MEM (id,allowed) cases ==> MEM v allowed)
Proof
  simp[checked_resume_exact,cut_admit_def,IS_SOME_EXISTS,fill_exact] >>
  rw[] >> metis_tac[]
QED

(* The receiving vat appends a verified leaf to its live proof journal.
   The service can offer a value and proof, but it cannot name a new stack.
   The wrapped return_guard checks the old question against today's chart. *)
Definition vat_cut_admit_def:
  vat_cut_admit replay chart pending issued live cmd arg ticket v pf =
    case chart live.present_cut of NONE => NONE | SOME rows =>
      OPTION_MAP (λchecked. FST (admit_node live
        (VatProof live.present_cut rows v (ServiceProof pf))))
        (cut_admit replay issued (pending,([live.present_cut],rows)) cmd arg ticket v pf)
End

Theorem vat_checkpoint_receipt:
  chart live.present_cut = SOME rows ==>
  (vat_cut_admit replay chart pending (issued,old) live cmd arg ticket v pf = SOME now
   <=> cmd = DAwait /\ pending = ([arg;ticket],issued,old) /\
       issued = [live.present_cut] /\ old = rows /\
       node_ok replay live.proof_log (VatProof live.present_cut rows v (ServiceProof pf)) /\
       now = FST (admit_node live (VatProof live.present_cut rows v (ServiceProof pf))))
Proof
  strip_tac >> simp[vat_cut_admit_def,cut_admit_def,IS_SOME_EXISTS,fill_exact,
       node_ok_def,common_decision_exact] >> rw[] >> gvs[] >> metis_tac[]
QED

Theorem vat_resume_preserves_checked_journal:
  resume_offer (vat_cut_admit replay chart pending (issued,old)) live suspended fs
    cmd arg ticket v pf = SOME (log,now,ctrl,stack) /\
    checks_receipts replay [] live.proof_log ==>
    checks_receipts replay [] now.proof_log /\ good_proofs now.proof_log
Proof
  strip_tac >>
  Cases_on `chart live.present_cut`
  >- gvs[checked_resume_exact,vat_cut_admit_def] >>
  fs[checked_resume_exact] >>
  `checks_receipts replay [] now.proof_log` suffices_by metis_tac[closed_context_sound] >>
  qpat_x_assum `chart _ = SOME _` (fn th => gvs[MATCH_MP vat_checkpoint_receipt th,
      admit_node_def,check_receipt_splice,checks_receipts_def])
QED

(* Reclock writes its answer into slot zero. The resumed witness is slot
   one at regraft. A checked proof survives in the journal when its write
   fails. Changing the clock cannot restore a capability's old epoch. *)
Definition reclock_then_write_def:
  reclock_then_write next = DBind (DCall DReclock (DLit next)) (DCall DRegraft (DVar 1))
End

Theorem resumed_revoked_write_after_reclock:
  resume_offer (vat_cut_admit replay chart pending (issued,old)) live suspended
    [(reclock_then_write clock,env)] DAwait arg ticket v pf = SOME (log,now,ctl,stack) /\
  (~live.grant_enabled \/ live.grant_epoch <> 0) /\ chart clock = SOME rows ==>
  (mrun (vat_effect chart supply replay) ctl stack now tr dst out <=>
    tr = [Performed DReclock clock (Granted clock clock); Performed DRegraft v (Denied 2)] /\
    dst = (now with present_cut := clock) /\ out = Refused 2)
Proof
  strip_tac >> (Cases_on `chart live.present_cut`
  >- gvs[checked_resume_exact,vat_cut_admit_def] >>
  qpat_x_assum `chart live.present_cut = SOME _` (fn th =>
  gvs[checked_resume_exact,MATCH_MP vat_checkpoint_receipt th,admit_node_def,
      machine_meaning,mmeaning_def,mframes_def,reclock_then_write_def,drun_def,
      dexec_def,dget_def,dnext_def,dprefixes_def,vat_effect_def,vat_write_def,
      guard_code_def,regraft_decision_def,outcome_of_def,AC CONJ_COMM CONJ_ASSOC]))
QED

val _ = List.app (fn (name,th) => if null (hyp th) then () else raise Fail name)
  (DB.thms "dynamicMachine");
