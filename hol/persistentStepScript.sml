Theory persistentStep
Ancestors
  dynamicMachine residentDynamics list option pair arithmetic

(* A provider supplies a live owner state at offer time. The receiving
   world's admission relation controls how that offer may change the world.
   Restart is a separate resident policy at the last successful value. *)
Datatype:
  resident_event = TickLocal (dmark list)
                 | TickOffer 'w dcmd num num num num
                 | TickRestart num
                 | TickIdle
End

Definition idle_control_def:
  idle_control (MRun p env) = F /\
  idle_control (MEnd r) = (case r of Refused n => T | Parked n => T | _ => F) /\
  idle_control (MWait c a t) = T
End

Definition resident_tick_def:
  (resident_tick H admit policy (w,c,fs) (TickLocal marks) (u,d,gs) <=>
   MEM (marks,u,d,gs) (mnext H c fs w)) /\
  (resident_tick H admit policy (w,c,fs) (TickOffer live cmd arg ticket v pf) (u,d,gs) <=>
   resume_offer admit live c fs cmd arg ticket v pf =
     SOME ([Performed cmd arg (Granted v pf)],u,d,gs)) /\
  (resident_tick H admit policy (w,c,fs) (TickRestart v) dst <=>
   c = MEnd (Returned v) /\ fs = [] /\
   ?body. policy w v = SOME body /\ dscoped 1 body /\ dst = (w,MRun body [v],[])) /\
  (resident_tick H admit policy (w,c,fs) TickIdle dst <=>
   idle_control c /\ dst = (w,c,fs))
End

Definition stack_scoped_def:
  stack_scoped ([]:(dprog # num list) list) = T /\
  stack_scoped ((body,env)::fs) = (dscoped (SUC (LENGTH env)) body /\ stack_scoped fs)
End

Definition control_scoped_def:
  control_scoped (MRun p env) = dscoped (LENGTH env) p /\
  control_scoped (MEnd r) = (r <> BadScope) /\
  control_scoped (MWait c a t) = T
End

Definition resident_scoped_def:
  resident_scoped (w,c,fs) = (control_scoped c /\ stack_scoped fs)
End

Theorem control_after_call[simp]:
  control_scoped (after_call cmd arg reply)
Proof
  Cases_on `reply` >> simp[control_scoped_def,after_call_def]
QED

Theorem local_step_scoped:
  !c fs. control_scoped c /\ stack_scoped fs /\
         MEM (marks,z,d,gs) (mnext H c fs w) ==> control_scoped d /\ stack_scoped gs
Proof
  Cases >> rpt gen_tac
  >- (rename1 `mnext H (MRun p env) fs w` >> Cases_on `p` >>
      simp[mnext_def,control_scoped_def,dscoped_def,dget_scoped,
           IS_SOME_EXISTS,stack_scoped_def] >>
      rpt strip_tac >> gvs[control_scoped_def,stack_scoped_def] >>
      rpt CASE_TAC >> gvs[control_scoped_def] >>
      TRY (Cases_on `H w d' x` >> gvs[])  >> Cases_on `x=x'` >> gvs[])
  >- (rename1 `mnext H (MEnd result) fs w` >> Cases_on `result` >> Cases_on `fs` >>
      simp[mnext_def,control_scoped_def] >> PairCases_on `h` >>
      simp[mnext_def,control_scoped_def,stack_scoped_def] >> rw[] >>
      gvs[control_scoped_def,stack_scoped_def])
  >- simp[mnext_def]
QED

Theorem persistent_preservation:
  !src e dst. resident_scoped src /\ resident_tick H admit policy src e dst ==>
              resident_scoped dst
Proof
  rpt gen_tac >> PairCases_on `src` >> PairCases_on `dst` >> Cases_on `e` >>
  simp[resident_scoped_def,resident_tick_def,checked_resume_exact] >>
  rpt strip_tac >> gvs[control_scoped_def,stack_scoped_def] >> metis_tac[local_step_scoped]
QED

Theorem rejected_offer_has_no_successor:
  resume_offer admit live c fs cmd arg ticket v pf = NONE ==>
  !dst. ~resident_tick H admit policy (w,c,fs) (TickOffer live cmd arg ticket v pf) dst
Proof
  strip_tac >> gen_tac >> PairCases_on `dst` >> simp[resident_tick_def]
QED

Theorem admitted_offer_uses_own_stack:
  resident_tick H admit policy (w,c,fs) (TickOffer live cmd arg ticket v pf) (u,d,gs)
  <=> c = MWait cmd arg ticket /\ admit live cmd arg ticket v pf = SOME u /\
      d = MEnd (Returned v) /\ gs = fs
Proof
  simp[resident_tick_def,checked_resume_exact]
QED

Theorem idle_exact:
  resident_tick H admit policy (w,c,fs) TickIdle dst <=>
  dst = (w,c,fs) /\
  ((?cmd arg ticket. c = MWait cmd arg ticket) \/ (?r. c = MEnd (Refused r)) \/
   (?t. c = MEnd (Parked t)))
Proof
  Cases_on `c` >> simp[resident_tick_def,idle_control_def] >>
  Cases_on `d` >> simp[] >> metis_tac[]
QED

(* This subrelation admits precisely the finite local prefix before
   ownership passes to a proof provider or to the restart policy. *)
Inductive local_ticks:
  (!w c fs. local_ticks H admit policy (w,c,fs) [] (w,c,fs)) /\
  (!s c fs marks w d gs rest z fin ks.
    resident_tick H admit policy (s,c,fs) (TickLocal marks) (w,d,gs) /\
    local_ticks H admit policy (w,d,gs) rest (z,fin,ks) ==>
    local_ticks H admit policy (s,c,fs) (marks ++ rest) (z,fin,ks))
End

Theorem local_path_ticks:
  !s c fs marks z d gs. mpath H s c fs marks z d gs ==>
                        local_ticks H admit policy (s,c,fs) marks (z,d,gs)
Proof
  ho_match_mp_tac mpath_ind >> metis_tac[local_ticks_rules,resident_tick_def]
QED

Theorem local_ticks_path:
  !src marks dst. local_ticks H admit policy src marks dst ==>
  mpath H (FST src) (FST (SND src)) (SND (SND src)) marks
          (FST dst) (FST (SND dst)) (SND (SND dst))
Proof
  ho_match_mp_tac local_ticks_ind >> simp[resident_tick_def] >> metis_tac[mpath_rules]
QED

Theorem local_ticks_adequacy:
  drun H p env w tr z r <=>
  ?last stack. local_ticks H admit policy (w,MRun p env,[]) tr (z,last,stack) /\
               mterminal last stack = SOME r
Proof
  simp[operational_adequacy] >> metis_tac[local_path_ticks,local_ticks_path,FST,SND]
QED

(* A two-tick resident continually asks its owner. Every dispatch increments
   the world's counter and journals its pre-increment value as the proof.
   The policy receives the last answer as the next activation's argument. *)
Definition loop_body_def:
  loop_body = DCall DAsk (DVar 0)
End

Definition loop_state_def:
  loop_state v (w:num,running:bool) =
    if running then (w,MRun loop_body [v],[]) else (w,MEnd (Returned v),[])
End

Definition loop_index_def:
  loop_index 0 = (0n,F) /\
  loop_index (SUC n) =
    let (w,running) = loop_index n in
    if running then (SUC w,F) else (w,T)
End

Theorem loop_positions:
  !n. loop_index (n+n) = (n,F) /\ loop_index (SUC (n+n)) = (n,T)
Proof
  Induct >> fs[loop_index_def,ADD_CLAUSES]
QED

Theorem persistent_loop:
  !i. resident_tick (λw cmd arg. (SUC w,Granted arg w)) admit (λw v. SOME loop_body)
        (loop_state v (loop_index i))
        (if SND (loop_index i) then
           TickLocal [Performed DAsk v (Granted v (FST (loop_index i)))] else TickRestart v)
        (loop_state v (loop_index (SUC i)))
Proof
  gen_tac >> Cases_on `loop_index i` >> Cases_on `r` >>
  simp[loop_state_def,loop_index_def,resident_tick_def,loop_body_def,mnext_def,
       after_call_def,dget_def,dscoped_def,descope_def]
QED

val _ = List.app (fn (name,th) => if null (hyp th) then () else raise Fail name)
  (DB.thms "persistentStep");
