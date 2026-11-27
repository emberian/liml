Theory dynamicHandoff
Ancestors
  residentDynamics list pair

(* A vat can switch effect providers between two programs. Each alternative
   keeps its own intermediate trace, state and answer. The second observer
   may therefore distinguish two runs which return the same value. *)
Definition dresume_at_def:
  dresume_at provider q env (tr,w,Returned n) = dexec provider q (n::env) w /\
  dresume_at provider q env (tr,w,Parked n) = [] /\
  dresume_at provider q env (tr,w,Refused n) = [] /\
  dresume_at provider q env (tr,w,BadScope) = []
End

Definition dhand_def:
  dhand H p provider q env s =
    MAP (λorigin. (origin,dresume_at provider q env origin)) (dexec H p env s)
End

Theorem carried_origin_exact:
  MEM ((tr,w,r),later) (dhand H p provider q env s) <=>
  drun H p env s tr w r /\ later = dresume_at provider q env (tr,w,r)
Proof
  simp[dhand_def,drun_def,MEM_MAP] >> metis_tac[]
QED

Theorem carried_continuation_exact:
  (?later. MEM ((t,w,Returned n),later) (dhand H p provider q env s) /\
           MEM (u,z,r) later) <=>
  drun H p env s t w (Returned n) /\ drun provider q (n::env) w u z r
Proof
  simp[carried_origin_exact,dresume_at_def,drun_def]
QED

Theorem handoff_obligations:
  MEM ((tr,w,r),later) (dhand H p provider q env s) ==>
  (later <> [] <=> ?n. r = Returned n)
Proof
  rw[carried_origin_exact] >> Cases_on `r` >> simp[dresume_at_def] >>
  metis_tac[every_program_has_an_outcome,drun_def,MEM]
QED

Theorem scoped_handoff:
  dscoped (LENGTH env) p /\ dscoped (SUC (LENGTH env)) q /\
  MEM ((t,w,r),later) (dhand H p provider q env s) ==>
  r <> BadScope /\ !u z. ~MEM (u,z,BadScope) later
Proof
  rw[carried_origin_exact] >> gvs[] >- metis_tac[scoped_runs_safe] >>
  Cases_on `r` >> simp[dresume_at_def] >> metis_tac[scoped_runs_safe,drun_def,LENGTH]
QED

Definition dflatten_at_def:
  dflatten_at (tr,w,Returned n) later = dprefixes tr later /\
  dflatten_at (tr,w,Parked n) later = [(tr,w,Parked n)] /\
  dflatten_at (tr,w,Refused n) later = [(tr,w,Refused n)] /\
  dflatten_at (tr,w,BadScope) later = [(tr,w,BadScope)]
End

Theorem dflatten_next:
  dflatten_at origin (dresume_at provider q env origin) =
  dnext (λw v. dexec provider q (v::env) w) origin
Proof
  PairCases_on `origin` >> Cases_on `origin2` >> simp[dflatten_at_def,dresume_at_def,dnext_def]
QED

(* Forgetting the explicit boundary in a same-provider handoff recovers
   exactly the order, witnesses and stop outcomes of source-language bind. *)
Theorem homogeneous_handoff_is_bind:
  FLAT (MAP (UNCURRY dflatten_at) (dhand H p H q env s)) =
  dexec H (DBind p q) env s
Proof
  simp[dhand_def,dexec_def,MAP_MAP_o,combinTheory.o_DEF,dflatten_next] >>
  AP_TERM_TAC >> AP_THM_TAC >> AP_TERM_TAC >> simp[FUN_EQ_THM]
QED

val _ = List.app (fn (n,th) => if null (hyp th) then () else raise Fail n)
  (DB.thms "dynamicHandoff");
