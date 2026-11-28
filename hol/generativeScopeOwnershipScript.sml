Theory generativeScopeOwnership
Ancestors generativeFrame list pair option arithmetic

(* Every possible incoming payload yields the same compilation. The callback
   index decides whether that payload is abstracted or a ticket is captured. *)
Theorem gf_compile_via_reply:
  !reply. gf_compile env k p d c =
    case gf_select env k p of NONE => NONE | SOME (id,addr,w) =>
    case gf_select (GFTicket id addr reply::env) d c of NONE => NONE | SOME (di,dest,t) =>
      SOME (GFPlan addr w dest (if c = 0 then GFIncoming else GFCaptured t))
Proof
  gen_tac >> Cases_on `d` >> Cases_on `c` >>
  simp[gf_compile_def,gf_select_def,gf_at_def] >>
  BasicProvers.every_case_tac >> gvs[]
QED

Theorem gf_compile_via_select = Q.SPEC `0` gf_compile_via_reply

(* A name's introduction ordinal counts all earlier declarations. Every
   ticket refers strictly backwards in declaration order, hence towards a
   larger de Bruijn index, to the name that supplied its ordinal and address. *)
Definition gf_lexical_def:
  gf_lexical env <=>
    (!k id addr. gf_at env k = SOME (GFName id addr) ==>
       k + SUC id = LENGTH env) /\
    (!p id addr w. gf_at env p = SOME (GFTicket id addr w) ==>
       ?k. p < k /\ gf_at env k = SOME (GFName id addr))
End

Theorem gf_lexical_empty[simp]:
  gf_lexical []
Proof simp[gf_lexical_def,gf_at_def]
QED

Theorem gf_lexical_name:
  gf_lexical env ==> gf_lexical (GFName (LENGTH env) addr::env)
Proof
  simp[gf_lexical_def] >> strip_tac >> conj_tac
  >- (Cases >> simp[gf_at_def,ADD_CLAUSES]) >>
  Cases >> simp[gf_at_def] >> rpt strip_tac >>
  first_x_assum (drule_then strip_assume_tac) >>
  qexists_tac `SUC k` >> simp[gf_at_def]
QED

Theorem gf_lexical_ticket:
  gf_lexical env /\ gf_at env ref = SOME (GFName id addr) ==>
  gf_lexical (GFTicket id addr w::env)
Proof
  simp[gf_lexical_def] >> strip_tac >> conj_tac
  >- (Cases >> simp[gf_at_def,ADD_CLAUSES]) >>
  Cases >> simp[gf_at_def] >> rpt strip_tac
  >- (qexists_tac `SUC ref` >> gvs[gf_at_def]) >>
  first_x_assum (drule_then strip_assume_tac) >>
  qexists_tac `SUC k` >> simp[gf_at_def]
QED

Theorem gf_scope_preserves_lexical:
  !rows env decoded. gf_lexical env /\ gf_scope rows env = SOME decoded ==>
    gf_lexical decoded
Proof
  Induct >> simp[gf_scope_def,FORALL_PROD] >> rpt gen_tac >>
  BasicProvers.every_case_tac >> gvs[] >>
  metis_tac[gf_lexical_name,gf_lexical_ticket]
QED

Theorem gf_scope_lexical:
  gf_scope rows [] = SOME env ==> gf_lexical env
Proof metis_tac[gf_scope_preserves_lexical,gf_lexical_empty]
QED

Theorem gf_scope_name_ordinal:
  gf_scope rows [] = SOME env /\ gf_at env k = SOME (GFName id addr) ==>
  k + SUC id = LENGTH env
Proof metis_tac[gf_scope_lexical,gf_lexical_def]
QED

Theorem gf_scope_ticket_owner_index:
  gf_scope rows [] = SOME env /\ gf_at env p = SOME (GFTicket id addr w) ==>
  p < LENGTH env - SUC id /\
  gf_select env (LENGTH env - SUC id) p = SOME (id,addr,w)
Proof
  strip_tac >>
  `?k. p < k /\ gf_at env k = SOME (GFName id addr)`
    by metis_tac[gf_scope_lexical,gf_lexical_def] >>
  `k + SUC id = LENGTH env` by metis_tac[gf_scope_name_ordinal] >>
  `LENGTH env - SUC id = k` by decide_tac >>
  simp[gf_select_exact]
QED

Theorem gf_scope_ticket_owner:
  gf_scope rows [] = SOME env /\ gf_at env p = SOME (GFTicket id addr w) ==>
  ?!k. gf_select env k p = SOME (id,addr,w)
Proof
  rw[gf_select_exact,EXISTS_UNIQUE_THM] >>
  metis_tac[gf_scope_lexical,gf_lexical_def,EQ_ADD_RCANCEL]
QED

Theorem gf_scope_permit_one_key:
  gf_scope rows [] = SOME env /\
  gf_select env k p = SOME (id,addr,w) /\
  gf_select env other p = SOME (id',addr',w') ==> k = other
Proof
  rw[gf_select_exact] >> gvs[] >>
  metis_tac[gf_scope_name_ordinal,EQ_ADD_RCANCEL]
QED

(* The incoming branch must return to this very key slot, including when
   several names denote the same external address. *)
Theorem gf_scope_incoming_iff:
  gf_scope rows [] = SOME env ==>
  (gf_compile env k p d c = SOME (GFPlan addr w dest GFIncoming) <=>
   d = SUC k /\ c = 0 /\ dest = addr /\
   ?id. gf_select env k p = SOME (id,addr,w))
Proof
  strip_tac >> Cases_on `d` >> Cases_on `c` >>
  simp[gf_compile_def] >> BasicProvers.every_case_tac >> gvs[gf_select_exact] >>
  rw[] >> gvs[] >> metis_tac[gf_scope_name_ordinal,EQ_ADD_RCANCEL]
QED

(* Each accepted declaration pushes exactly one slot. Replaying any accepted
   suffix therefore preserves all earlier selections at their shifted indices. *)
Theorem gf_scope_lookup_shift:
  !rows env decoded. gf_scope rows env = SOME decoded ==>
    !k. gf_at decoded (LENGTH rows + k) = gf_at env k
Proof
  Induct >> simp[gf_scope_def,FORALL_PROD] >> rpt gen_tac >>
  BasicProvers.every_case_tac >> gvs[] >> strip_tac >> gen_tac >>
  first_x_assum drule >> disch_then (qspec_then `SUC k` mp_tac) >>
  simp[gf_at_def,ADD_CLAUSES]
QED

Theorem gf_scope_select_shift:
  gf_scope rows env = SOME decoded ==>
  gf_select decoded (LENGTH rows + k) (LENGTH rows + p) = gf_select env k p
Proof
  strip_tac >> drule gf_scope_lookup_shift >> simp[gf_select_def]
QED
