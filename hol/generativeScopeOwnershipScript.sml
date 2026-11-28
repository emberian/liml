Theory generativeScopeOwnership
Ancestors generativeFrameWire generativeFrame interactionResidentParts rich_list list pair option arithmetic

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

(* A reply is pushed after scope growth. Its zero index stays fixed while
   every older reference under that binder is shifted by the new scope size. *)
Definition gf_under_reply_def:
  gf_under_reply n 0 = 0 /\
  gf_under_reply n (SUC k) = SUC (n + k)
End

Theorem gf_under_reply_zero[simp]:
  gf_under_reply n k = 0 <=> k = 0
Proof Cases_on `k` >> simp[gf_under_reply_def]
QED

Theorem gf_scope_reply_lookup_shift:
  gf_scope rows env = SOME decoded ==>
  gf_at (s::decoded) (gf_under_reply (LENGTH rows) k) = gf_at (s::env) k
Proof
  strip_tac >> drule_then assume_tac gf_scope_lookup_shift >>
  Cases_on `k` >> asm_rewrite_tac[gf_under_reply_def,gf_at_def]
QED

Theorem gf_scope_reply_select_shift:
  gf_scope rows env = SOME decoded ==>
  gf_select (s::decoded) (gf_under_reply (LENGTH rows) d) (gf_under_reply (LENGTH rows) c) =
  gf_select (s::env) d c
Proof
  strip_tac >> drule_then assume_tac gf_scope_reply_lookup_shift >>
  asm_rewrite_tac[gf_select_def]
QED

Theorem gf_scope_compile_shift:
  gf_scope rows env = SOME decoded ==>
  gf_compile decoded (LENGTH rows + k) (LENGTH rows + p)
    (gf_under_reply (LENGTH rows) d) (gf_under_reply (LENGTH rows) c) =
  gf_compile env k p d c
Proof
  strip_tac >> pure_rewrite_tac[gf_compile_via_select] >>
  drule_then assume_tac gf_scope_select_shift >>
  drule_then assume_tac gf_scope_reply_select_shift >> simp[]
QED

Theorem gf_grow_prefix_step[local]:
  (?prefix. LENGTH prefix = n /\ decoded = prefix ++ slot::env) ==>
  ?added. LENGTH added = SUC n /\ decoded = added ++ env
Proof strip_tac >> qexists_tac `prefix ++ [slot]` >> simp[ADD1]
QED

Theorem gf_scope_grows_by_rows:
  !rows env decoded. gf_scope rows env = SOME decoded ==>
    ?added. LENGTH added = LENGTH rows /\ decoded = added ++ env
Proof
  Induct >> simp[gf_scope_def,FORALL_PROD] >> rpt gen_tac >>
  BasicProvers.every_case_tac >> gvs[] >> metis_tac[gf_grow_prefix_step]
QED

Theorem gf_scope_append:
  !rows env. gf_scope (rows ++ extra) env =
    case gf_scope rows env of NONE => NONE | SOME mid => gf_scope extra mid
Proof
  Induct >> simp[gf_scope_def,FORALL_PROD] >> rpt gen_tac >>
  BasicProvers.every_case_tac >> gvs[]
QED

(* At the later site every added ticket must be paid by that site's fact
   table. The remainder of the run rechecks the old scope there as usual. *)
Theorem gf_scope_run_growth:
  gf_scope rows env = SOME decoded ==>
  gf_run reply later decoded h path plan =
    if EVERY (gf_paid later (rq_bit h)) (TAKE (LENGTH rows) decoded) then
      gf_run reply later env h path plan
    else [2]
Proof
  strip_tac >> drule_then strip_assume_tac gf_scope_grows_by_rows >>
  `TAKE (LENGTH rows) decoded = added` by metis_tac[TAKE_LENGTH_APPEND] >>
  Cases_on `EVERY (gf_paid later (rq_bit h)) added` >> Cases_on `plan` >>
  asm_simp_tac bool_ss [gf_run_def,LET_THM,EVERY_APPEND]
QED

Theorem gf_scope_preserve_success:
  gf_scope rows env = SOME decoded /\
  gf_run reply fs env h path plan = result /\ result <> [2] ==>
  (gf_run reply fs decoded h path plan = result <=>
   EVERY (gf_paid fs (rq_bit h)) (TAKE (LENGTH rows) decoded))
Proof
  strip_tac >> drule_then assume_tac gf_scope_run_growth >>
  Cases_on `EVERY (gf_paid fs (rq_bit h)) (TAKE (LENGTH rows) decoded)` >> simp[]
QED

Definition gfw_grow_image_def:
  gfw_grow_image extra (k,p,d,c,h,path,rows) =
    (LENGTH extra + k, LENGTH extra + p,
     gf_under_reply (LENGTH extra) d, gf_under_reply (LENGTH extra) c,
     h,path,rows ++ extra)
End

(* Rebase the suspended bytes by changing the declaration image and keeping
   its stamp. Delivery checks that stamp against the recompiled frame. *)
Definition gfw_rebase_suspension_def:
  gfw_rebase_suspension extra (1::code) =
    (case gfw_get_image code of NONE => [0] | SOME (im,stamp) =>
       1::(gfw_put_image (gfw_grow_image extra im) ++ stamp)) /\
  gfw_rebase_suspension extra _ = [0]
End

Theorem gfw_rebase_encoded:
  gfw_rebase_suspension extra (1::(gfw_put_image im ++ stamp)) =
    1::(gfw_put_image (gfw_grow_image extra im) ++ stamp)
Proof
  `gfw_get_image (gfw_put_image im ++ stamp) = SOME (im,stamp)`
    by simp[REWRITE_RULE [ird_exact_def] gfw_image_exact] >>
  simp[gfw_rebase_suspension_def]
QED

Theorem gfw_rebased_resume:
  gf_scope rows [] = SOME env /\ gf_scope extra env = SOME decoded /\
  gf_compile env k p d c = SOME plan /\ gf_run NONE issued env h path plan = [1] ==>
  let cut = gfw_wire (0::(gfw_put_rows issued ++ gfw_put_image (k,p,d,c,h,path,rows))) in
    gfw_wire (1::a::(gfw_put_rows later ++ gfw_rebase_suspension extra cut)) =
      if EVERY (gf_paid later (rq_bit h)) (TAKE (LENGTH extra) decoded) then
        gfw_wire (1::a::(gfw_put_rows later ++ cut))
      else [2]
Proof
  strip_tac >>
  `gf_scope (rows ++ extra) [] = SOME decoded` by simp[gf_scope_append] >>
  `gf_compile decoded (LENGTH extra + k) (LENGTH extra + p)
       (gf_under_reply (LENGTH extra) d) (gf_under_reply (LENGTH extra) c) = SOME plan`
    by metis_tac[gf_scope_compile_shift] >>
  asm_simp_tac (srw_ss()) [LET_THM,gfw_wire_issue,gfw_issue_def,gfw_rebase_encoded,
    gfw_wire_deliver,gfw_deliver_def,gfw_grow_image_def] >>
  metis_tac[gf_scope_run_growth]
QED

Theorem gfw_rebased_delivery_exact:
  gf_scope rows [] = SOME env /\ gf_scope extra env = SOME decoded /\
  gf_compile env k p d c = SOME (GFPlan key w dest action) /\
  gf_run NONE issued env h path (GFPlan key w dest action) = [1] ==>
  let cut = gfw_wire (0::(gfw_put_rows issued ++ gfw_put_image (k,p,d,c,h,path,rows)));
      src = rq_bit h; dst = rq_port h path; back = rq_ticket_move path a;
      out = gf_answer action back in
  (gfw_wire (1::a::(gfw_put_rows later ++ gfw_rebase_suspension extra cut)) =
    [3;key;dest;a;back;out;rq_clock_code path] <=>
   EVERY (gf_paid later src) (TAKE (LENGTH extra) decoded) /\
   EVERY (gf_paid later src) env /\
   MEM (dst,key,rq_ticket_move path w) later /\ MEM (dst,key,a) later /\
   MEM (src,key,back) later /\ MEM (src,dest,out) later)
Proof
  strip_tac >> drule_all (SIMP_RULE bool_ss [LET_THM] gfw_rebased_resume) >>
  disch_then assume_tac >> drule_all gfw_issue_resume >> disch_then assume_tac >>
  Cases_on `EVERY (gf_paid later (rq_bit h)) (TAKE (LENGTH extra) decoded)` >>
  asm_simp_tac bool_ss [LET_THM] >> simp[gf_delivery_exact]
QED
