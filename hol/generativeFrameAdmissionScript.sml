Theory generativeFrameAdmission
Ancestors generativeFrame generativeFrameWire requestTransportLaws dependentFrameDemand list

Theorem gf_at_member:
  !env i v. gf_at env i = SOME v ==> MEM v env
Proof Induct >> simp[gf_at_def] >> gen_tac >> Cases >> simp[gf_at_def] >> metis_tac[]
QED

(* The destination can depend on the independent reply's declaration.
   A well-typed callback selects a ticket in exactly this extended paid scope. *)
Theorem gf_output_already_paid:
  gf_compile env k p d c = SOME (GFPlan key w dest action) /\
  EVERY (gf_paid fs src) env /\ MEM (src,key,back) fs ==>
  MEM (src,dest,gf_answer action back) fs
Proof
  strip_tac >>
  drule gf_compile_sound >> strip_tac >>
  qpat_x_assum `!a. _` (qspec_then `back` strip_assume_tac) >>
  fs[gf_select_exact] >>
  `MEM (GFTicket di dest (gf_answer action back)) (GFTicket id key back::env)`
    by metis_tac[gf_at_member] >>
  `EVERY (gf_paid fs src) (GFTicket id key back::env)` by simp[gf_paid_def] >>
  fs[EVERY_MEM] >> metis_tac[gf_paid_def]
QED

(* Thus the success criterion eliminates the derived callback obligation even
   though the worker defensively checks its result at the destination. *)
Theorem gf_delivery_minimal:
  gf_compile env k p d c = SOME (GFPlan key w dest action) ==>
  (gf_run (SOME a) fs env h path (GFPlan key w dest action) =
    [3;key;dest;a;rq_ticket_move path a;gf_answer action (rq_ticket_move path a);rq_clock_code path]
   <=> EVERY (gf_paid fs (rq_bit h)) env /\
       MEM (rq_port h path,key,rq_ticket_move path w) fs /\
       MEM (rq_port h path,key,a) fs /\ MEM (rq_bit h,key,rq_ticket_move path a) fs)
Proof rw[gf_delivery_exact] >> metis_tac[gf_output_already_paid]
QED

Definition gf_lexical_debts_def:
  gf_lexical_debts src [] = [] /\
  gf_lexical_debts src (GFName id addr::vs) = gf_lexical_debts src vs /\
  gf_lexical_debts src (GFTicket id addr t::vs) = (src,addr,t)::gf_lexical_debts src vs
End
Theorem gf_lexical_paid:
  !env. EVERY (gf_paid fs src) env <=>
        EVERY (\f. MEM f fs) (gf_lexical_debts src env)
Proof Induct >> simp[gf_lexical_debts_def] >> Cases >> simp[gf_paid_def,gf_lexical_debts_def]
QED

Definition gf_debts_def:
  gf_debts env home path key permit a =
    gf_lexical_debts (rq_bit home) env ++
    [(rq_port home path,key,rq_ticket_move path permit);
     (rq_port home path,key,a); (rq_bit home,key,rq_ticket_move path a)]
End

(* A vat can quote the remaining price of this particular answer. This formula
   ranges over fresh facts, discarded old tables, arbitrary routes, and every
   independent reply after the fiber grows. None of its debts mention the
   callback separately. *)
Theorem gfw_resume_at_cut:
  gf_scope rows [] = SOME env /\ gf_compile env k p d c = SOME (GFPlan key permit dest action) /\
  gf_run NONE issued env home path (GFPlan key permit dest action) = [1] ==>
  (gfw_wire (1::a::(gfw_put_rows (current ++ extra) ++
    gfw_wire (0::(gfw_put_rows issued ++ gfw_put_image (k,p,d,c,home,path,rows))))) =
    [3;key;dest;a;rq_ticket_move path a;gf_answer action (rq_ticket_move path a);rq_clock_code path]
   <=> EVERY (\f. MEM f extra) (df_missing current (gf_debts env home path key permit a)))
Proof
  strip_tac >>
   mp_tac (Q.INST [`fs` |-> `issued`, `later` |-> `current ++ extra`, `h` |-> `home`,
                    `plan` |-> `GFPlan key permit dest action`] gfw_issue_resume) >>
   simp[] >> disch_then SUBST1_TAC >>
   mp_tac (Q.INST [`fs` |-> `current ++ extra`, `h` |-> `home`, `w` |-> `permit`] gf_delivery_minimal) >>
   simp[] >> disch_then SUBST1_TAC >>
   simp[gf_lexical_paid,gf_debts_def,EVERY_MEM,df_missing_mem] >> metis_tac[]
QED

(* Coincidence of the stored address, permit, route and fact table cannot
   license referring to a different generative declaration. *)
Theorem gf_foreign_ordinal_rejected:
  gf_at env k = SOME (GFName i addr) /\
  gf_at env p = SOME (GFTicket j addr w) /\ i <> j ==>
  gf_compile env k p d c = NONE
Proof rw[gf_compile_def,gf_select_def]
QED

Theorem gfw_foreign_clock_stamp:
  gf_scope rows [] = SOME env /\ gf_compile env k p d c = SOME plan /\
  stamp <> gf_stamp home path plan ==>
  gfw_wire (1::a::(gfw_put_rows fs ++ 1::(gfw_put_image (k,p,d,c,home,path,rows) ++ stamp))) = [0]
Proof PURE_REWRITE_TAC [gfw_wire_deliver] >> rw[gfw_deliver_def]
QED

Theorem gf_stamp_remembers_route:
  gf_stamp home path plan = gf_stamp home' path' plan' ==> path = path'
Proof
  Cases_on `plan` >> Cases_on `plan'` >> simp[gf_stamp_def,rq_clock_faithful]
QED
