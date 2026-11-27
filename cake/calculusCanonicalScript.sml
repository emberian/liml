Theory calculusCanonical
Ancestors calculusFrames residentCalculus list option arithmetic

Definition rc_pack_frame_def:
  rc_pack_frame (FTerm t) = rc_pack_term t /\
  rc_pack_frame (FType A) = rc_pack_type A
End

Definition rc_pack_stack_def:
  rc_pack_stack [] = [] /\
  rc_pack_stack (f::st) = rc_pack_stack st ++ rc_pack_frame f
End


Theorem rc_unpack_step_conserve:
  rc_unpack (opn::xs) st = SOME final ==>
    ?rest s. rc_unpack rest s = SOME final /\ LENGTH rest <= LENGTH xs /\
             rc_pack_stack s ++ rest = rc_pack_stack st ++ (opn::xs)
Proof
  simp[Once rc_unpack_def] >> rw[] >> gvs[AllCaseEqs()] >>
  first_assum (fn th => let val (f,_)=dest_comb(lhs(concl th))
                           val (_,xs)=dest_comb f
                           val (_,s)=dest_comb(lhs(concl th))
                        in exists_tac xs >> exists_tac s end) >>
  simp[rc_pack_stack_def,rc_pack_frame_def,rc_pack_term_def,rc_pack_type_def,
       GSYM APPEND_ASSOC,Excl "APPEND_ASSOC"]
QED

Theorem rc_unpack_sound:
  !xs st final. rc_unpack xs st = SOME final ==>
    rc_pack_stack final = rc_pack_stack st ++ xs
Proof
  gen_tac >> completeInduct_on `LENGTH xs` >> Cases_on `xs` >- simp[rc_unpack_def] >>
  rpt strip_tac >> imp_res_tac rc_unpack_step_conserve >> metis_tac[arithmeticTheory.LESS_EQ_IMP_LESS_SUC,LENGTH]
QED

Theorem rc_pack_stack_context[simp]:
  !G. rc_pack_stack (MAP FType G) = rc_pack_context G
Proof
  Induct >> simp[rc_pack_stack_def,rc_pack_context_def,rc_pack_frame_def]
QED

Theorem rc_context_of_exact:
  !st G. rc_context_of st = SOME G <=> st = MAP FType G
Proof
  Induct >- (Cases >> simp[rc_context_of_def]) >>
  Cases >> Cases >> simp[rc_context_of_def,AllCaseEqs()] >> metis_tac[]
QED

(* Every accepted tape is the canonical encoding of the returned judgement.
   The implication from left to right quantifies over arbitrary input tokens. *)
Theorem rc_unpack_judgement_exact:
  rc_unpack tape [] = SOME (FType A::FTerm t::MAP FType G) <=>
    tape = rc_pack_context G ++ rc_pack_term t ++ rc_pack_type A
Proof
  eq_tac >> strip_tac >| [
    drule rc_unpack_sound >> simp[rc_pack_stack_def,rc_pack_frame_def],
    gvs[rc_unpack_judgement]
  ]
QED
