Theory openAuthorityImage
Ancestors
  openAuthorityProjection openImage arithmetic list option pair

(* Keep the actual program counter, grant, value, and entire checked tape.
   Each participant chooses how this local receipt names the proposed joint
   statement. A common result retains both original receipts. *)
Definition oai_offer_def:
  oai_offer result =
    case FST result of
      OIWrote pc g v => SOME (pc,g,v,SND result)
    | _ => NONE
End

Definition oai_join_def:
  oai_join advertise accept left right =
    case (oai_offer left,oai_offer right) of
      (SOME l,SOME r) =>
        if advertise l = accept r then SOME (advertise l,l,r) else NONE
    | _ => NONE
End

Theorem oai_joint_exact:
  (oai_join advertise accept left right = SOME (turn,l,r)) <=>
    oai_offer left = SOME l /\ oai_offer right = SOME r /\
    advertise l = turn /\ accept r = turn
Proof
  simp[oai_join_def] >> BasicProvers.every_case_tac >> gvs[] >> metis_tac[]
QED

Theorem oai_lossless_disclosure:
  oai_offer left = SOME l /\ oai_offer right = SOME r ==>
  (IS_SOME (oai_join (f o advertise) (f o accept) left right) <=>
   f (advertise l) = f (accept r)) /\
  (IS_SOME (oai_join advertise accept left right) <=> advertise l = accept r)
Proof
  rw[oai_join_def] >> simp[]
QED

Triviality oai_step_granted:
  oi_step code facts grants pc tape = OIAt (OIWrote endPc g v) ==> MEM g grants
Proof
  simp[oi_step_def] >> Cases_on `oi_fetch code pc` >> simp[] >>
  Cases_on `x` >> simp[] >> BasicProvers.every_case_tac >> rw[] >> gvs[]
QED

Triviality oai_drive_granted:
  !n pc tape endPc g v tail. oi_drive code facts grants n pc tape =
    (OIWrote endPc g v,tail) ==> MEM g grants
Proof
  Induct >> rw[oi_drive_def] >>
  Cases_on `oi_step code facts grants pc tape` >> gvs[] >>
  metis_tac[oai_step_granted]
QED

Theorem oai_current_grant:
  (oai_offer (oi_run old new entry tape facts grants fuel) = SOME (pc,g,v,tail)) ==>
  MEM g grants
Proof
  rw[oi_run_def,oai_offer_def] >> gvs[] >>
  Cases_on `oi_load old new facts entry entry 0 tape` >> gvs[] >>
  Cases_on `q` >> gvs[] >>
  Cases_on `oi_drive new facts grants fuel n0 r` >> gvs[] >>
  Cases_on `q` >> gvs[] >> metis_tac[oai_drive_granted]
QED

Theorem oai_joint_binds_live_parties:
  oai_join adv ack
    (oi_run old new ent tape facts grants fuel)
    (oi_run old' new' ent' tape' facts' grants' fuel') =
    SOME (t,(pc,g,v,h),(pc',g',v',h')) ==>
  MEM g grants /\ MEM g' grants' /\
  adv (pc,g,v,h) = t /\ ack (pc',g',v',h') = t
Proof
  simp[oai_joint_exact] >> metis_tac[oai_current_grant]
QED

(* Two edits change only the residual code after the archived answer. The
   receiving vats replay the IDENTICAL query, answer and clock bit. They
   both report a permitted write with the same actual grant and pc. *)
Definition oai_transfer_def:
  oai_transfer n = [OIAsk 4 [] 1; OIPut 3 n 0 0]
End

Definition oai_resume_def:
  oai_resume grants n =
    oi_run (oai_transfer 0) (oai_transfer n) 0 [(4,17,T)] [(4,17,T)] grants 0
End

Triviality oai_fetch_tail[simp]:
  oi_fetch (i::j::is) 1 = SOME j
Proof once_rewrite_tac[arithmeticTheory.ONE] >> pure_rewrite_tac[oi_fetch_def] >> simp[]
QED

Theorem oai_resume_actual:
  oai_resume grants n =
    ((if MEM 3 grants then OIWrote 1 3 n else OIDenied 1 3),[(4,17,T)])
Proof
  simp[oai_resume_def,oai_transfer_def,oi_run_def,oi_image_ok_def,oi_node_ok_def,
       oi_load_def,oi_advance_def,oi_next_def,oi_fetch_def,oi_drive_def,oi_step_def,
       oi_eval_def] >> Cases_on `MEM 3 grants` >> simp[]
QED

(* For a joint instruction requiring both participants to commit to the
   same amount, disclosing only the grant accepts a spliced proposal.
   Disclosing the amount automatically adapts to either edited program. *)
Theorem oai_edited_binding:
  (IS_SOME (oai_join (λ(pc,g,v,trace). g) (λ(pc,g,v,trace). g)
    (oai_resume [3] x) (oai_resume [3] y))) /\
  (IS_SOME (oai_join (λ(pc,g,v,trace). v) (λ(pc,g,v,trace). v)
    (oai_resume [3] x) (oai_resume [3] y)) <=> x = y) /\
  (oai_join adv ack (oai_resume [] x) (oai_resume [3] y) = NONE)
Proof
  simp[oai_resume_actual,oai_offer_def,oai_join_def] >> rw[]
QED
