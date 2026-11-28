Theory conversionSourcePost
Ancestors
  conversionSourceTyping conversionSourcePhase conversionSourceFrame conversionSource
  list pair option sum

(* A failed branch prevents admission. A normal branch contributes all
   its possible output contexts, including typed terminal denials. *)
Definition cty_join_def:
  cty_join (SOME xs) (SOME ys) = SOME (xs ++ ys) /\
  cty_join NONE y = NONE /\
  cty_join (SOME xs) NONE = NONE
End

Definition cty_follow_def:
  cty_follow f [] = SOME [] /\
  cty_follow f (x::xs) = cty_join (f x) (cty_follow f xs)
End

Definition cty_chain_def:
  cty_chain NONE f = NONE /\ cty_chain (SOME xs) f = cty_follow f xs
End

Definition cty_flow_def:
  cty_flow CSId ctx = SOME [ctx] /\
  cty_flow (CSDo ph op) ctx =
    (case cs_at ph ctx of NONE => NONE | SOME c =>
       OPTION_MAP (MAP (λd. d::ctx)) (ctp_next c op)) /\
  cty_flow (CSSeq p q) ctx = cty_chain (cty_flow p ctx) (cty_flow q) /\
  cty_flow (CSIf ph k v p q) ctx =
    (case cs_at ph ctx of NONE => NONE | SOME c =>
       case ctp_tag c k v of NONE => cty_join (cty_flow p ctx) (cty_flow q ctx)
       | SOME b => if b then cty_flow p ctx else cty_flow q ctx)
End

Definition cty_all_def:
  cty_all P NONE = F /\ cty_all P (SOME xs) = EVERY P xs
End

Theorem cty_all_join[simp]:
  cty_all P (cty_join xs ys) = (cty_all P xs /\ cty_all P ys)
Proof Cases_on `xs` >> Cases_on `ys` >> simp[cty_all_def,cty_join_def]
QED

Theorem cty_all_follow:
  !xs. cty_all P (cty_follow f xs) = EVERY (λx. cty_all P (f x)) xs
Proof Induct >> simp[cty_follow_def,cty_all_def]
QED

Theorem cty_all_chain[simp]:
  cty_all P (cty_chain so f) = cty_all (λx. cty_all P (f x)) so
Proof Cases_on `so` >> simp[cty_all_def,cty_chain_def,cty_all_follow]
QED

(* Every continuation must work in every abstract context reached by
   the first program. This gives the exact cut-typestate interface for
   separately checking two programs and then composing them. *)
Theorem cty_flow_contextual:
  !p ctx k. cty_check ctx (cs_lower p k) =
    cty_all (λd. cty_check d k) (cty_flow p ctx)
Proof
  Induct >> simp[cs_lower_def,cty_flow_def,cty_all_def,cty_check_def] >>
  rpt gen_tac >> BasicProvers.every_case_tac >>
  gvs[cty_all_def,EVERY_MAP,combinTheory.o_DEF]
QED

Theorem cty_flow_exact:
  cty_source ctx p <=> ?post. cty_flow p ctx = SOME post
Proof
  simp[cty_source_def,cs_compile_def,cty_flow_contextual,cty_check_def] >>
  Cases_on `cty_flow p ctx` >> simp[cty_all_def,EVERY_MEM]
QED

Theorem cty_sequence_contract:
  cty_source ctx (CSSeq p q) <=>
    ?post. cty_flow p ctx = SOME post /\ EVERY (λd. cty_source d q) post
Proof
  simp[cty_source_def,cs_compile_def,cs_lower_def,cty_flow_contextual] >>
  Cases_on `cty_flow p ctx` >> simp[cty_all_def]
QED

Triviality cty_ok_chain:
  cs_bind k m = (CSOK,st) ==> ?mid. m = (CSOK,mid) /\ k mid = (CSOK,st)
Proof Cases_on `m` >> rw[cs_bind_def] >> gvs[]
QED

Theorem cty_post_sound:
  !p ctx P st final. cty_model act bad good /\ LIST_REL ctp_matches ctx st.cs_history /\
    cty_all P (cty_flow p ctx) /\ cs_eval sdf_read act p st = (CSOK,final) ==>
    ?post. P post /\ LIST_REL ctp_matches post final.cs_history
Proof
  Induct >> simp[cty_flow_def,cty_all_def,cs_eval_def] >- metis_tac[] >-
    (rpt gen_tac >> Cases_on `cs_at c ctx` >> simp[cty_all_def] >>
     Cases_on `ctp_next x a` >> simp[cty_all_def,EVERY_MAP,combinTheory.o_DEF,EVERY_MEM] >>
     strip_tac >> drule_all cty_at >> strip_tac >>
     drule_all cty_step >> simp[] >> strip_tac >> gvs[] >>
     metis_tac[LIST_REL_def]) >-
    (rpt strip_tac >> drule cty_ok_chain >> strip_tac >>
     qpat_x_assum `!cs P st final. _ /\ _ /\ cty_all P (cty_flow p cs) /\ _ ==> _`
        (qspecl_then [`ctx`,`λx. cty_all P (cty_flow p' x)`,`st`,`mid`] mp_tac) >>
     simp[] >> metis_tac[]) >>
  rpt gen_tac >> Cases_on `cs_at c1 ctx` >> simp[cty_all_def] >> strip_tac >>
  drule_all cty_at >> strip_tac >> fs[cs_branch_def,cs_condition_def] >>
  Cases_on `ctp_tag x n0 n` >> gvs[] >> imp_res_tac ctp_tags >>
  BasicProvers.every_case_tac >> gvs[] >> metis_tac[]
QED

Theorem cty_successor_in_flow:
  cty_model act bad good /\ LIST_REL ctp_matches ctx st.cs_history /\
  cty_flow p ctx = SOME post /\ cs_eval sdf_read act p st = (CSOK,final) ==>
  ?d. MEM d post /\ LIST_REL ctp_matches d final.cs_history
Proof
  strip_tac >>
  qspecl_then [`p`,`ctx`,`λd. MEM d post`,`st`,`final`] mp_tac cty_post_sound >>
  simp[cty_all_def,EVERY_MEM]
QED
