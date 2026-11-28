Theory residentFamilyInterpretation
Ancestors
  residentFamilySyntax residentCalculus residentFamilies list option pair arithmetic

(* The observation interface represents values of different arities without
   positing a universal HOL value type containing its entire function space.
   A ground value answers the empty observation. A pair offers a component.
   A function accepts an actual inhabitant of its declared argument family. *)
Datatype:
  rf_demand = RFHead | RFTail | RFAt num
End

Definition rf_observe_def:
  rf_observe J e (RFReturn t) p =
    (if p = [] then SOME (rc_eval e t) else NONE) /\
  rf_observe J e (RFPair a b) p =
    (case p of
       RFHead::rest => if rest = [] then SOME (rc_eval e a) else NONE
     | RFTail::rest => rf_observe J e b rest | _ => NONE) /\
  rf_observe J e (RFLam A u) p =
    (case p of
       RFAt x::rest => if rc_sem_type J e A x then rf_observe J (rc_cons x e) u rest else NONE
     | _ => NONE)
End

Definition rf_valid_def:
  (rf_valid J e (RFBase A) obs <=>
    ?v. obs [] = SOME v /\ rc_sem_type J e A v /\
        !d p. obs (d::p) = NONE) /\
  (rf_valid J e (RFSigma A B) obs <=>
    ?v. obs [RFHead] = SOME v /\ rc_sem_type J e A v /\
        rf_valid J (rc_cons v e) B (λp. obs (RFTail::p)) /\
        obs [] = NONE /\ (!x p. obs (RFAt x::p) = NONE) /\
        (!d p. obs (RFHead::d::p) = NONE)) /\
  (rf_valid J e (RFPi A B) obs <=>
    obs [] = NONE /\ (!p. obs (RFHead::p) = NONE /\ obs (RFTail::p) = NONE) /\
    !x. if rc_sem_type J e A x then rf_valid J (rc_cons x e) B (λp. obs (RFAt x::p))
        else (!p. obs (RFAt x::p) = NONE))
End

Theorem rf_sem_lift[local]:
  rc_eval (rc_cons x e) o rc_lift s = rc_cons x (rc_eval e o s)
Proof
  simp[FUN_EQ_THM] >> Cases >> simp[rc_eval_ren]
QED

Theorem rf_sem_one[local]:
  rc_eval e o rc_one t = rc_cons (rc_eval e t) e
Proof
  simp[FUN_EQ_THM,rc_one_def] >> Cases >> simp[]
QED

Theorem rf_observe_sub:
  !t e s p. rf_observe J e (rf_sub s t) p = rf_observe J (rc_eval e o s) t p
Proof
  Induct >> simp[rf_observe_def,rc_eval_sub] >> rpt gen_tac >>
  Cases_on `p` >> simp[] >> Cases_on `h` >>
  simp[rc_sem_type_sub,rc_eval_sub,rf_sem_lift]
QED

Theorem rf_valid_sub:
  !ty e s h. rf_valid J e (rf_tsub s ty) h = rf_valid J (rc_eval e o s) ty h
Proof
  Induct >> simp[rf_valid_def,rc_sem_type_sub,rf_sem_lift]
QED

Theorem rf_obs_eta[local]:
  (λp. rf_observe J e u p) = rf_observe J e u
Proof
  simp[FUN_EQ_THM]
QED

Theorem rf_sem_cons_env[local]:
  rc_sem_env J G e /\ rc_sem_type J e A x ==> rc_sem_env J (A::G) (rc_cons x e)
Proof
  simp[]
QED

Theorem rf_return_valid[local]:
  rf_valid J e (RFBase A) (rf_observe J e (RFReturn u)) <=>
    rc_sem_type J e A (rc_eval e u)
Proof
  simp[rf_valid_def,rf_observe_def]
QED

Theorem rf_pair_valid[local]:
  rf_valid J e (RFSigma A B) (rf_observe J e (RFPair a b)) <=>
    rc_sem_type J e A (rc_eval e a) /\
    rf_valid J (rc_cons (rc_eval e a) e) B (rf_observe J e b)
Proof
  simp[rf_valid_def,rf_observe_def,rf_obs_eta]
QED

Theorem rf_lam_valid[local]:
  rf_valid J e (RFPi A B) (rf_observe J e (RFLam A t)) <=>
    !x. rc_sem_type J e A x ==> rf_valid J (rc_cons x e) B (rf_observe J (rc_cons x e) t)
Proof
  simp[rf_valid_def,rf_observe_def] >> eq_tac >> rpt strip_tac >>
  first_x_assum (qspec_then `x` mp_tac) >> rw[] >> fs[rf_obs_eta]
QED

Theorem rf_observation_soundness:
  !G t ty. rf_has J G t ty ==> !e. rc_sem_env J G e ==>
    rf_valid J e ty (rf_observe J e t)
Proof
  ho_match_mp_tac rf_has_ind >>
  simp[rf_return_valid,rf_pair_valid,rf_lam_valid,rf_valid_sub,rf_sem_one] >>
  metis_tac[rc_soundness,rf_sem_cons_env]
QED

Theorem rf_typed_section:
  rf_has J G t ty ==>
  fam_section (rc_sem_env J G) (λe. rf_valid J e ty) (λe. rf_observe J e t)
Proof
  simp[fam_section_def] >> metis_tac[rf_observation_soundness]
QED

(* These clauses have values in HOL's pair and function carriers, preserving
   the changing codomain of a projection or application. *)
Theorem rf_pair_section:
  rf_valid J e (RFSigma A B) h ==>
    fam_sigma (λr x. rc_sem_type J r A x)
              (λrx. rf_valid J (rc_cons (SND rx) (FST rx)) B)
              e (THE (h [RFHead]),λp. h (RFTail::p))
Proof
  simp[rf_valid_def,fam_sigma_def] >> metis_tac[THE_DEF]
QED

Theorem rf_function_section:
  rf_valid J e (RFPi A B) h ==>
    fam_pi (λr x. rc_sem_type J r A x)
           (λrx. rf_valid J (rc_cons (SND rx) (FST rx)) B) e
           (λx. if rc_sem_type J e A x then SOME (λp. h (RFAt x::p)) else NONE)
Proof
  simp[rf_valid_def,fam_pi_def] >> metis_tac[]
QED

Theorem rf_call_observation:
  rf_has J G f (RFPi A B) /\ rc_has J G a A /\ rc_sem_env J G e ==>
    ?u. rf_apply f a = SOME u /\
        rf_has J G u (rf_tsub (rc_one a) B) /\
        !p. rf_observe J e u p = rf_observe J e f (RFAt (rc_eval e a)::p)
Proof
  strip_tac >> `rc_sem_type J e A (rc_eval e a)` by metis_tac[rc_soundness] >>
  drule_all rf_pi_elim >> strip_tac >> qexists_tac `b` >> simp[] >>
  Cases_on `f` >> gvs[rf_apply_def,rf_observe_def,rf_observe_sub,rf_sem_one] >>
  qpat_x_assum `rf_has _ _ _ (RFPi _ _)` mp_tac >> once_rewrite_tac[rf_has_cases] >> rw[] >> gvs[]
QED

Theorem rf_source_capsule:
  rf_has J (A::G) t ty ==>
  fam_section (rc_sem_env J G)
    (fam_code (λcode (r,x). SOME (rf_observe J (rc_cons x r) code))
              (λr x. rc_sem_type J r A x)
              (λ(r,x). rf_valid J (rc_cons x r) ty))
    (fam_quote t I)
Proof
  simp[fam_quote_intro] >> metis_tac[rf_observation_soundness,rf_sem_cons_env]
QED

Theorem rf_receipt_execution:
  J r q w ==>
  rf_observe J e (rf_receipt_program r) [RFAt q;RFAt w;RFHead] = SOME q /\
  rf_observe J e (rf_receipt_program r) [RFAt q;RFAt w;RFTail] = SOME w
Proof
  strip_tac >> simp[rf_receipt_program_def,rf_observe_def] >>
  once_rewrite_tac[arithmeticTheory.ONE] >> simp[]
QED

Theorem rf_receipt_wrong_question:
  ~J r q w ==> rf_observe J e (rf_receipt_program r) (RFAt q::RFAt w::rest) = NONE
Proof
  simp[rf_receipt_program_def,rf_observe_def]
QED

val _ = List.app (fn (name,th) => if null (hyp th) then () else raise Fail name)
  (DB.thms "residentFamilyInterpretation");
