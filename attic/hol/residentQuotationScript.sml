Theory residentQuotation
Ancestors
  residentMode residentChecker residentCalculus arithmetic list option combin

Datatype:
  rq_box = RQBox (rc_ty list) rc_ty rc_term
End

Definition rq_quote_def:
  rq_quote J G A t =
    if rc_context_check J G /\ rc_infer J G t = SOME A then SOME (RQBox G A t) else NONE
End

Definition rq_specialise_def:
  rq_specialise J D s (RQBox G A t) =
    if IS_SOME (rq_quote J G A t) /\ rc_subok J D G s then rq_quote J D (rc_tsub s A) (rc_sub s t) else NONE
End

Theorem rq_beta:
  rc_wfctx J G /\ rc_wfctx J D /\ rc_has J G t A /\ rc_subok J D G s ==>
    rq_specialise J D s (RQBox G A t) = SOME (RQBox D (rc_tsub s A) (rc_sub s t))
Proof
  rw[rq_specialise_def,rq_quote_def,rc_context_check_exact,rc_infer_exact] >> metis_tac[rc_substitution]
QED

Theorem rq_eta:
  rq_specialise J G RVar (RQBox G A t) = rq_quote J G A t
Proof
  simp[rq_specialise_def,rc_identity_substitution] >> Cases_on `rq_quote J G A t` >> simp[]
QED

Theorem rq_checked_specialisation_composes:
  rc_wfctx J G /\ rc_wfctx J D /\ rc_wfctx J E /\
  rc_has J G t A /\ rc_subok J D G s /\ rc_subok J E D d ==>
  OPTION_BIND (rq_specialise J D s (RQBox G A t)) (rq_specialise J E d) =
  rq_specialise J E (rc_sub d o s) (RQBox G A t)
Proof
  strip_tac >>
  `rc_has J D (rc_sub s t) (rc_tsub s A)` by metis_tac[rc_substitution] >>
  `rc_subok J E G (rc_sub d o s)` by metis_tac[rc_compose_substitutions] >>
  simp[rq_beta,rc_tsub_comp,rc_sub_comp]
QED

(* A concrete observed number can inhabit Nat immediately. Packaging it as a
   grounded witness requires the registry judgment for the root and question
   obtained by instantiating the older telescope entries. This finite runner
   handles literal indices here; the typed structural operation above admits
   arbitrary well-typed contextual substitutions. *)
Definition rq_decode_def:
  rq_decode J RNat n = SOME (RLit n) /\
  rq_decode J (RGround r q) n =
    case (r,q) of
       (RLit i, RLit j) => if J i j n then SOME (RKnown i j n) else NONE
     | _ => NONE
End

Theorem rq_decode_typed:
  !A n t. rq_decode J A n = SOME t ==> rc_has J [] t A
Proof
  Cases >> simp[rq_decode_def] >> rw[] >>
  gvs[AllCaseEqs()] >> metis_tac[rc_has_rules]
QED

Definition rq_env_def:
  rq_env J allow live h [] args =
    (if args = [] then SOME RVar else NONE) /\
  rq_env J allow live h (A::G) args =
    case args of [] => NONE | a::rest =>
      OPTION_BIND (rq_env J allow live h G rest) (\s.
        OPTION_BIND (rq_read allow live h a) (\n.
          OPTION_MAP (\t. rc_cons t s) (rq_decode J (rc_tsub s A) n)))
End

Theorem rq_cons_shift[local]:
  (rc_cons t s o SUC) = s
Proof
  simp[FUN_EQ_THM]
QED

Theorem rq_extend_realisation:
  rc_subok J [] G s /\ rc_has J [] t (rc_tsub s A) ==>
    rc_subok J [] (A::G) (rc_cons t s)
Proof
  simp[rc_subok_def] >> rpt strip_tac >> Cases_on `i` >>
  gvs[rc_tsub_tren,rq_cons_shift,AllCaseEqs()] >> metis_tac[]
QED

Theorem rq_environment_typed:
  !G args s. rq_env J allow live h G args = SOME s ==> rc_subok J [] G s
Proof
  Induct >> simp[rq_env_def] >>
  rw[] >> gvs[AllCaseEqs(),rc_subok_def] >>
  metis_tac[rq_extend_realisation,rq_decode_typed,rc_subok_def]
QED

Theorem rq_environment_arity:
  !G args s. rq_env J allow live h G args = SOME s ==> LENGTH args = LENGTH G
Proof
  Induct >> simp[rq_env_def] >> rw[] >> gvs[AllCaseEqs()] >> metis_tac[]
QED

Theorem rq_environment_natural:
  !G args. rq_env J allow live h G (rq_arguments args s) =
    rq_env J allow live (\i. rq_read allow live h (s i)) G args
Proof
  Induct >> Cases_on `args` >> simp[rq_env_def,rq_arguments_def,rq_substitution_read] >>
  fs[rq_arguments_def]
QED

Definition rq_instantiate_def:
  rq_instantiate J allow live h args (RQBox G A t) =
    if IS_SOME (rq_quote J G A t) then
      OPTION_MAP (\s. RQBox [] (rc_tsub s A) (rc_sub s t)) (rq_env J allow live h G args)
    else NONE
End

Theorem rq_force_preserves_type:
  rq_instantiate J allow live h args (RQBox G A t) = SOME b ==>
  ?s. rq_env J allow live h G args = SOME s /\ rc_subok J [] G s /\
      rc_has J [] (rc_sub s t) (rc_tsub s A) /\
      b = RQBox [] (rc_tsub s A) (rc_sub s t)
Proof
  Cases_on `rq_env J allow live h G args` >>
  Cases_on `rc_has J G t A` >> Cases_on `rc_wfctx J G` >>
  simp[rq_instantiate_def,rq_quote_def,rc_context_check_exact,rc_infer_exact] >>
  rw[] >> imp_res_tac rq_environment_typed >> simp[] >>
  irule rc_substitution >> metis_tac[]
QED

Theorem rq_force_natural:
  !b. rq_instantiate J allow live h (rq_arguments args s) b =
    rq_instantiate J allow live (\i. rq_read allow live h (s i)) args b
Proof
  Cases >> simp[rq_instantiate_def,rq_environment_natural]
QED

Theorem rq_finite_checker_splices_package:
  rc_inst_check facts D G args t A B ==>
  rq_specialise (rc_admits facts) D (rc_list_sub args) (RQBox G A t) =
    SOME (RQBox D B (rc_sub (rc_list_sub args) t))
Proof
  simp[rc_inst_check_exact,rc_decide_exact] >> metis_tac[rq_beta]
QED

(* In the telescope [p : Ground r q, q : Nat, r : Nat], the index of r
   under p's declaration is 1. Looking up p from the full telescope
   raises both indices by one. A successful fill returns recorded evidence
   for precisely that instantiated family. *)
Definition rq_ticket_def:
  rq_ticket = RQBox [RGround (RVar 1) (RVar 0);RNat;RNat]
                    (RGround (RVar 2) (RVar 1)) (RVar 0)
End

Theorem rq_grounded_ticket:
  let accept = (\r q n. r = 73 /\ q = 11 /\ n = 23) in
  let live = (\m k. if m = 7 /\ k = 3 then SOME 23 else NONE) in
  let args = [RQTether 7 3;RQHole 0;RQLock 4 (RQValue 73)] in
    rq_instantiate accept (\_. T) live (\_. SOME 11) args rq_ticket =
      SOME (RQBox [] (RGround (RLit 73) (RLit 11)) (RKnown 73 11 23)) /\
    rq_instantiate accept (\_. T) live (\_. SOME 12) args rq_ticket = NONE /\
    rq_instantiate accept (\m. m <> 7) live (\_. SOME 11) args rq_ticket = NONE /\
    rq_instantiate accept (\m. m <> 4) live (\_. SOME 11) args rq_ticket = NONE
Proof
  EVAL_TAC
QED

val _ = List.app (fn (name,th) => if null (hyp th) then () else raise Fail name)
  (DB.thms "residentQuotation");
