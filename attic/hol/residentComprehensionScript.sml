Theory residentComprehension
Ancestors
  residentChecker residentCalculus list option arithmetic combin

(* The finite substitutions inhabitants can carry. The value at an index
   outside the named telescope is a totalization for HOL functions; the
   support theorem shows it is never consulted by a typed term. *)
Definition rc_args_def[simp]:
  rc_args [] i = RLit 0 /\
  rc_args (a::su) i = rc_cons a (rc_args su) i
End
Definition rc_mor_def:
  rc_mor J D G su <=> LENGTH su = LENGTH G /\ rc_subok J D G (rc_args su)
End
Definition rc_mid_def:
  rc_mid (G:rc_ty list) = GENLIST RVar (LENGTH G)
End
Definition rc_mcompose_def:
  rc_mcompose d s = MAP (rc_sub (rc_args d)) s
End

Theorem rc_args_at:
  !su i. i < LENGTH su ==> rc_args su i = EL i su
Proof
  Induct >> simp[] >> Cases_on `i` >> simp[]
QED
Theorem rc_args_shift[simp]:
  rc_args (t::su) o SUC = rc_args su
Proof
  simp[FUN_EQ_THM]
QED
Theorem rc_args_compose:
  !su d. rc_args (rc_mcompose d su) = rc_sub (rc_args d) o rc_args su
Proof
  Induct >> simp[rc_mcompose_def,FUN_EQ_THM] >> rpt gen_tac >> Cases_on `x` >>
  fs[rc_mcompose_def,FUN_EQ_THM]
QED
Theorem rc_mor_composition:
  rc_mor J E D d /\ rc_mor J D G s ==> rc_mor J E G (rc_mcompose d s)
Proof
  simp[rc_mor_def,rc_args_compose] >> metis_tac[rc_compose_substitutions,rc_mcompose_def,LENGTH_MAP]
QED
Theorem rc_mor_assoc:
  rc_mcompose e (rc_mcompose d s) = rc_mcompose (rc_mcompose e d) s
Proof
  Induct_on `s` >> simp[rc_mcompose_def,rc_sub_comp] >>
  metis_tac[rc_args_compose,rc_mcompose_def]
QED
Theorem rc_empty_terminal:
  rc_mor J D [] su <=> su = []
Proof
  simp[rc_mor_def,rc_subok_def]
QED

(* Extension of the syntactic context is represented by pairing a map with
   an actual term whose dependent type has first been reindexed along it. *)
Theorem rc_pairing:
  rc_mor J D (A::G) (t::su) <=>
    rc_mor J D G su /\ rc_has J D t (rc_tsub (rc_args su) A)
Proof
  simp[rc_mor_def,rc_subok_def] >>
  eq_tac >> strip_tac >> simp[]
  >- (conj_tac
      >- (rpt strip_tac >> first_x_assum (qspecl_then [`SUC i`,`rc_tren SUC A'`] mp_tac) >>
          simp[rc_tsub_tren])
      >> first_x_assum (qspecl_then [`0`,`rc_tren SUC A`] mp_tac) >> simp[rc_tsub_tren])
  >> Cases >> simp[rc_tsub_tren] >> rpt strip_tac >> gvs[AllCaseEqs(),rc_tsub_tren]
QED
Theorem rc_extension_universal:
  rc_mor J D (A::G) rho <=>
   ?s t. rho = t::s /\ rc_mor J D G s /\ rc_has J D t (rc_tsub (rc_args s) A)
Proof
  Cases_on `rho` >> simp[rc_mor_def,rc_subok_def,rc_pairing] >>
  metis_tac[rc_pairing,rc_mor_def,rc_subok_def]
QED
Theorem rc_pair_naturality:
  rc_mcompose d (t::s) = rc_sub (rc_args d) t :: rc_mcompose d s
Proof
  simp[rc_mcompose_def]
QED

Definition rc_scoped_def[simp]:
  rc_scoped n (RVar i) = (i < n) /\ rc_scoped n (RLit k) = T /\
  rc_scoped n (RAdd a b) = (rc_scoped n a /\ rc_scoped n b) /\
  rc_scoped n (RLet a b) = (rc_scoped n a /\ rc_scoped (SUC n) b) /\
  rc_scoped n (RKnown r q p) = T /\
  rc_scoped n (RSeal r q p) = (rc_scoped n r /\ rc_scoped n q /\ rc_scoped n p)
End
Theorem rc_lookup_bound:
  !G i A. rc_lookup G i = SOME A ==> i < LENGTH G
Proof
  Induct >> simp[] >> Cases_on `i` >> simp[] >> metis_tac[]
QED
Theorem rc_typed_scope:
  !G t A. rc_has J G t A ==> rc_scoped (LENGTH G) t
Proof
  ho_match_mp_tac rc_has_ind >> simp[] >> metis_tac[rc_lookup_bound]
QED
Theorem rc_lift_agrees[local]:
  (!i. i < n ==> s i = d i) ==>
  !i. i < SUC n ==> rc_lift s i = rc_lift d i
Proof
  strip_tac >> Cases >> simp[]
QED
Theorem rc_sub_agrees:
  !t n s d. rc_scoped n t /\ (!i. i < n ==> s i = d i) ==> rc_sub s t = rc_sub d t
Proof
  Induct >> simp[] >> metis_tac[rc_lift_agrees]
QED
Theorem rc_sub_mid:
  rc_has J G t A ==> rc_sub (rc_args (rc_mid G)) t = t
Proof
  strip_tac >> `!i. i < LENGTH G ==> rc_args (rc_mid G) i = RVar i`
    by simp[rc_mid_def,rc_args_at,EL_GENLIST] >>
  metis_tac[rc_sub_agrees,rc_typed_scope,rc_sub_id]
QED
Theorem rc_tsub_mid:
  rc_wft J G A ==> rc_tsub (rc_args (rc_mid G)) A = A
Proof
  Cases_on `A` >> simp[] >> metis_tac[rc_sub_mid]
QED
Theorem rc_identity_morphism:
  rc_wfctx J G ==> rc_mor J G G (rc_mid G)
Proof
  rw[rc_mor_def,rc_subok_def,rc_mid_def] >>
  `i < LENGTH G` by metis_tac[rc_lookup_bound] >>
  `rc_wft J G A` by metis_tac[rc_lookup_formed] >>
  simp[rc_args_at,EL_GENLIST] >> metis_tac[rc_tsub_mid,rc_mid_def,rc_has_rules]
QED
Theorem rc_mor_left_identity:
  !s G. rc_mor J D G s ==> rc_mcompose (rc_mid D) s = s
Proof
  Induct >> simp[rc_mcompose_def] >> Cases_on `G` >> simp[rc_empty_terminal,rc_pairing] >>
  metis_tac[rc_sub_mid,rc_mcompose_def]
QED
Theorem rc_mor_right_identity:
  rc_mor J D G s ==> rc_mcompose s (rc_mid G) = s
Proof
  simp[rc_mor_def,rc_mcompose_def,rc_mid_def,LIST_EQ_REWRITE,EL_MAP,EL_GENLIST] >>
  metis_tac[rc_args_at]
QED

Definition rc_proj_def:
  rc_proj (G:rc_ty list) = GENLIST (RVar o SUC) (LENGTH G)
End
Theorem rc_mid_ext:
  rc_mid (A::G) = RVar 0 :: rc_proj G
Proof
  simp[rc_mid_def,rc_proj_def,GENLIST_CONS,o_DEF]
QED
Theorem rc_display_typed:
  rc_wfctx J (A::G) ==>
    rc_mor J (A::G) G (rc_proj G) /\
    rc_has J (A::G) (RVar 0) (rc_tsub (rc_args (rc_proj G)) A)
Proof
  metis_tac[rc_identity_morphism,rc_mid_ext,rc_pairing]
QED
Theorem rc_project_pair:
  LENGTH s = LENGTH G ==> rc_mcompose (t::s) (rc_proj G) = s
Proof
  simp[rc_mcompose_def,rc_proj_def,LIST_EQ_REWRITE,EL_MAP,EL_GENLIST] >>
  metis_tac[rc_args_at]
QED
Definition rc_mlift_def:
  rc_mlift s = RVar 0 :: MAP (rc_ren SUC) s
End
Theorem rc_args_map_shift[local]:
  !s. rc_args (MAP (rc_ren SUC) s) = rc_ren SUC o rc_args s
Proof
  Induct >> simp[FUN_EQ_THM] >> rpt gen_tac >> Cases_on `x` >> fs[FUN_EQ_THM]
QED
Theorem rc_lift_vector:
  rc_args (rc_mlift s) = rc_lift (rc_args s)
Proof
  simp[rc_mlift_def,FUN_EQ_THM] >> Cases >> simp[rc_args_map_shift]
QED
Theorem rc_lift_morphism:
  rc_mor J D G s ==> rc_mor J (rc_tsub (rc_args s) A::D) (A::G) (rc_mlift s)
Proof
  simp[rc_mor_def,rc_lift_vector] >> strip_tac >> conj_tac
  >- simp[rc_mlift_def]
  >> metis_tac[rc_subok_up]
QED
Theorem rc_lift_projects:
  rc_mcompose (v::g) (rc_mlift s) = v :: rc_mcompose g s
Proof
  simp[rc_mcompose_def,rc_mlift_def,MAP_MAP_o] >>
  AP_THM_TAC >> AP_TERM_TAC >> simp[FUN_EQ_THM,rc_sub_ren]
QED

(* A cone is a substitution into D and a substitution into G.A agreeing
   after the display map. Its unique factor is pairing the same term with
   the substitution into D. This is a pullback of contexts with syntax. *)
Theorem rc_display_pullback:
  rc_mor J E D g /\ rc_mor J E (A::G) h /\
  rc_mcompose h (rc_proj G) = rc_mcompose g s ==>
  ?!k. rc_mor J E (rc_tsub (rc_args s) A::D) k /\
       rc_mcompose k (rc_proj D) = g /\ rc_mcompose k (rc_mlift s) = h
Proof
  Cases_on `h`
  >- simp[rc_mor_def]
  >> simp[rc_pairing] >> strip_tac >>
  `LENGTH g = LENGTH D /\ LENGTH t = LENGTH G` by metis_tac[rc_mor_def] >>
  `t = rc_mcompose g s` by metis_tac[rc_project_pair] >>
  simp[EXISTS_UNIQUE_THM] >> conj_tac
  >- (qexists_tac `h'::g` >> simp[rc_pairing,rc_project_pair,rc_lift_projects,
                                      rc_tsub_comp,rc_args_compose] >>
      metis_tac[rc_args_compose])
  >> rpt strip_tac >> Cases_on `k` >> Cases_on `k'` >>
     gvs[rc_mor_def,rc_lift_projects] >> metis_tac[rc_project_pair]
QED
Theorem rc_project_term:
  rc_has J G t A ==> rc_sub (rc_args (rc_proj G)) t = rc_ren SUC t
Proof
  strip_tac >>
  `!i. i < LENGTH G ==> rc_args (rc_proj G) i = (RVar o SUC) i`
    by simp[rc_proj_def,rc_args_at,EL_GENLIST] >>
  `rc_sub (rc_args (rc_proj G)) t = rc_sub (RVar o SUC) t`
    by metis_tac[rc_sub_agrees,rc_typed_scope] >>
  metis_tac[rc_sub_ren,rc_sub_id]
QED
Theorem rc_project_vector:
  !s G. rc_mor J D G s ==> rc_mcompose (rc_proj D) s = MAP (rc_ren SUC) s
Proof
  Induct >> simp[rc_mcompose_def] >> Cases_on `G` >> simp[rc_pairing,rc_empty_terminal] >>
  metis_tac[rc_project_term,rc_mcompose_def]
QED
Theorem rc_display_square:
  rc_mor J D G s ==>
    rc_mcompose (rc_mlift s) (rc_proj G) = rc_mcompose (rc_proj D) s
Proof
  strip_tac >>
  `LENGTH (MAP (rc_ren SUC) s) = LENGTH G` by fs[rc_mor_def] >>
  simp[rc_mlift_def,rc_project_pair] >> metis_tac[rc_project_vector]
QED

Theorem rc_args_valuation[local]:
  (rc_eval e o rc_args (t::s)) o SUC = rc_eval e o rc_args s
Proof
  simp[FUN_EQ_THM]
QED
Theorem rc_model_substitution:
  !G s D e. rc_mor J D G s /\ rc_sem_env J D e ==>
    rc_sem_env J G (rc_eval e o rc_args s)
Proof
  Induct >> simp[] >> Cases_on `s`
  >- simp[rc_mor_def]
  >> simp[rc_pairing,rc_args_valuation] >> rpt strip_tac >>
     metis_tac[rc_soundness,rc_sem_type_sub]
QED

(* The checker uses an open-variable tail after exhausting its finite
   argument list. A formed telescope cannot observe that tail. *)
Theorem rc_list_sub_at:
  !s i. i < LENGTH s ==> rc_list_sub s i = EL i s
Proof
  Induct >> simp[] >> Cases_on `i` >> fs[rc_list_sub_def]
QED
Theorem rc_vector_checker_term:
  rc_has J G t A /\ LENGTH s = LENGTH G ==>
    rc_sub (rc_list_sub s) t = rc_sub (rc_args s) t
Proof
  metis_tac[rc_typed_scope,rc_sub_agrees,rc_list_sub_at,rc_args_at]
QED
Theorem rc_vector_checker_type:
  rc_wft J G A /\ LENGTH s = LENGTH G ==>
    rc_tsub (rc_list_sub s) A = rc_tsub (rc_args s) A
Proof
  Cases_on `A` >> simp[] >> metis_tac[rc_vector_checker_term]
QED
Theorem rc_check_morphism:
  !G s. rc_wfctx J G ==> (rc_check_args J D G s <=> rc_mor J D G s)
Proof
  Induct >> Cases_on `s` >>
  simp[rc_check_args_def,rc_empty_terminal,rc_pairing,rc_infer_exact,rc_mor_def] >>
  rpt strip_tac >> gvs[rc_checked_substitution_exact,rc_mor_def] >>
  metis_tac[rc_vector_checker_type,rc_mor_def]
QED

val _ = List.app (fn (name,th) => if null (hyp th) then () else raise Fail name)
  (DB.thms "residentComprehension");
