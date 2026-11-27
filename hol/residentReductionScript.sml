Theory residentReduction
Ancestors
  residentCalculus arithmetic relation option list

(* Weak-head reduction for the pure calculus. Let substitutes the unevaluated
   argument. Addition demands two numerals; sealing exposes its checked proof. *)
Inductive rc_step:
  (!t u. rc_step (RLet t u) (rc_sub (rc_one t) u)) /\
  (!r q p. rc_step (RSeal r q p) p) /\
  (!m n. rc_step (RAdd (RLit m) (RLit n)) (RLit (m+n))) /\
  (!t t' u. rc_step t t' ==> rc_step (RAdd t u) (RAdd t' u)) /\
  (!m u u'. rc_step u u' ==> rc_step (RAdd (RLit m) u) (RAdd (RLit m) u'))
End

Definition rc_literal_def:
  rc_literal (RLit n) = SOME n /\ rc_literal _ = NONE
End

Definition rc_next_def:
  rc_next (RVar i) = NONE /\
  rc_next (RLit n) = NONE /\
  rc_next (RKnown r q p) = NONE /\
  rc_next (RLet a b) = SOME (rc_sub (rc_one a) b) /\
  rc_next (RSeal r q p) = SOME p /\
  rc_next (RAdd a b) =
    (case rc_literal a of
       NONE => OPTION_MAP (\a'. RAdd a' b) (rc_next a)
     | SOME n => case rc_literal b of
         NONE => OPTION_MAP (RAdd a) (rc_next b)
       | SOME m => SOME (RLit (n + m)))
End

Theorem rc_literal_some[simp]:
  rc_literal t = SOME n <=> t = RLit n
Proof
  Cases_on `t` >> simp[rc_literal_def]
QED

Theorem rc_literal_steps[simp]:
  ~rc_step (RLit n) t
Proof
  once_rewrite_tac[rc_step_cases] >> simp[]
QED

Theorem rc_step_next:
  !t u. rc_step t u ==> rc_next t = SOME u
Proof
  ho_match_mp_tac rc_step_ind >> simp[rc_next_def,rc_literal_def] >>
  rpt strip_tac >> Cases_on `rc_literal t` >> gvs[rc_next_def]
QED

Theorem rc_next_step:
  !t u. rc_next t = SOME u ==> rc_step t u
Proof
  Induct >> simp[rc_next_def,rc_step_rules] >>
  rpt strip_tac >> gvs[AllCaseEqs()] >> metis_tac[rc_step_rules,ADD_COMM]
QED

Theorem rc_next_exact:
  rc_next t = SOME u <=> rc_step t u
Proof metis_tac[rc_step_next,rc_next_step]
QED

Theorem rc_deterministic:
  rc_step t u /\ rc_step t v ==> u = v
Proof metis_tac[rc_step_next,optionTheory.SOME_11]
QED

(* Syntactic size can grow on a let step. This interpretation charges each
   occurrence of a bound variable the potential of its unevaluated argument. *)
Definition rc_weight_def[simp]:
  rc_weight e (RVar i) = e i /\
  rc_weight e (RLit n) = 0n /\
  rc_weight e (RKnown r q p) = 0 /\
  rc_weight e (RAdd a b) = SUC (rc_weight e a + rc_weight e b) /\
  rc_weight e (RSeal r q p) = SUC (rc_weight e p) /\
  rc_weight e (RLet a b) = SUC (rc_weight (rc_cons (rc_weight e a) e) b)
End

Theorem rc_weight_ren_env[local]:
  rc_cons x e o rc_up f = rc_cons x (e o f)
Proof simp[FUN_EQ_THM] >> Cases >> simp[]
QED
Theorem rc_weight_ren:
  !t e f. rc_weight e (rc_ren f t) = rc_weight (e o f) t
Proof Induct >> simp[rc_weight_ren_env]
QED
Theorem rc_weight_lift[local]:
  rc_weight (rc_cons x e) o rc_lift s = rc_cons x (rc_weight e o s)
Proof
  `rc_cons x e o SUC = e` by simp[FUN_EQ_THM] >>
  simp[FUN_EQ_THM] >> Cases >> simp[rc_weight_ren]
QED
Theorem rc_weight_sub:
  !t e s. rc_weight e (rc_sub s t) = rc_weight (rc_weight e o s) t
Proof Induct >> simp[rc_weight_lift]
QED
Theorem rc_weight_open[local]:
  rc_weight e o rc_one t = rc_cons (rc_weight e t) e
Proof simp[FUN_EQ_THM,rc_one_def] >> Cases >> simp[]
QED

Theorem rc_step_cost:
  !t u. rc_step t u ==> !e. rc_weight e t = SUC (rc_weight e u)
Proof
  ho_match_mp_tac rc_step_ind >> simp[rc_weight_sub,rc_weight_open]
QED

Definition rc_drive_def:
  rc_drive 0 t = t /\
  rc_drive (SUC n) t = case rc_next t of NONE => t | SOME u => rc_drive n u
End
Definition rc_normalize_def:
  rc_normalize t = rc_drive (rc_weight (K 0) t) t
End

Theorem rc_drive_normal:
  !n t. rc_weight (K 0) t <= n ==> rc_next (rc_drive n t) = NONE
Proof
  Induct >> rw[rc_drive_def]
  >- (Cases_on `rc_next t` >> simp[] >>
      imp_res_tac rc_next_step >> imp_res_tac rc_step_cost >>
      first_x_assum (qspec_then `K 0` mp_tac) >> simp[])
  >> Cases_on `rc_next t` >> simp[] >> first_x_assum irule >>
     `rc_step t x` by metis_tac[rc_next_step] >>
     `rc_weight (K 0) t = SUC (rc_weight (K 0) x)` by metis_tac[rc_step_cost] >>
     decide_tac
QED

Theorem rc_drive_steps:
  !n t. RTC rc_step t (rc_drive n t)
Proof
  Induct >> simp[rc_drive_def] >> gen_tac >> Cases_on `rc_next t` >>
  simp[] >> metis_tac[rc_next_step,RTC_RULES]
QED

Theorem rc_normalize_total:
  RTC rc_step t (rc_normalize t) /\ rc_next (rc_normalize t) = NONE
Proof simp[rc_normalize_def,rc_drive_steps,rc_drive_normal]
QED

Theorem rc_add_inversion:
  rc_has J G (RAdd a b) A <=> A = RNat /\ rc_has J G a RNat /\ rc_has J G b RNat
Proof CONV_TAC (LHS_CONV (REWR_CONV rc_has_cases)) >> simp[] >> metis_tac[]
QED

Theorem rc_value_inversion:
  (rc_has J G (RLit n) A <=> A = RNat) /\
  (rc_has J G (RKnown r q p) A <=>
      A = RGround (RLit r) (RLit q) /\ J r q p)
Proof
  conj_tac >> CONV_TAC (LHS_CONV (REWR_CONV rc_has_cases)) >> simp[] >> metis_tac[]
QED

Theorem rc_step_preservation:
  !t u. rc_step t u ==> !G A. rc_has J G t A ==> rc_has J G u A
Proof
  ho_match_mp_tac rc_step_ind >> rpt conj_tac >> rpt gen_tac
  >- (CONV_TAC (LAND_CONV (REWR_CONV rc_has_cases)) >> simp[] >> metis_tac[rc_substitution,rc_open_typed])
  >- (CONV_TAC (LAND_CONV (REWR_CONV rc_has_cases)) >> simp[] >> metis_tac[])
  >> simp[rc_add_inversion,rc_value_inversion] >> metis_tac[]
QED

Theorem rc_step_eval:
  !t u. rc_step t u ==> !e. rc_eval e t = rc_eval e u
Proof
  `!e t. rc_eval e o rc_one t = rc_cons (rc_eval e t) e`
    by (simp[FUN_EQ_THM,rc_one_def] >> rpt gen_tac >> Cases_on `x` >> simp[]) >>
  ho_match_mp_tac rc_step_ind >> simp[rc_eval_sub]
QED

Theorem rc_steps_eval:
  RTC rc_step t u ==> !e. rc_eval e t = rc_eval e u
Proof
  map_every qid_spec_tac [`u`,`t`] >> ho_match_mp_tac RTC_INDUCT >>
  metis_tac[rc_step_eval]
QED

Theorem rc_steps_preservation:
  RTC rc_step t u ==> !G A. rc_has J G t A ==> rc_has J G u A
Proof
  map_every qid_spec_tac [`u`,`t`] >> ho_match_mp_tac RTC_INDUCT >>
  metis_tac[rc_step_preservation]
QED

Theorem rc_normalize_eval:
  rc_eval e (rc_normalize t) = rc_eval e t
Proof metis_tac[rc_normalize_total,rc_steps_eval]
QED

Theorem rc_normalize_typed:
  rc_has J G t A ==> rc_has J G (rc_normalize t) A
Proof metis_tac[rc_normalize_total,rc_steps_preservation]
QED

Definition rc_value_def:
  rc_value (RLit n) = T /\ rc_value (RKnown r q p) = T /\ rc_value _ = F
End

Theorem rc_closed_progress:
  !t A. rc_has J [] t A ==> rc_value t \/ ?u. rc_step t u
Proof
  Induct
  >- (once_rewrite_tac[rc_has_cases] >> simp[])
  >- simp[rc_value_def]
  >- (rpt strip_tac >> fs[rc_add_inversion] >>
      `(!a. rc_has J [] a RNat /\ rc_value a ==> ?n. a = RLit n)` by
        (Cases >> simp[rc_value_def,rc_value_inversion]) >>
      metis_tac[rc_step_rules])
  >> simp[rc_value_def] >> metis_tac[rc_step_rules]
QED

Theorem rc_closed_canonical:
  rc_has J [] t A ==>
    (case A of RNat => ?n. rc_normalize t = RLit n
     | RGround r q => ?a b p. rc_normalize t = RKnown a b p /\
         r = RLit a /\ q = RLit b /\ J a b p)
Proof
  strip_tac >>
  `rc_has J [] (rc_normalize t) A` by metis_tac[rc_normalize_typed] >>
  `rc_value (rc_normalize t)` by
    metis_tac[rc_closed_progress,rc_step_next,rc_normalize_total,optionTheory.NOT_SOME_NONE] >>
  Cases_on `rc_normalize t` >> fs[rc_value_def,rc_value_inversion] >> simp[]
QED

Theorem rc_normalized_numeral:
  rc_has J [] t RNat ==> rc_normalize t = RLit (rc_eval (K 0) t)
Proof
  strip_tac >> drule rc_closed_canonical >> simp[] >> strip_tac >>
  metis_tac[rc_normalize_eval,rc_eval_def]
QED

Theorem rc_step_same_normal:
  rc_step t u ==> rc_normalize t = rc_normalize u
Proof
  strip_tac >>
  `rc_weight (K 0) t = SUC (rc_weight (K 0) u)` by metis_tac[rc_step_cost] >>
  `rc_next t = SOME u` by metis_tac[rc_step_next] >> simp[rc_normalize_def,rc_drive_def]
QED

Theorem rc_normal_form_unique:
  !t u. RTC rc_step t u ==> rc_next u = NONE ==> rc_normalize t = u
Proof
  `!n u. rc_next u = NONE ==> rc_drive n u = u`
    by (Cases >> simp[rc_drive_def]) >>
  ho_match_mp_tac RTC_INDUCT >> metis_tac[rc_normalize_def,rc_step_same_normal]
QED

Theorem rc_normalize_idempotent:
  rc_normalize (rc_normalize t) = rc_normalize t
Proof
  metis_tac[rc_normal_form_unique,rc_normalize_total,RTC_REFL]
QED

Theorem rc_duplicating_let:
  let t = RLet (RAdd (RLit 2) (RLit 3)) (RAdd (RVar 0) (RVar 0)) in
    rc_weight (K 0) t = 4 /\
    rc_next t = SOME (RAdd (RAdd (RLit 2) (RLit 3)) (RAdd (RLit 2) (RLit 3))) /\
    rc_drive 3 t = RAdd (RLit 5) (RLit 5) /\ rc_normalize t = RLit 10
Proof EVAL_TAC
QED

(* The resident is re-checked against its current admitted statement store.
   A conserved numeric result alone need not justify its captured source. *)
Definition rc_facts_def[simp]:
  rc_facts (RVar i) = [] /\ rc_facts (RLit n) = [] /\
  rc_facts (RKnown r q p) = [(r,q,p)] /\
  rc_facts (RAdd a b) = rc_facts a ++ rc_facts b /\
  rc_facts (RLet a b) = rc_facts a ++ rc_facts b /\
  rc_facts (RSeal r q p) = rc_facts r ++ rc_facts q ++ rc_facts p
End

Definition rc_supported_def:
  rc_supported store t <=> !r q p. MEM (r,q,p) (rc_facts t) ==> store r q p
End

Theorem rc_facts_required:
  !G t A. rc_has J G t A ==> rc_supported J t
Proof
  ho_match_mp_tac rc_has_ind >> simp[rc_supported_def,MEM_APPEND] >> metis_tac[]
QED

Theorem rc_retype_with_facts:
  !G t A. rc_has J G t A ==> !store. rc_supported store t ==> rc_has store G t A
Proof
  ho_match_mp_tac rc_has_ind >> simp[rc_supported_def,MEM_APPEND] >>
  rpt strip_tac >> metis_tac[rc_has_rules]
QED

Theorem rc_retype_at_cut:
  rc_has J G t A ==> (rc_has store G t A <=> rc_supported store t)
Proof metis_tac[rc_retype_with_facts,rc_facts_required]
QED

Theorem rc_facts_ren[simp]:
  !t f. rc_facts (rc_ren f t) = rc_facts t
Proof Induct >> simp[]
QED

Theorem rc_lift_origin[local]:
  MEM fact (rc_facts (rc_lift s i)) ==> ?j. MEM fact (rc_facts (s j))
Proof Cases_on `i` >> simp[] >> metis_tac[]
QED

Theorem rc_sub_origin:
  !t s fact. MEM fact (rc_facts (rc_sub s t)) ==>
    MEM fact (rc_facts t) \/ ?i. MEM fact (rc_facts (s i))
Proof Induct >> simp[MEM_APPEND] >> metis_tac[rc_lift_origin]
QED

Theorem rc_open_origin[local]:
  MEM fact (rc_facts (rc_one a i)) ==> MEM fact (rc_facts a)
Proof Cases_on `i` >> simp[rc_one_def]
QED

Theorem rc_step_fact_origin:
  !t u. rc_step t u ==> !fact. MEM fact (rc_facts u) ==> MEM fact (rc_facts t)
Proof
  ho_match_mp_tac rc_step_ind >> simp[MEM_APPEND] >>
  metis_tac[rc_sub_origin,rc_open_origin]
QED

Theorem rc_steps_fact_origin:
  !t u. RTC rc_step t u ==> !fact. MEM fact (rc_facts u) ==> MEM fact (rc_facts t)
Proof ho_match_mp_tac RTC_INDUCT >> metis_tac[rc_step_fact_origin]
QED

Theorem rc_result_fact_origin:
  MEM fact (rc_facts (rc_normalize t)) ==> MEM fact (rc_facts t)
Proof metis_tac[rc_steps_fact_origin,rc_normalize_total]
QED

Theorem rc_revoked_discarded_premise:
  let src = RLet (RKnown 10 13 23) (RLit 7) in
    rc_has (\r q p. r = 10 /\ q = 13 /\ p = 23) [] src RNat /\
    ~rc_has (\r q p. F) [] src RNat /\
    rc_normalize src = RLit 7 /\ rc_has (\r q p. F) [] (rc_normalize src) RNat
Proof
  `rc_normalize (RLet (RKnown 10 13 23) (RLit 7)) = RLit 7` by EVAL_TAC >>
  simp[LET_THM] >> conj_tac
  >- (CONV_TAC (REWR_CONV rc_has_cases) >> simp[] >>
      qexistsl_tac [`RGround (RLit 10) (RLit 13)`,`RNat`] >>
      simp[rc_has_rules])
  >> conj_tac >- (strip_tac >> drule rc_facts_required >> simp[rc_supported_def]) >>
  simp[rc_has_rules]
QED

val _ = List.app (fn (name,th) => if null (hyp th) then () else raise Fail name)
  (DB.thms "residentReduction");
