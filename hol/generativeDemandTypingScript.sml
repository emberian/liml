Theory generativeDemandTyping
Ancestors generativeDemand generativeFrame list pair option arithmetic

(* Static admission depends on the declaration of a ticket. All valid
   inhabitants of that declaration give the same admission decision. *)
Definition gd_agree_def:
  gd_agree env other <=>
    LENGTH env = LENGTH other /\
    (!k i a. gf_at env k = SOME (GFName i a) <=> gf_at other k = SOME (GFName i a)) /\
    (!p i a. (?w. gf_at env p = SOME (GFTicket i a w) /\ gd_warrant a w) <=>
             (?v. gf_at other p = SOME (GFTicket i a v) /\ gd_warrant a v))
End
Theorem gd_agree_refl[simp]:
  gd_agree env env
Proof simp[gd_agree_def]
QED
Theorem gd_agree_sym:
  gd_agree env other ==> gd_agree other env
Proof simp[gd_agree_def] >> metis_tac[]
QED
Theorem gd_agree_enter:
  gd_agree env other /\ gd_warrant a w /\ gd_warrant a v ==>
  gd_agree (gd_enter env i a w) (gd_enter other i a v)
Proof
  rw[gd_agree_def,gd_enter_def]
  >- (Cases_on `k` >> simp[gf_at_def]) >>
  Cases_on `p` >> simp[gf_at_def] >> metis_tac[]
QED
Theorem gd_agree_name:
  gd_agree env other ==>
  gd_agree (GFName i a::env) (GFName i a::other)
Proof
  rw[gd_agree_def] >- (Cases_on `k` >> simp[gf_at_def]) >>
  Cases_on `p` >> simp[gf_at_def]
QED
Theorem gd_agree_supply:
  gd_agree env other /\ gd_warrant a w /\ gd_warrant a v ==>
  gd_agree (gd_supply env a w) (gd_supply other a v)
Proof
  strip_tac >> `LENGTH env = LENGTH other` by fs[gd_agree_def] >>
  simp[gd_supply_def,GSYM gd_enter_def,gd_agree_enter,gd_agree_name]
QED
Theorem gd_agree_select:
  gd_agree env other /\ gd_select env k p = SOME (i,a,w) ==>
  ?v. gd_select other k p = SOME (i,a,v)
Proof simp[gd_agree_def,gd_select_exact] >> metis_tac[]
QED

Triviality gd_valid_select:
  gd_select env k p = SOME (i,a,w) ==> gd_warrant a w /\ gd_warrant a 0
Proof simp[gd_select_iff,gd_warrant_def] >> metis_tac[]
QED
Triviality gd_selection_exists:
  gd_agree env other /\ gd_select env k p = SOME (i,a,w) ==>
  ?v. gd_select other k p = SOME (i,a,v) /\ gd_warrant a v /\ gd_warrant a w /\ gd_warrant a 0
Proof metis_tac[gd_agree_select,gd_valid_select]
QED
Triviality gd_check_forms:
  (gd_check block parent env (GDDemand k p r) <=>
   block /\ ?i a w. gd_select env k p = SOME (i,a,w) /\ gd_check F env (gd_enter env i a 0) r) /\
  (gd_check block parent env (GDFinish k p) <=>
   ~block /\ ?i a w. gd_select env k p = SOME (i,a,w)) /\
  (gd_check block parent env (GDFollow k p t) <=>
   ~block /\ ?i a w. gd_select env k p = SOME (i,a,w) /\ gd_check T (gd_supply parent a w) (gd_supply parent a w) t) /\
  (gd_check block parent env (GDInspect k p y n) <=>
   ~block /\ (?i a w. gd_select env k p = SOME (i,a,w)) /\ gd_check F parent env y /\ gd_check F parent env n)
Proof
  Cases_on `gd_select env k p` >> simp[gd_check_def] >>
  PairCases_on `x` >> simp[]
QED
Theorem gd_check_transport:
  !tree block parent env parent' env'.
    gd_agree parent parent' /\ gd_agree env env' /\ gd_check block parent env tree ==>
    gd_check block parent' env' tree
Proof
  Induct >> simp[gd_check_forms] >> rpt strip_tac >>
  imp_res_tac gd_selection_exists >> gvs[] >>
  first_x_assum irule >> qpat_assum `gd_check _ _ _ _` (irule_at Any) >>
  simp[gd_agree_enter,gd_agree_supply] >> metis_tac[]
QED

(* The residual grammar carries exactly the lexical assumptions needed
   for its next move. Each admissible pending request accepts every
   independent reply in its dependent answer family. *)
Definition gd_admitted_def:
  gd_admitted (GDAsk c env i a old r) =
    (gd_warrant a old /\ gd_check F env (gd_enter env i a 0) r) /\
  gd_admitted (GDRead c parent env a w y n) =
    (gd_warrant a w /\ gd_check F parent env y /\ gd_check F parent env n) /\
  gd_admitted (GDDone c a w) = gd_warrant a w /\
  gd_admitted GDBad = F /\ gd_admitted GDRevoked = F
End
Theorem gd_issue_admitted:
  gd_check T env env t ==> gd_admitted (gd_issue c env t)
Proof
  Cases_on `t` >> simp[gd_check_def,gd_issue_def] >>
  BasicProvers.every_case_tac >> gvs[gd_admitted_def,gd_select_iff]
QED
Theorem gd_route_admitted:
  gd_check F parent env r ==> gd_admitted (gd_route c parent env r)
Proof
  Cases_on `r` >> simp[gd_check_def,gd_route_def] >>
  BasicProvers.every_case_tac >> gvs[gd_admitted_def,gd_select_iff,gd_issue_admitted]
QED
Theorem gd_start_admitted:
  gf_scope rows [] = SOME env /\ home <= 1 /\ EVERY gd_slot_ok env /\ gd_check T env env tree ==>
  gd_admitted (gd_start rows home tree)
Proof simp[gd_start_def,gd_issue_admitted]
QED
Theorem gd_delivery_progress:
  gd_admitted (GDAsk c env i a old ways) /\ gd_warrant a reply ==>
  gd_admitted (gd_step g (GDAsk c env i a old ways) (0,0,reply))
Proof
  simp[gd_admitted_def,gd_step_def] >> strip_tac >> irule gd_route_admitted >>
  irule gd_check_transport >> qpat_assum `gd_check _ _ _ _` (irule_at Any) >>
  simp[] >> irule gd_agree_enter >> gvs[gd_warrant_def]
QED
Theorem gd_installed_progress:
  gd_admitted (GDRead c parent env a w y n) /\ MEM (c,a,w) g ==>
  gd_admitted (gd_step g (GDRead c parent env a w y n) (1,0,0))
Proof rw[gd_admitted_def,gd_step_def] >> simp[gd_route_admitted]
QED
