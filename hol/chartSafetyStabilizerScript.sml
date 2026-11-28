Theory chartSafetyStabilizer
Ancestors relation pred_set pair option

(* Each occurrence of a named generator carries a total bijection between
   the two indicated fibers. Different generators may have the same ends.
   States and fiber values may have different HOL types. *)
Definition css_chart_def:
  css_chart named fibers carry <=>
    !k s t. named k s t ==> BIJ (carry k s t) (fibers s) (fibers t)
End

Definition css_base_def:
  css_base named s t <=> ?k. named k s t
End

Definition css_edge_def:
  css_edge named fibers carry (s,x) (t,y) <=>
    x IN fibers s /\ y IN fibers t /\
    ?k. named k s t /\ y = carry k s t x
End

Definition css_walk_def:
  css_walk edge u v <=> RTC (λa b. edge a b \/ edge b a) u v
End

Theorem css_closed:
  (!u v. edge u v ==> (P u <=> P v)) ==>
  !u v. css_walk edge u v ==> (P u <=> P v)
Proof strip_tac >> simp[css_walk_def] >> ho_match_mp_tac RTC_INDUCT >> metis_tac[]
QED

Theorem css_map:
  (!u v. edge u v ==> B (f u) (f v)) ==>
  !u v. css_walk edge u v ==> css_walk B (f u) (f v)
Proof
  strip_tac >> simp[css_walk_def] >> ho_match_mp_tac RTC_INDUCT >>
  simp[] >> rpt gen_tac >> strip_tac >>
  irule (CONJUNCT2 (SPEC_ALL RTC_RULES)) >> qexists_tac `f u'` >> simp[] >> metis_tac[]
QED

Triviality css_touch:
  edge u v ==> (css_walk edge root u <=> css_walk edge root v)
Proof
  simp[css_walk_def] >> rpt strip_tac >> eq_tac >> strip_tac >>
  irule (CONJUNCT2 (SPEC_ALL RTC_RULES_RIGHT1))
  >- (qexists_tac `u` >> simp[])
  >> qexists_tac `v` >> simp[]
QED

Definition css_component_def:
  css_component named fibers carry s x t y <=>
    css_walk (css_edge named fibers carry) (s,x) (t,y)
End

Definition css_fixed_def:
  css_fixed named fibers carry s x <=>
    !y. css_component named fibers carry s x s y ==> y = x
End

Theorem css_component_projection:
  css_component named fibers carry s x t y ==> css_walk (css_base named) s t
Proof
  `!u v. css_edge named fibers carry u v ==> css_base named (FST u) (FST v)`
    by (simp[FORALL_PROD,css_edge_def,css_base_def] >> metis_tac[]) >>
  drule css_map >> simp[css_component_def,FORALL_PROD] >> metis_tac[]
QED

Theorem css_component_typed:
  x IN fibers s /\ css_component named fibers carry s x t y ==> y IN fibers t
Proof
  qspecl_then [`css_edge named fibers carry`, `λw. SND w IN fibers (FST w)`] mp_tac
            (Q.GENL [`edge`,`P`] css_closed) >>
  simp[FORALL_PROD,css_edge_def,css_component_def] >> metis_tac[]
QED

(* A whole named edge induces a bijection between the parts of its two
   fibers that are reachable from a particular starting point. Surjectivity
   at the target uses a reverse traversal of this same named edge. *)
Theorem css_component_bij:
  css_chart named fibers carry /\ x IN fibers s /\ named k u v ==>
    BIJ (carry k u v) (css_component named fibers carry s x u)
                      (css_component named fibers carry s x v)
Proof
  rw[css_chart_def] >>
  `BIJ (carry k u v) (fibers u) (fibers v)` by metis_tac[] >>
  fs[BIJ_DEF,INJ_DEF,SURJ_DEF] >>
  `!a. a IN fibers u ==>
      (css_component named fibers carry s x u a <=>
       css_component named fibers carry s x v (carry k u v a))` by
    (rpt strip_tac >> simp[css_component_def] >> irule css_touch >>
     simp[css_edge_def] >> metis_tac[]) >>
  simp[BIJ_DEF,INJ_DEF,SURJ_DEF,IN_DEF] >>
  metis_tac[css_component_typed,IN_DEF]
QED

Triviality css_bij_single:
  BIJ f A B ==> ((?!x. x IN A) <=> ?!y. y IN B)
Proof simp[BIJ_DEF,INJ_DEF,SURJ_DEF,EXISTS_UNIQUE_THM] >> metis_tac[]
QED

Triviality css_bij_single_fun = SIMP_RULE (srw_ss()) [IN_DEF] css_bij_single

Theorem css_unique_fibers:
  css_chart named fibers carry /\ x IN fibers s /\ css_fixed named fibers carry s x ==>
    !t. css_walk (css_base named) s t ==> ?!y. css_component named fibers carry s x t y
Proof
  strip_tac >>
  `!u v. css_base named u v ==>
    ((?!a. css_component named fibers carry s x u a) <=>
     (?!b. css_component named fibers carry s x v b))` by
   (rpt gen_tac >> simp[css_base_def] >> strip_tac >>
    irule css_bij_single_fun >> qexists_tac `carry k u v` >> metis_tac[css_component_bij]) >>
  qspecl_then [`css_base named`,`λt. ?!a. css_component named fibers carry s x t a`] mp_tac
    (Q.GENL [`edge`,`P`] css_closed) >> simp[] >>
  `?!a. css_component named fibers carry s x s a` by
    (simp[EXISTS_UNIQUE_THM] >> conj_tac >-
        (qexists_tac `x` >> simp[css_component_def,css_walk_def]) >>
     metis_tac[css_fixed_def]) >>
  metis_tac[]
QED

(* NONE off-orbit makes uniqueness a literal equality of functions. On
   each edge the section chooses the corresponding points in both directions. *)
Definition css_parallel_def:
  css_parallel named fibers carry root sec <=>
    (!t. if css_walk (css_base named) root t then ?y. sec t = SOME y /\ y IN fibers t
         else sec t = NONE) /\
    (!s x t y. css_edge named fibers carry (s,x) (t,y) ==>
       (sec s = SOME x <=> sec t = SOME y))
End

Theorem css_parallel_path:
  css_parallel named fibers carry root sec /\ sec root = SOME x ==>
    !t y. css_component named fibers carry root x t y ==> sec t = SOME y
Proof
  simp[css_parallel_def] >> strip_tac >>
  qspecl_then [`css_edge named fibers carry`, `λu. sec (FST u) = SOME (SND u)`] mp_tac
            (Q.GENL [`edge`,`P`] css_closed) >>
  simp[FORALL_PROD,css_component_def] >> metis_tac[]
QED

Definition css_pick_def:
  css_pick C t = if ?y. C t y then SOME (@y. C t y) else NONE
End

Triviality css_pick_unique:
  (?!y. C t y) ==> (css_pick C t = SOME v <=> C t v)
Proof simp[css_pick_def,EXISTS_UNIQUE_THM] >> strip_tac >> metis_tac[SELECT_AX]
QED

Theorem css_parallel_exists:
  css_chart named fibers carry /\ x IN fibers s /\ css_fixed named fibers carry s x ==>
    ?sec. css_parallel named fibers carry s sec /\ sec s = SOME x
Proof
  strip_tac >> qabbrev_tac `C = css_component named fibers carry s x` >>
  `!t y. css_pick C t = SOME y <=> C t y` by
    (rpt gen_tac >> Cases_on `css_walk (css_base named) s t`
     >- (irule css_pick_unique >> unabbrev_all_tac >> metis_tac[css_unique_fibers]) >>
     `!z. ~C t z` by metis_tac[css_component_projection] >> simp[css_pick_def]) >>
  qexists_tac `css_pick C` >> simp[css_parallel_def] >>
  conj_tac
  >- (conj_tac
      >- (gen_tac >> rw[] >- metis_tac[css_unique_fibers,EXISTS_UNIQUE_THM,css_component_typed] >>
          Cases_on `css_pick C t` >> simp[] >> metis_tac[css_component_projection]) >>
      rpt strip_tac >> unabbrev_all_tac >> metis_tac[css_component_def,css_touch]) >>
  unabbrev_all_tac >> simp[css_component_def,css_walk_def]
QED

Triviality css_parallel_equal:
  css_chart named fibers carry /\ x IN fibers s /\ css_fixed named fibers carry s x /\
  css_parallel named fibers carry s sec /\ sec s = SOME x /\
  css_parallel named fibers carry s other /\ other s = SOME x ==> sec = other
Proof
  strip_tac >> simp[FUN_EQ_THM] >> qx_gen_tac `t` >>
  Cases_on `css_walk (css_base named) s t`
  >- (`?!y. css_component named fibers carry s x t y` by metis_tac[css_unique_fibers] >>
      pop_assum (strip_assume_tac o REWRITE_RULE[EXISTS_UNIQUE_THM]) >>
      metis_tac[css_parallel_path]) >>
  qpat_x_assum `css_parallel _ _ _ _ sec` (strip_assume_tac o REWRITE_RULE[css_parallel_def]) >>
  qpat_x_assum `css_parallel _ _ _ _ other` (strip_assume_tac o REWRITE_RULE[css_parallel_def]) >>
  qpat_x_assum `!t. if _ then _ else sec t = NONE` (qspec_then `t` mp_tac) >>
  qpat_x_assum `!t. if _ then _ else other t = NONE` (qspec_then `t` mp_tac) >> simp[]
QED

Theorem css_stabilizer_section:
  css_chart named fibers carry /\ x IN fibers s ==>
   (css_fixed named fibers carry s x <=>
    ?!sec. css_parallel named fibers carry s sec /\ sec s = SOME x)
Proof
  strip_tac >> eq_tac
  >- (strip_tac >> simp[EXISTS_UNIQUE_THM] >> metis_tac[css_parallel_exists,css_parallel_equal]) >>
  simp[EXISTS_UNIQUE_THM,css_fixed_def] >> metis_tac[css_parallel_path,SOME_11]
QED
