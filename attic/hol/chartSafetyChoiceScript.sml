Theory chartSafetyChoice
Ancestors chartSafetyGame chartSafetyArena chartSafetyFixpoint chartSafetyOrbit
  chartSafetySection relation list rich_list pair option arithmetic

Theorem cgc_walk_sym:
  !s t. RTC (cso_step edges) s t ==> RTC (cso_step edges) t s
Proof
  ho_match_mp_tac RTC_INDUCT >> simp[] >>
  metis_tac[cso_step_def,RTC_RULES_RIGHT1]
QED

Theorem cgc_walk_edge:
  MEM (s,t) edges ==> (RTC (cso_step edges) r s <=> RTC (cso_step edges) r t)
Proof metis_tac[cso_step_def,RTC_RULES_RIGHT1]
QED

Triviality cgc_root_as_first:
  s < LENGTH states ==> cg_root states charts s =
    cgs_root (LENGTH states) (λi j. MEM j (cso_orbit (cg_states charts) i)) s
Proof
  simp[cg_root_def,cgs_root_def] >> strip_tac >>
  Cases_on `FIND (λt. MEM t (cso_orbit (cg_states charts) s)) (COUNT_LIST (LENGTH states))`
  >- (gvs[cgs_find_none,MEM_COUNT_LIST,cso_reachable] >> metis_tac[RTC_REFL]) >>
  simp[]
QED

Theorem cgc_root_path:
  s < LENGTH states ==>
    cg_root states charts s < LENGTH states /\
    RTC (cso_step (cg_states charts)) (cg_root states charts s) s
Proof
  strip_tac >>
  mp_tac (Q.INST [`reaches` |-> `λi j. MEM j (cso_orbit (cg_states charts) i)`,
                  `n` |-> `LENGTH states`] cgs_root_member) >>
  simp[cgc_root_as_first,cso_reachable] >> metis_tac[cgc_walk_sym]
QED

Theorem cgc_root_same:
  s < LENGTH states /\ t < LENGTH states /\ RTC (cso_step (cg_states charts)) s t ==>
    cg_root states charts s = cg_root states charts t
Proof
  strip_tac >> simp[cgc_root_as_first] >> irule cgs_root_common >>
  simp[cso_reachable] >> metis_tac[cgc_walk_sym,RTC_TRANS]
QED

Theorem cgc_lift_exact:
  s < LENGTH states /\
  (?!a. a < LENGTH (cg_moves (EL s states)) /\
       RTC (cso_step (cg_edges states charts)) (r * cg_width states + b)
           (s * cg_width states + a)) ==>
  (cg_lift states charts r b s = SOME a <=>
   a < LENGTH (cg_moves (EL s states)) /\
       RTC (cso_step (cg_edges states charts)) (r * cg_width states + b)
           (s * cg_width states + a))
Proof
  strip_tac >> simp[cg_lift_def,cg_nth_el,cso_reachable] >>
  mp_tac (Q.INST [`n` |-> `LENGTH (cg_moves (EL s states))`,
                  `p` |-> `λk. RTC (cso_step (cg_edges states charts))
                     (r * cg_width states+b) (s * cg_width states+k)`] cgs_find_unique) >>
  fs[]
QED

(* The generic section operator and the packet implementation perform
   exactly the same root choice and lift on the advertised region. *)
Theorem cgc_choose_lookup:
  MEM s region ==>
  cg_choose states charts region s =
    cgs_lookup
      (λi. LENGTH (cg_moves (cg_nth (CGNode 0 F []) states i)))
      (λr b i a. MEM (i * cg_width states + a)
          (cso_orbit (cg_edges states charts) (r * cg_width states + b)))
      (cg_root states charts)
      (λr. OPTION_MAP FST (cs_pick (cg_reduce states charts) region r)) s
Proof
  strip_tac >>
  Cases_on `cs_pick (cg_reduce states charts) region (cg_root states charts s)` >>
  simp[cg_choose_def,cg_choose_in_def,cgs_lookup_def,UNCURRY] >>
  PairCases_on `x` >> simp[cg_lift_def]
QED
