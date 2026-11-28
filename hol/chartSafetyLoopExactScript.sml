Theory chartSafetyLoopExact
Ancestors chartSafetyLoopReceipt chartSafetyGenerators chartSafetyArena chartSafetyChartStabilizer
          chartSafetyStabilizer chartSafetyOrbit chartSafetyGame chartSafetyPolicyBound relation list pair pred_set

Triviality cgl_word_rtc:
  (!w x y. cgl_walk charts w x y ==> RTC (λu v. ?l. cgl_hop charts l u v) x y) /\
  (!x y. RTC (λu v. ?l. cgl_hop charts l u v) x y ==> ?w. cgl_walk charts w x y)
Proof
  conj_tac
  >- (Induct >> simp[cgl_walk_def] >> rpt strip_tac >>
      irule (CONJUNCT2 (SPEC_ALL RTC_RULES)) >>
      rename1 `cgl_hop charts h x mid` >> qexists_tac `mid` >> simp[] >> metis_tac[]) >>
  ho_match_mp_tac RTC_INDUCT >> rw[]
  >- (qexists_tac `[]` >> simp[cgl_walk_def]) >>
  qexists_tac `l::w` >> simp[cgl_walk_def] >> metis_tac[]
QED

Triviality cgl_forward_member:
  (?i. cgl_hop charts (T,i) (s,a) (t,b)) <=>
  ?gen. MEM gen charts /\ cg_lifts gen s a t b
Proof simp[cgl_hop_def] >> metis_tac[MEM_EL]
QED

Triviality cgl_row_arity:
  cg_wellformed states charts /\ MEM gen charts /\ MEM (CGEdge s t p) gen ==>
  LENGTH p = LENGTH (cg_moves (EL s states))
Proof metis_tac[cg_row_permutation]
QED

Triviality cgl_positive_hop:
  cg_wellformed states charts ==>
  (css_edge (cgs_named charts) (cgs_fiber states) cgs_carry (s,a) (t,b) <=>
      ?i. cgl_hop charts (T,i) (s,a) (t,b))
Proof
  strip_tac >> simp[cgl_forward_member,cg_lifts_def,
       SIMP_RULE (srw_ss()) [IN_DEF] css_edge_def,cgs_named_def,cgs_fiber_def,cgs_carry_def] >> eq_tac
  >- (rpt strip_tac >> qexists_tac `gen` >> conj_tac >- asm_rewrite_tac[] >> qexists_tac `k` >> metis_tac[cgl_row_arity]) >>
  rpt strip_tac >> drule_all cg_row_bounds >> drule_all cg_row_permutation >>
  rpt strip_tac >> gvs[] >> metis_tac[]
QED

Triviality cgl_signed_hops:
  cg_wellformed states charts ==>
  (λu v. ?l. cgl_hop charts l u v) =
   (λu v. css_edge (cgs_named charts) (cgs_fiber states) cgs_carry u v \/
          css_edge (cgs_named charts) (cgs_fiber states) cgs_carry v u)
Proof
  strip_tac >> simp[FUN_EQ_THM,FORALL_PROD,EXISTS_PROD,cgl_positive_hop] >>
  rpt gen_tac >> eq_tac >> rpt strip_tac
  >> TRY (rename1 `cgl_hop charts (dir,i) _ _` >> Cases_on `dir`)
  >> fs[cgl_hop_def] >> metis_tac[]
QED

Theorem cgl_component_replay:
  cg_wellformed states charts ==>
  (css_component (cgs_named charts) (cgs_fiber states) cgs_carry s a t b <=>
     ?word. cgl_replay charts word (s,a) = SOME (t,b))
Proof
  strip_tac >> drule cgl_replay_exact >> disch_then (fn th =>
    simp[th,css_component_def,css_walk_def,GSYM cgl_signed_hops]) >>
  metis_tac[cgl_word_rtc]
QED

(* Exactly the names removed by the reducer's holonomy test admit a signed
   generator word which returns to the same state with a different name. *)
Theorem cgl_unstable_iff_displacing_receipt:
  cg_wellformed states charts /\ cgs_fiber states s a ==>
  (~cg_stable states charts s a <=>
   ?word b. cgl_replay charts word (s,a) = SOME (s,b) /\ b <> a)
Proof
  strip_tac >>
  `cg_stable states charts s a <=>
    css_fixed (cgs_named charts) (cgs_fiber states) cgs_carry s a`
    by metis_tac[cg_stable_def,cgs_fixed_coherent,cgs_fixed] >>
  asm_rewrite_tac[] >> simp[css_fixed_def,cgl_component_replay] >> metis_tac[]
QED

Theorem cgl_receipt_excludes_strategy:
  cg_wellformed states charts /\ cgs_fiber states s a /\
  cgl_replay charts word (s,a) = SOME (s,b) /\ b <> a ==>
  !region policy. cgb_parallel states charts region policy ==>
                  ~cgb_selected states region policy s a
Proof
  strip_tac >> `~cg_stable states charts s a` by metis_tac[cgl_unstable_iff_displacing_receipt] >>
  fs[cgs_fiber_def] >> metis_tac[cgb_selected_stable]
QED
