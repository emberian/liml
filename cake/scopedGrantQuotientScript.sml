Theory scopedGrantQuotient
Ancestors scopedGrantPolicy scopedGrantBisim scopedOperationExecution scopedOperationProgram
          residentSource residentExpr numpair option list pair arithmetic

(* A grant class is sufficient for one policy when the class and the private
   state's class determine refusal or the next state class. An independently
   authored policy may choose a different state classification. The receiver
   must establish its invariant at the cut where a replacement takes over. *)
Definition scq_models_def:
  scq_models p classify encode admissible dtab <=>
    !s g. admissible s ==>
      OPTION_MAP encode (scp_step p g s) = dtab (encode s) (classify g) /\
      (!u. scp_step p g s = SOME u ==> admissible u)
End
Definition scq_basis_def:
  scq_basis classify representative alphabet <=>
    (!g:scp_grant. MEM (classify g) alphabet) /\
    (!a. MEM a alphabet ==> classify (representative a) = a)
End

Definition scq_equivalent_def:
  scq_equivalent p s q t <=>
    !grants. IS_SOME (scp_walk p s grants) <=> IS_SOME (scp_walk q t grants)
End
Theorem scq_replace_after_prefix:
  scp_walk p s prefix = SOME current ==>
  ((!suffix. IS_SOME (scp_walk p s (prefix ++ suffix)) <=>
             IS_SOME (scp_walk q replacement suffix)) <=>
   scq_equivalent p current q replacement)
Proof simp[scp_walk_append,scq_equivalent_def]
QED

Theorem scq_run:
  scq_models p classify encode admissible dtab ==>
  !gs s. admissible s ==>
    OPTION_MAP encode (scp_walk p s gs) = sgb_run dtab (encode s) (MAP classify gs)
Proof
  strip_tac >> Induct >> simp[scp_walk_def,sgb_run_def] >> rpt strip_tac >>
  fs[scq_models_def] >>
  qpat_x_assum `!s g. _` (qspecl_then [`s`,`h`] mp_tac) >>
  Cases_on `scp_step p h s` >> simp[] >> strip_tac >>
  qpat_x_assum `SOME _ = _` (fn th => simp[GSYM th])
QED
Triviality scq_success:
  scq_models p c encode admissible dtab /\ admissible s ==>
    (IS_SOME (scp_walk p s gs) <=> IS_SOME (sgb_run dtab (encode s) (MAP c gs)))
Proof strip_tac >> drule scq_run >> disch_then (qspecl_then [`gs`,`s`] mp_tac) >>
  Cases_on `scp_walk p s gs` >> simp[] >> metis_tac[IS_SOME_DEF]
QED
Triviality scq_lift:
  scq_basis c rep alphabet ==>
  (!gs. EVERY (λa. MEM a alphabet) (MAP c gs)) /\
  (!w. EVERY (λa. MEM a alphabet) w ==> MAP c (MAP rep w) = w)
Proof
  simp[scq_basis_def] >> strip_tac >> conj_tac >> Induct >>
  simp[] >> metis_tac[]
QED
Theorem scq_agreement:
  scq_models p c f adm l /\ scq_models q c k ok r /\ adm s /\ ok t /\
  scq_basis c rep alphabet ==>
  (scq_equivalent p s q t <=> sgb_agree alphabet l (f s) r (k t))
Proof
  strip_tac >> drule scq_lift >> strip_tac >>
  simp[scq_equivalent_def,sgb_agree_def,sgb_diff_def] >>
  eq_tac >> rpt strip_tac
  >- (first_x_assum (qspec_then `MAP rep w` mp_tac) >>
      metis_tac[scq_success]) >>
  metis_tac[scq_success]
QED
Theorem scq_replacement_certificate:
  scq_models p c f adm l /\ scq_models q c k ok r /\ adm s /\ ok t /\
  scq_basis c rep alphabet /\ sgb_valid alphabet ls l /\ sgb_valid alphabet rs r /\
  MEM (f s) ls /\ MEM (k t) rs ==>
  (scq_equivalent p s q t <=>
   ?rows. sgb_compare alphabet ls l (f s) rs r (k t) = SOME (INL rows) /\
          sgb_certificate alphabet l r rows /\ MEM (f s,k t) rows)
Proof
  strip_tac >> irule EQ_TRANS >> qexists_tac `sgb_agree alphabet l (f s) r (k t)` >>
  conj_tac >- (irule scq_agreement >> qexistsl_tac [`adm`,`c`,`ok`,`rep`] >> simp[]) >>
  irule sgb_equal >> simp[]
QED

(* A peer may supply its own smaller relation. Checking those rows needs no
   enumeration of either private state space. The receiver retains the two
   obligations relating the supplied quotient transitions to actual source. *)
Theorem scq_verify_disclosed_rows:
  scq_models p c (f:num->num) adm l /\ scq_models q c (k:num->num) ok r /\ adm s /\ ok t /\
  (!g. MEM (c g) alphabet) /\ sgb_certificate alphabet l r rows /\ MEM (f s,k t) rows ==>
  scq_equivalent p s q t
Proof
  strip_tac >> simp[scq_equivalent_def] >> gen_tac >>
  `EVERY (λa. MEM a alphabet) (MAP c grants)` by simp[EVERY_MAP,EVERY_MEM] >>
  drule sgb_sound >> disch_then (qspecl_then [`MAP c grants`,`f s`,`k t`] mp_tac) >>
  simp[sgb_diff_def] >> metis_tac[scq_success]
QED

(* A shortest finite-class separator becomes a shortest concrete sequence
   of grants by choosing one representative of each class. Every concrete
   sequence maps back length-for-length, including unlisted grant contents. *)
Theorem scq_concrete_separator:
  scq_models p c f adm l /\ scq_models q c k ok r /\ adm s /\ ok t /\
  scq_basis c rep alphabet /\ sgb_valid alphabet ls l /\ sgb_valid alphabet rs r /\
  MEM (f s) ls /\ MEM (k t) rs /\ ~scq_equivalent p s q t ==>
  ?w. sgb_compare alphabet ls l (f s) rs r (k t) = SOME (INR w) /\
      LENGTH w <= LENGTH ls * LENGTH rs /\
      IS_SOME (scp_walk p s (MAP rep w)) <> IS_SOME (scp_walk q t (MAP rep w)) /\
      !gs. LENGTH gs < LENGTH w ==>
           (IS_SOME (scp_walk p s gs) <=> IS_SOME (scp_walk q t gs))
Proof
  strip_tac >>
  `(scq_equivalent p s q t <=> sgb_agree alphabet l (f s) r (k t))` by
    (irule scq_agreement >> qexistsl_tac [`adm`,`c`,`ok`,`rep`] >> simp[]) >>
  `~sgb_agree alphabet l (f s) r (k t)` by metis_tac[] >>
  drule_all sgb_separates >> strip_tac >> qexists_tac `w` >> simp[] >>
  drule scq_lift >> strip_tac >> fs[sgb_diff_def] >>
  metis_tac[scq_success,LENGTH_MAP]
QED

(* A settling receiver publishes its initial state, the before/after states
   of each successful move, and its final state. Given the same grants, the
   other ten lexical cells are the same on both sides. *)
Definition scq_public_def:
  scq_public p s q t <=>
    s = t /\ !grants cuts final.
      scp_path p s grants cuts final <=> scp_path q t grants cuts final
End
Theorem scq_public_decisions:
  scq_public p s q t ==> scq_equivalent p s q t
Proof simp[scq_public_def,scq_equivalent_def,IS_SOME_EXISTS,scp_granted_trace]
QED
Triviality scq_single:
  scp_path p s [g] [u] u <=> scp_step p g s = SOME u
Proof simp[scp_path_def,GSYM scp_step_exact]
QED
Theorem scq_public_cut:
  scq_public p s q t /\ scp_step p g s = SOME u ==>
    scp_step q g t = SOME u /\ scq_public p u q u
Proof
  strip_tac >> fs[scq_public_def] >> gvs[] >>
  `scp_step q g s = SOME u` by metis_tac[scq_single] >>
  simp[] >> rpt gen_tac >>
  qpat_x_assum `!gs cs f. _` (qspecl_then [`g::grants`,`u::cuts`,`final`] mp_tac) >>
  simp[scp_path_def,GSYM scp_step_exact]
QED

(* These policies both authorize an arbitrary number of non-call grants.
   Call (action 3) consumes their one available right. They use different
   source control flow and write different private states on the first call. *)
Definition scq_left_def:
  scq_left = SOReturn (SOPair SOBool SONat) (SOExpr 0
      [SOIf (SOEq (SOCell 0) (SOLit 3)) (SOEq (SOCell 10) (SOLit 0)) (SOLit 1);
       SOIf (SOEq (SOCell 0) (SOLit 3)) (SOLit 1) (SOCell 10)])
End
Definition scq_right_def:
  scq_right = SOBranch (SOExpr 0 [SOEq (SOLit 3) (SOCell 0)])
    (SOReturn (SOPair SOBool SONat) (SOExpr 0 [SOEq (SOLit 0) (SOCell 10); SOLit 2]))
    (SOReturn (SOPair SOBool SONat) (SOExpr 0 [SOLit 1;SOCell 10]))
End
Theorem scq_authored_decisions:
  scp_answer scq_left g s (g.scp_action <> 3 \/ s = 0) (if g.scp_action = 3 then 1 else s) /\
  scp_answer scq_right g s (g.scp_action <> 3 \/ s = 0) (if g.scp_action = 3 then 2 else s)
Proof
  Cases_on `g.scp_action = 3` >> Cases_on `s = 0` >>
  simp[scp_answer_def,scq_left_def,scq_right_def,so_run_def,so_run_with_def,so_read_def,
       scp_inputs_def,so_terms_def,so_lower_def,interpret_def,read_field_def,
       safe_index_def,so_env_def,so_cell_def,so_one_def,so_take_def] >> gvs[]
QED
Theorem scq_authored_steps:
  scp_step scq_left g s =
    (if g.scp_action = 3 then if s = 0 then SOME 1 else NONE else SOME s) /\
  scp_step scq_right g s =
    (if g.scp_action = 3 then if s = 0 then SOME 2 else NONE else SOME s)
Proof
  mp_tac (Q.INST [`s` |-> `s`,`g` |-> `g`] scq_authored_decisions) >>
  Cases_on `g.scp_action = 3` >> Cases_on `s = 0` >> simp[] >>
  metis_tac[scp_step_exact,scp_refusal]
QED
Theorem scq_distinct_settlements:
  g.scp_action = 3 ==>
    scp_path scq_left 0 [g] [1] 1 /\ scp_path scq_right 0 [g] [2] 2 /\
    ~scq_public scq_left 0 scq_right 0
Proof
  strip_tac >> simp[scp_path_def,GSYM scp_step_exact,scq_authored_steps,scq_public_def] >>
  qexistsl_tac [`[g]`,`[1]`,`1`] >>
  simp[scp_path_def,GSYM scp_step_exact,scq_authored_steps]
QED
Definition scq_class_def:
  scq_class g = if g.scp_action = 3 then 1n else 0
End
Definition scq_rep_def:
  scq_rep seed a = seed with scp_action := if a = 1n then 3 else 0
End
Definition scq_lcode_def:
  scq_lcode s = if s = 0n then 0n else 1
End
Definition scq_rcode_def:
  scq_rcode s = if s = 0n then 9n else 4
End
Definition scq_ltable_def:
  scq_ltable x a = if a = 0n then SOME x else if x = 0n then SOME 1 else NONE
End
Definition scq_rtable_def:
  scq_rtable x a = if a = 0n then SOME x else if x = 9n then SOME 4 else NONE
End
Theorem scq_authored_models:
  scq_basis scq_class (scq_rep seed) [0;1] /\
  scq_models scq_left scq_class scq_lcode (λs. T) scq_ltable /\
  scq_models scq_right scq_class scq_rcode (λs. T) scq_rtable
Proof
  simp[scq_basis_def,scq_models_def,scq_authored_steps,scq_class_def,scq_rep_def,
       scq_lcode_def,scq_rcode_def,scq_ltable_def,scq_rtable_def] >>
  rpt strip_tac >> gvs[] >> rpt (IF_CASES_TAC >> gvs[]) >>
  gvs[scq_lcode_def,scq_rcode_def]
QED
Theorem scq_authored_certificate:
  sgb_compare [0;1] [0;1] scq_ltable 0 [9;4] scq_rtable 9 =
    SOME (INL [(0,9);(1,4)])
Proof EVAL_TAC
QED
Theorem scq_hidden_disclosure:
  scq_equivalent scq_left 0 scq_right 0 /\ ~scq_public scq_left 0 scq_right 0
Proof
  conj_tac
  >- (irule (Q.ISPEC `[0n;1]` (Q.GEN `alphabet` scq_verify_disclosed_rows)) >>
      qexistsl_tac [`λs. T`,`scq_class`,`scq_lcode`,`scq_rcode`,`scq_ltable`,
                    `λs. T`,`scq_rtable`,`[(0n,9n);(1,4)]`] >>
      simp[scq_authored_models,scq_lcode_def,scq_rcode_def] >> conj_tac
      >- (gen_tac >> Cases_on `g.scp_action = 3` >> simp[scq_class_def]) >> EVAL_TAC) >>
  mp_tac (Q.INST [`g` |-> `scq_rep ARB 1`] scq_distinct_settlements) >> simp[scq_rep_def]
QED
