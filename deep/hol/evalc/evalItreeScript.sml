(*
  Compiler correctness at the interaction-tree level for CakeML programs
  that use Eval.

  Upstream's itree_compile_correct (backend_itreeProofTheory) covers only
  eval_state = NONE, because its source tree itree_of is the small-step
  interaction tree, which has no Eval case.  Here the source tree is
  oracleItreeTheory.itree_of_sem, read off the functional big-step semantics
  and defined for every eval_state.

    itree_of_sem_agrees      where upstream has a tree, itree_of_sem is it
    tree_spec_IMP_prune      upstream's preservation argument, for any source
                             tree with the three-clause characterisation
    itree_compile_correct_eval

  The three-clause characterisation of itree_of_sem (itree_of_sem_spec_goal)
  is NOT proved here.  It is a hypothesis of every theorem below that needs
  it, written out as itree_of_sem_spec_goal applied to the state in question;
  evalFinalTheory discharges it with oracleSpecTheory.itree_of_sem_spec.
*)
Theory evalItree
Ancestors
  ffi semanticPrimitives evaluate semantics semanticsProps lprefix_lub
  itree itree_semantics itree_semanticsProps itree_semanticsEquiv
  alt_semantics primSemEnv targetProps target_itreeSem target_itreeProps
  target_itreeEquiv backendProof backend_itreeProof
  oracleContinuity oracleSemantics oracleItree
Libs
  preamble

(* ---------- glue: our list oracle is upstream's ---------- *)

Theorem lorc_eq:
  lorc = list_oracle
Proof
  simp[FUN_EQ_THM] >> gen_tac >> Cases >> simp[lorc_def, list_oracle_def] >>
  Cases_on `h` >> simp[lorc_def, list_oracle_def]
QED

Theorem lffi_eq:
  lffi = make_ffi
Proof
  rw[FUN_EQ_THM, lffi_def, make_ffi_def, lorc_eq,
     ffi_state_component_equality]
QED

Theorem list_oracle_apply[local] =
  SIMP_CONV (srw_ss()) [DefnBase.one_line_ify NONE list_oracle_def]
    ``list_oracle name l ws1 ws2``;

Theorem make_ffi_simps[local,simp]:
  (make_ffi l).oracle = list_oracle ∧
  (make_ffi l).io_events = [] ∧
  (make_ffi l).ffi_state = l
Proof
  rw[make_ffi_def]
QED

Theorem list_oracle_respects:
  ∀xs. EVERY P xs ∧ P (INL FFI_diverged) ⇒
       ffi_respects_convention P (list_oracle, xs)
Proof
  Induct >> rw[Once ffi_respects_convention_cases, list_oracle_apply] >>
  gvs[AllCaseEqs()]
QED

(* ---------- the nodes of itree_of_sem ---------- *)

(* the subtree of itree_of_sem reached by the replies rs *)
Overload sem_node = “λst env prog. cml_itree_unfold_err (sem_step st env prog)”

Theorem sem_node:
  sem_node st env prog rs =
    case probe st env prog rs of
    | Terminate Success _ => Ret Termination
    | Terminate Resource_limit_hit _ => Ret Error
    | Terminate (FFI_outcome (Final_event n conf ws out)) _ =>
        Vis (n,conf,ws)
          (λa. case a of
               | INL x => Ret (FinalFFI (n,conf,ws) x)
               | INR y =>
                   if LENGTH ws = LENGTH y then
                     sem_node st env prog (rs ++ [y])
                   else Ret (FinalFFI (n,conf,ws) FFI_failed))
    | Diverge _ => Div
    | Fail => Ret Error
Proof
  simp[Once cml_itree_unfold_err, sem_step_def] >>
  rpt (CASE_TAC >> simp[])
QED

Theorem sem_node_cases:
  sem_node st env prog rs = Ret Termination ∨
  sem_node st env prog rs = Ret Error ∨
  sem_node st env prog rs = Div ∨
  ∃n conf ws.
    sem_node st env prog rs =
      Vis (n,conf,ws)
        (λa. case a of
             | INL x => Ret (FinalFFI (n,conf,ws) x)
             | INR y =>
                 if LENGTH ws = LENGTH y then
                   sem_node st env prog (rs ++ [y])
                 else Ret (FinalFFI (n,conf,ws) FFI_failed))
Proof
  mp_tac sem_node >> rpt (CASE_TAC >> simp[])
QED

Theorem itree_of_sem_with_ffi[simp]:
  itree_of_sem (s with ffi := f) env prog = itree_of_sem s env prog
Proof
  simp[itree_of_sem_def] >> AP_THM_TAC >> AP_TERM_TAC >>
  simp[FUN_EQ_THM, sem_step_def, probe_def]
QED

Theorem ffi_invariant_itree_of_sem:
  ffi_invariant FinalFFI (itree_of_sem st env prog)
Proof
  rw[itree_of_sem_def] >>
  `∀t. (∃rs. t = sem_node st env prog rs) ⇒ ffi_invariant FinalFFI t`
    suffices_by rw[PULL_EXISTS] >>
  ho_match_mp_tac ffi_invariant_coind >> rw[] >>
  strip_assume_tac sem_node_cases >> simp[] >> metis_tac[]
QED

(* the source semantics never reports Resource_limit_hit *)
Theorem semantics_prog_not_Resource_limit_hit:
  ¬semantics_prog st env prog (Terminate Resource_limit_hit io)
Proof
  rw[semantics_prog_def] >>
  Cases_on `evaluate_prog_with_clock st env k prog` >> simp[] >>
  every_case_tac >> simp[]
QED

(* ---------- E4: itree_of_sem is upstream's tree when there is no Eval ---------- *)

Theorem itree_of_with_ffi[local]:
  itree_of (st with ffi := f) env prog = itree_of st env prog
Proof
  simp[itree_of_def, dstate_of_def]
QED

(* upstream's characterisation of itree_of, at a list oracle *)
Theorem itree_of_spec[local] =
  itree_semantics |> Q.GEN `st`
  |> Q.ISPEC `(st:'a semanticPrimitives$state) with ffi := make_ffi xs`
  |> SRULE [itree_of_with_ffi];

(* t2 is the subtree of t reached by the replies rs, which produce the
   events pre: said through trace_prefix, the only way upstream's
   characterisation looks at a tree *)
Definition on_path_def:
  on_path t rs pre t2 ⇔
    ∀n xs.
      trace_prefix (LENGTH rs + n) (list_oracle, MAP INR rs ++ xs) t =
        (pre ++ FST (trace_prefix n (list_oracle, xs) t2),
         SND (trace_prefix n (list_oracle, xs) t2))
End

Theorem on_path_nil[local]:
  on_path t [] [] t
Proof
  simp[on_path_def]
QED

Theorem on_path_snoc[local]:
  on_path t rs pre (Vis (s,conf,ws) k) ∧ LENGTH ws = LENGTH y ⇒
  on_path t (rs ++ [y]) (pre ++ [IO_event s conf (ZIP (ws,y))]) (k (INR y))
Proof
  rw[on_path_def] >>
  first_x_assum (qspecl_then [`SUC n`,`INR y::xs`] mp_tac) >>
  simp[trace_prefix_def, list_oracle_apply, UNCURRY] >>
  `LENGTH rs + SUC n = n + (LENGTH rs + 1)` by simp[] >>
  pop_assum SUBST1_TAC >>
  REWRITE_TAC[GSYM APPEND_ASSOC, APPEND] >> simp[]
QED

Theorem trace_prefix_1[local]:
  trace_prefix 1 (oracle, ffi_st) (Ret r) = ([], SOME r)
Proof
  REWRITE_TAC[ONE, trace_prefix_def]
QED

Theorem trace_prefix_2[local]:
  trace_prefix 2 (list_oracle, []) (Vis (s,conf,ws) k) =
  trace_prefix 1 (list_oracle, []) (k (INL FFI_diverged))
Proof
  REWRITE_TAC[TWO, trace_prefix_def, list_oracle_def] >> simp[]
QED

Theorem probe_on_path[local]:
  st.eval_state = NONE ∧ on_path (itree_of st env prog) rs pre t2 ⇒
  (t2 = Ret Termination ⇒ probe st env prog rs = Terminate Success pre) ∧
  (t2 = Ret Error ⇒ probe st env prog rs = Fail) ∧
  (t2 = Div ⇒ ∃l. probe st env prog rs = Diverge l) ∧
  (∀s conf ws k.
     t2 = Vis (s,conf,ws) k ∧
     k (INL FFI_diverged) = Ret (FinalFFI (s,conf,ws) FFI_diverged) ⇒
     probe st env prog rs =
       Terminate (FFI_outcome (Final_event s conf ws FFI_diverged)) pre)
Proof
  rw[on_path_def] >>
  first_x_assum (assume_tac o Q.GEN `n` o Q.SPECL [`n`,`[]`]) >>
  drule itree_of_spec >> strip_tac >>
  gvs[GSYM probe_thm, lffi_eq]
  >- (qexists_tac `1 + LENGTH rs` >>
      first_x_assum (qspec_then `1` mp_tac) >> simp[trace_prefix_1])
  >- (qexists_tac `1 + LENGTH rs` >>
      first_x_assum (qspec_then `1` mp_tac) >> simp[trace_prefix_1])
  >- (
    qspecl_then [`st with ffi := make_ffi (MAP INR rs)`,`env`,`prog`]
      strip_assume_tac semantics_prog_total >>
    Cases_on `b` >> gvs[] >>
    TRY (drule trace_prefix_SOME_mono >>
         disch_then (qspec_then `n + LENGTH rs` mp_tac) >> simp[] >> NO_TAC) >>
    metis_tac[]) >>
  qexists_tac `2 + LENGTH rs` >>
  first_x_assum (qspec_then `2` mp_tac) >> simp[trace_prefix_2, trace_prefix_1]
QED

(* the node of itree_of_sem at rs is the node of itree_of at rs *)
Theorem sem_node_on_path[local]:
  st.eval_state = NONE ∧
  on_path (itree_of st env prog) rs pre (interp benv d) ⇒
  case step_until_halt benv d of
  | Ret => sem_node st env prog rs = Ret Termination
  | Err => sem_node st env prog rs = Ret Error
  | Div => sem_node st env prog rs = Div
  | Act dst (s,ws1,ws2,n,env',cs) locs p dcs =>
      sem_node st env prog rs =
        Vis (s,ws1,ws2)
          (λa. case a of
               | INL x => Ret (FinalFFI (s,ws1,ws2) x)
               | INR y =>
                   if LENGTH ws2 = LENGTH y then
                     sem_node st env prog (rs ++ [y])
                   else Ret (FinalFFI (s,ws1,ws2) FFI_failed))
Proof
  strip_tac >> drule_all probe_on_path >>
  assume_tac (Q.INST [`env`|->`benv`,`e`|->`d`] interp) >>
  Cases_on `step_until_halt benv d` >> gvs[] >> rpt strip_tac
  >- simp[Once sem_node]
  >- simp[Once sem_node]
  >- simp[Once sem_node] >>
  PairCases_on `p` >> gvs[] >> simp[Once sem_node]
QED

Theorem itree_of_sem_agrees:
  st.eval_state = NONE ⇒ itree_of_sem st env prog = itree_of st env prog
Proof
  strip_tac >> simp[Once itree_bisimulation] >>
  qexists_tac
    `λt1 t2. t1 = t2 ∨
       ∃rs pre d. t1 = sem_node st env prog rs ∧ t2 = interp env d ∧
                  on_path (itree_of st env prog) rs pre (interp env d)` >>
  simp[] >> rpt conj_tac
  >- (
    disj2_tac >>
    qexistsl_tac [`[]`,`[]`,`Dstep (dstate_of st) (Decl (Dlocal [] prog)) []`] >>
    simp[itree_of_sem_def, GSYM itree_of_def, on_path_nil])
  >- (
    rw[] >> drule_all sem_node_on_path >>
    assume_tac (Q.INST [`e`|->`d`] interp) >>
    Cases_on `step_until_halt env d` >> gvs[] >>
    rename1 `Act dst tup locs pt dcs` >>
    PairCases_on `tup` >> gvs[] >> rpt strip_tac >> gvs[])
  >- (
    rw[] >> drule_all sem_node_on_path >>
    assume_tac (Q.INST [`e`|->`d`] interp) >>
    Cases_on `step_until_halt env d` >> gvs[] >>
    rename1 `Act dst tup locs pt dcs` >>
    PairCases_on `tup` >> gvs[] >> rpt strip_tac >> gvs[]) >>
  rpt gen_tac >> strip_tac >- (qexists_tac `f` >> gvs[]) >>
  qpat_x_assum `t = _` SUBST_ALL_TAC >>
  drule_all sem_node_on_path >>
  assume_tac (Q.INST [`e`|->`d`] interp) >>
  Cases_on `step_until_halt env d` >>
  TRY (rename1 `Act dst tup locs pt dcs` >> PairCases_on `tup`) >>
  fs[] >> strip_tac >> qpat_x_assum `Vis _ _ = _` mp_tac >> simp[] >>
  strip_tac >> pop_assum (SUBST_ALL_TAC o SYM) >>
  Cases >> simp[] >> rw[] >> disj2_tac >>
  drule on_path_snoc >> disch_then (qspec_then `y` mp_tac) >> simp[] >>
  strip_tac >> goal_assum $ drule_at Any >> simp[]
QED

(* ---------- E5: preservation for any source tree with the three clauses ---------- *)

(* bhv xs is the set of behaviours against the list oracle xs; src is a tree
   that characterises it the way alt_semanticsTheory.itree_semantics
   characterises semantics_prog by itree_of *)
Definition tree_spec_def:
  tree_spec (bhv : (ffi_outcome + word8 list) list -> behaviour -> bool)
    (src : (ffi_outcome + word8 list, ffiname # word8 list # word8 list,
            itree_semantics$result) itree) ⇔
    ∀xs.
      (∀outcome io_list.
         bhv xs (Terminate outcome io_list) ⇔
         ∃n io res.
           trace_prefix n (list_oracle, xs) src = (io, SOME res) ∧
           io_list = io ∧
           if outcome = Success then res = Termination
           else ∃s conf ws f.
                  outcome = FFI_outcome (Final_event s conf ws f) ∧
                  res = FinalFFI (s,conf,ws) f) ∧
      (∀io_trace.
         bhv xs (Diverge io_trace) ⇔
         (∀n. ∃io. trace_prefix n (list_oracle, xs) src = (io, NONE)) ∧
         lprefix_lub
           { fromList io | io |
             ∃n res. trace_prefix n (list_oracle, xs) src = (io, res) }
           io_trace) ∧
      (bhv xs Fail ⇔
       ∃n io. trace_prefix n (list_oracle, xs) src = (io, SOME Error))
End

(* the lead's goal is tree_spec for itree_of_sem *)
Theorem itree_of_sem_spec_goal_eq:
  itree_of_sem_spec_goal st env prog ⇔
  tree_spec (λxs. semantics_prog (st with ffi := make_ffi xs) env prog)
    (itree_of_sem st env prog)
Proof
  simp[itree_of_sem_spec_goal_def, tree_spec_def, lorc_eq, lffi_eq]
QED

(* upstream's theorem is tree_spec for itree_of *)
Theorem itree_of_tree_spec:
  st.eval_state = NONE ⇒
  tree_spec (λxs. semantics_prog (st with ffi := make_ffi xs) env prog)
    (itree_of st env prog)
Proof
  strip_tac >> drule itree_of_spec >> simp[tree_spec_def]
QED

Theorem trace_rel_simps[local,simp] =
  trace_rel_rules |> CONJUNCTS |> butlast |> LIST_CONJ;

Theorem ffi_invariant_simps[local,simp]:
  ffi_invariant f (Ret x) = (∀e input. x ≠ f e input) ∧
  ffi_invariant f Div = T ∧
  ffi_invariant f (Vis e g) = (
     (∀outcome. g (INL outcome) = Ret (f e outcome)) ∧
     (∀input.
        LENGTH input ≠ LENGTH (SND (SND e)) ⇒
        g (INR input) = Ret (f e FFI_failed)) ∧
     ∀input.
       LENGTH input = LENGTH (SND (SND e)) ⇒
       ffi_invariant f (g (INR input)))
Proof
  rw[] >> simp[Once ffi_invariant_cases]
QED

(* rewrite with the three clauses at xs, and with upstream's
   characterisation of the machine semantics *)
val spec_tac =
  qpat_assum `tree_spec _ _` (fn th =>
    gvs (itree_machine_semantics ::
         CONJUNCTS (Q.SPEC `xs` (SRULE [tree_spec_def] th))));

(* The proof is upstream's proof of oracle_IMP_itree_preservation from the
   point where it has rewritten with the two characterisations; the
   source tree enters only through them and ffi_invariant. *)
Theorem tree_spec_IMP_prune:
  tree_spec bhv src ∧ ffi_invariant FinalFFI src ∧
  (∀xs. EVERY (inr P) xs ⇒
     ¬bhv xs Fail ∧
     machine_sem (mc:(α,β,γ) machine_config) (make_ffi xs) ms ⊆
       extend_with_resource_limit' safe_for_space (bhv xs))
  ⇒ prune (inr P) safe_for_space src (machine_sem_itree (mc,ms))
Proof
  rw[GSYM prune_eq_bisimilar_up_to_oom, bisimilar_up_to_oom_def] >>
  first_x_assum drule >> strip_tac >>
  irule trace_rel_IMP_bisimilar_up_to_oom >>
  simp[SF SFY_ss, ffi_invariant_machine_sem_itree] >>
  qabbrev_tac `trgt = machine_sem_itree (mc,ms)` >>
  qpat_x_assum `ffi_invariant _ src` assume_tac >>
  `ffi_invariant FinalFFI trgt` by
    simp[Abbr `trgt`, ffi_invariant_machine_sem_itree] >>
  `∀n io. trace_prefix n (list_oracle,xs) src ≠ (io, SOME Error)` by (
    qpat_x_assum `tree_spec _ _` (mp_tac o SRULE [tree_spec_def]) >>
    metis_tac[]) >>
  qpat_x_assum `¬bhv _ _` kall_tac >>
  qspecl_then [`make_ffi xs`,`ms`,`mc`] assume_tac $ GEN_ALL machine_sem_total >>
  gvs[SUBSET_DEF, IN_DEF] >>
  qpat_x_assum `∀x. _ ⇒ extend_with_resource_limit' _ _ _` drule >>
  strip_tac >>
  Cases_on `b` >> imp_res_tac extend_no_oom >>
  spec_tac >>
  qpat_x_assum `∀n io. _ ≠ _` kall_tac
  >- (
    qpat_x_assum `extend_with_resource_limit' _ _ _` kall_tac >>
    qpat_x_assum `tree_spec _ _` kall_tac >> rpt $ qpat_x_assum `Abbrev _` kall_tac >>
    gen_tac >> rpt $ pop_assum mp_tac >>
    map_every qid_spec_tac [`l`,`trgt`,`src`,`xs`,`n`] >>
    Induct >> rw[trace_prefix_def] >>
    ntac 2 $ last_x_assum $ qspec_then `SUC n` $ assume_tac o GEN_ALL >>
    Cases_on `src` >> gvs[trace_prefix_def]
    >- (
      last_x_assum kall_tac >> gvs[PULL_EXISTS] >>
      simp[trace_rel_cases] >> disj1_tac >> metis_tac[]
      ) >>
    Cases_on `trgt` >> gvs[trace_prefix_def, PULL_EXISTS]
    >- (
      PairCases_on `a` >> gvs[trace_prefix_def, list_oracle_apply] >>
      CASE_TAC >> gvs[]
      >- (first_x_assum $ qspec_then `SUC n` mp_tac >> simp[trace_prefix_def]) >>
      CASE_TAC >> gvs[]
      >- (first_x_assum $ qspec_then `SUC n` mp_tac >> simp[trace_prefix_def]) >>
      qpat_x_assum `∀io n' res. _ ⇒ io = []` mp_tac >> simp[Once SWAP_FORALL_THM] >>
      disch_then $ qspec_then `SUC n` $ mp_tac >>
      simp[trace_prefix_def, list_oracle_apply] >>
      reverse $ CASE_TAC >> gvs[] >> pairarg_tac >> simp[] >>
      first_x_assum $ qspec_then `n` assume_tac >> gvs[]
      ) >>
    PairCases_on `a` >> PairCases_on `a'` >>
    gvs[trace_prefix_def, list_oracle_apply] >> CASE_TAC >> gvs[]
    >- (first_x_assum $ qspec_then `SUC n` mp_tac >> simp[trace_prefix_def]) >>
    CASE_TAC >> gvs[]
    >- (first_x_assum $ qspec_then `SUC n` mp_tac >> simp[trace_prefix_def]) >>
    CASE_TAC >> gvs[] >> CASE_TAC >> gvs[]
    >- (first_x_assum $ qspec_then `SUC n` mp_tac >> simp[trace_prefix_def])
    >- (first_x_assum $ qspec_then `SUC n` mp_tac >> simp[trace_prefix_def])
    >- (last_x_assum $ qspec_then `SUC n` mp_tac >> simp[trace_prefix_def]) >>
    simp[UNCURRY, trace_rel_CONS] >> Cases_on `l` >> gvs[PULL_EXISTS]
    >- (
      irule FALSITY >> qpat_x_assum `∀io n res. _` mp_tac >> simp[] >>
      simp[Once SWAP_EXISTS_THM] >> qexists_tac `SUC n` >>
      simp[trace_prefix_def, list_oracle_apply] >> pairarg_tac >> simp[]
      ) >>
    conj_asm1_tac >> gvs[]
    >- (
      imp_res_tac lprefix_lub_LCONS >> gvs[PULL_EXISTS] >>
      ntac 2 $ pop_assum mp_tac >>
      ntac 2 (simp[Once SWAP_FORALL_THM] >>
              disch_then $ qspec_then `SUC n` assume_tac) >>
      gvs[trace_prefix_def, list_oracle_apply] >> ntac 2 (pairarg_tac >> gvs[])
      ) >>
    last_x_assum irule >> rw[]
    >- (
      ntac 2 $ first_x_assum $ qspec_then `n` assume_tac >> rpt (pairarg_tac >> gvs[])
      )
    >- (
      ntac 2 $ first_x_assum $ qspec_then `n` assume_tac >> rpt (pairarg_tac >> gvs[])
      ) >>
    qexists_tac `t'` >> rw[]
    >- (
      irule lprefix_lub_LTL >> goal_assum $ drule_at Any >>
      rw[PULL_EXISTS, LTL_fromList, EXTENSION] >> eq_tac >> rw[]
      >- (
        simp[Once SWAP_EXISTS_THM] >> qexists_tac `SUC n` >>
        simp[trace_prefix_def, list_oracle_apply]
        )
      >- (
        Cases_on `n'` >> gvs[trace_prefix_def, list_oracle_apply] >>
        pairarg_tac >> gvs[SF SFY_ss]
        )
      )
    >- (
      irule lprefix_lub_LTL >> goal_assum $ rev_drule_at Any >>
      rw[PULL_EXISTS, LTL_fromList, EXTENSION] >> eq_tac >> rw[]
      >- (
        simp[Once SWAP_EXISTS_THM] >> qexists_tac `SUC n` >>
        simp[trace_prefix_def, list_oracle_apply]
        )
      >- (
        Cases_on `n` >> gvs[trace_prefix_def, list_oracle_apply] >>
        pairarg_tac >> gvs[SF SFY_ss]
        )
      )
    ) >>
  rename1 `outcome = Success` >>
  reverse $ Cases_on `outcome = Resource_limit_hit` >> gvs[]
  >- (
    rename1 `trace_prefix m _ _ = (_, SOME res)` >>
    rename1 `trace_prefix m' _ _ = (_, SOME res')` >>
    qpat_x_assum `extend_with_resource_limit' _ _ _` kall_tac >>
    qpat_x_assum `tree_spec _ _` kall_tac >> rpt $ qpat_x_assum `Abbrev _` kall_tac >>
    gen_tac >> rpt $ pop_assum mp_tac >>
    map_every qid_spec_tac [`l`,`m`,`trgt`,`m'`,`src`,`xs`,`n`] >>
    Induct >> rw[trace_prefix_def]
    >- (
      Cases_on `m` >> gvs[trace_prefix_def] >>
      Cases_on `m'` >> gvs[trace_prefix_def] >>
      Cases_on `src` >> gvs[trace_prefix_def] >>
      Cases_on `trgt` >> gvs[trace_prefix_def]
      >- (
        PairCases_on `a` >> gvs[trace_prefix_def, AllCaseEqs()] >>
        rpt (pairarg_tac >> gvs[]) >> every_case_tac >> gvs[] >>
        Cases_on `n'` >> gvs[trace_prefix_def]
        )
      >- (
        PairCases_on `a` >> gvs[trace_prefix_def, AllCaseEqs()] >>
        rpt (pairarg_tac >> gvs[]) >> every_case_tac >> gvs[] >>
        Cases_on `n''` >> gvs[trace_prefix_def]
        ) >>
      PairCases_on `a` >> PairCases_on `a'` >>
      gvs[trace_prefix_def, list_oracle_apply] >>
      CASE_TAC >> gvs[] >- (Cases_on `n'` >> gvs[trace_prefix_def]) >>
      CASE_TAC >> gvs[] >- (Cases_on `n'` >> gvs[trace_prefix_def]) >>
      CASE_TAC >> gvs[] >- (Cases_on `n''` >> gvs[trace_prefix_def]) >>
      CASE_TAC >> gvs[] >- (Cases_on `n'` >> gvs[trace_prefix_def]) >>
      simp[UNCURRY, trace_rel_CONS] >>
      conj_asm1_tac >- rpt (pairarg_tac >> gvs[]) >> gvs[] >>
      first_x_assum irule >> simp[] >> rpt (pairarg_tac >> gvs[]) >> simp[SF SFY_ss]
      )
    >- (
      Cases_on `m` >> gvs[trace_prefix_def] >>
      Cases_on `m'` >> gvs[trace_prefix_def] >>
      Cases_on `src` >> gvs[trace_prefix_def] >>
      Cases_on `trgt` >> gvs[trace_prefix_def] >>
      PairCases_on `a` >> PairCases_on `a'` >>
      gvs[trace_prefix_def, list_oracle_apply] >>
      CASE_TAC >> gvs[]
      >- (map_every Cases_on [`n`,`n'`,`n''`] >> gvs[trace_prefix_def]) >>
      CASE_TAC >> gvs[]
      >- (map_every Cases_on [`n`,`n'`,`n''`] >> gvs[trace_prefix_def]) >>
      rpt (pairarg_tac >> gvs[]) >>
      `IO_event a'0 a'1 (ZIP (a'2,y)) = IO_event a0 a1 (ZIP (a2,y))` by (
        every_case_tac >> gvs[] >>
        Cases_on `n'` >> Cases_on `n''` >> gvs[trace_prefix_def]) >>
      CASE_TAC >> gvs[] >> CASE_TAC >> gvs[]
      >- (map_every Cases_on [`n`,`n'`,`n''`] >> gvs[trace_prefix_def])
      >- (map_every Cases_on [`n`,`n'`,`n''`] >> gvs[trace_prefix_def])
      >- (map_every Cases_on [`n`,`n'`,`n''`] >> gvs[trace_prefix_def]) >>
      simp[trace_rel_CONS] >>
      first_x_assum $ drule_at Any >> simp[] >> disch_then $ drule_at Any >> simp[]
      )
    ) >>
  gvs[extend_with_resource_limit'_def, extend_with_resource_limit_def] >>
  gvs[COND_RATOR, IN_DEF] >> spec_tac
  >- (
    rename1 `trace_prefix m _ _ = (_, SOME res)` >>
    rename1 `trace_prefix m' _ _ = (_, SOME OutOfMemory)` >>
    qpat_x_assum `tree_spec _ _` kall_tac >> rpt $ qpat_x_assum `Abbrev _` kall_tac >>
    gen_tac >> rpt $ pop_assum mp_tac >>
    map_every qid_spec_tac [`l'`,`l`,`m`,`trgt`,`m'`,`src`,`xs`,`n`] >>
    Induct >> rw[trace_prefix_def]
    >- (
      Cases_on `m` >> gvs[trace_prefix_def] >>
      Cases_on `m'` >> gvs[trace_prefix_def] >>
      Cases_on `trgt` >> gvs[trace_prefix_def]
      >- (simp[trace_rel_cases] >> metis_tac[PAIR]) >>
      Cases_on `src` >> gvs[trace_prefix_def]
      >- (
        PairCases_on `a` >> gvs[trace_prefix_def, list_oracle_apply] >>
        rpt (CASE_TAC >> gvs[]) >> Cases_on `n''` >> gvs[trace_prefix_def] >>
        rpt (pairarg_tac >> gvs[])
        ) >>
      PairCases_on `a` >> PairCases_on `a'` >>
      gvs[trace_prefix_def, list_oracle_apply] >>
      CASE_TAC >> gvs[] >- (Cases_on `n'` >> gvs[trace_prefix_def]) >>
      CASE_TAC >> gvs[] >- (Cases_on `n'` >> gvs[trace_prefix_def]) >>
      CASE_TAC >> gvs[] >- (Cases_on `n'` >> gvs[trace_prefix_def]) >>
      CASE_TAC >> gvs[] >- (Cases_on `n''` >> gvs[trace_prefix_def]) >>
      simp[UNCURRY, trace_rel_CONS] >>
      conj_asm1_tac >- rpt (pairarg_tac >> gvs[]) >> gvs[] >>
      first_x_assum irule >> simp[] >> rpt (pairarg_tac >> gvs[]) >> simp[SF SFY_ss]
      )
    >- (
      Cases_on `m` >> gvs[trace_prefix_def] >>
      Cases_on `m'` >> gvs[trace_prefix_def] >>
      Cases_on `src` >> gvs[trace_prefix_def] >>
      Cases_on `trgt` >> gvs[trace_prefix_def]
      >- (simp[trace_rel_cases] >> metis_tac[PAIR]) >>
      PairCases_on `a` >> PairCases_on `a'` >>
      gvs[trace_prefix_def, list_oracle_apply] >>
      CASE_TAC >> gvs[]
      >- (map_every Cases_on [`n`,`n'`,`n''`] >> gvs[trace_prefix_def]) >>
      CASE_TAC >> gvs[]
      >- (map_every Cases_on [`n`,`n'`,`n''`] >> gvs[trace_prefix_def]) >>
      rpt (pairarg_tac >> gvs[]) >>
      `IO_event a'0 a'1 (ZIP (a'2,y)) = IO_event a0 a1 (ZIP (a2,y))` by (
        every_case_tac >> gvs[] >>
        Cases_on `n'` >> Cases_on `n''` >> gvs[trace_prefix_def]) >>
      gvs[] >> CASE_TAC >> gvs[] >> CASE_TAC >> gvs[]
      >- (map_every Cases_on [`n`,`n'`,`n''`] >> gvs[trace_prefix_def])
      >- (map_every Cases_on [`n`,`n'`,`n''`] >> gvs[trace_prefix_def])
      >- (map_every Cases_on [`n`,`n'`,`n''`] >> gvs[trace_prefix_def]) >>
      simp[trace_rel_CONS] >>
      first_x_assum $ drule_at Any >> simp[] >> disch_then $ drule_at Any >> simp[]
      )
    )
  >- (
    rename1 `trace_prefix m _ _ = (_, SOME OutOfMemory)` >>
    qpat_x_assum `tree_spec _ _` kall_tac >> rpt $ qpat_x_assum `Abbrev _` kall_tac >>
    gen_tac >> rpt $ pop_assum mp_tac >>
    map_every qid_spec_tac [`ll`,`l`,`m`,`trgt`,`src`,`xs`,`n`] >>
    Induct >> rw[trace_prefix_def] >>
    Cases_on `m` >> gvs[trace_prefix_def] >>
    Cases_on `trgt` >> gvs[trace_prefix_def]
    >- (simp[trace_rel_cases] >> metis_tac[PAIR]) >>
    first_x_assum $ qspec_then `SUC n` $ assume_tac o GEN_ALL >>
    Cases_on `src` >> gvs[trace_prefix_def]
    >- (
      PairCases_on `a` >> gvs[trace_prefix_def, AllCaseEqs()] >>
      rpt (pairarg_tac >> gvs[]) >> every_case_tac >> gvs[] >>
      Cases_on `n'` >> gvs[trace_prefix_def]
      ) >>
    PairCases_on `a` >> PairCases_on `a'` >> gvs[trace_prefix_def, list_oracle_apply] >>
    CASE_TAC >> gvs[] >- (Cases_on `n'` >> gvs[trace_prefix_def]) >>
    CASE_TAC >> gvs[] >- (Cases_on `n'` >> gvs[trace_prefix_def]) >>
    CASE_TAC >> gvs[] >> CASE_TAC >> gvs[]
    >- (Cases_on `n'` >> gvs[trace_prefix_def])
    >- (first_x_assum $ qspec_then `SUC n` mp_tac >> simp[trace_prefix_def])
    >- (Cases_on `n'` >> gvs[trace_prefix_def]) >>
    simp[UNCURRY, trace_rel_CONS] >> Cases_on `ll` >> gvs[PULL_EXISTS]
    >- (
      irule FALSITY >> qpat_x_assum `∀io n res. _` mp_tac >> simp[] >>
      simp[Once SWAP_EXISTS_THM] >> qexists_tac `SUC n` >>
      simp[trace_prefix_def, list_oracle_apply] >> pairarg_tac >> simp[]
      ) >>
    conj_asm1_tac >> gvs[]
    >- (
      imp_res_tac lprefix_lub_LCONS >> gvs[PULL_EXISTS] >>
      pop_assum mp_tac >> simp[Once SWAP_FORALL_THM] >>
      disch_then $ qspec_then `SUC n'` mp_tac >>
      simp[trace_prefix_def, list_oracle_apply] >>
      rpt (pairarg_tac >> gvs[]) >> strip_tac >> gvs[LPREFIX_LCONS]
      ) >>
    last_x_assum irule >> rw[]
    >- (first_x_assum $ qspec_then `n` assume_tac >> pairarg_tac >> gvs[]) >>
    pairarg_tac >> gvs[LPREFIX_LCONS] >> rpt $ goal_assum drule >>
    irule lprefix_lub_LTL >> goal_assum $ drule_at Any >>
    rw[PULL_EXISTS, LTL_fromList, EXTENSION] >> eq_tac >> rw[]
    >- (
      simp[Once SWAP_EXISTS_THM] >> qexists_tac `SUC n` >>
      simp[trace_prefix_def, list_oracle_apply]
      )
    >- (
      Cases_on `n''` >> gvs[trace_prefix_def, list_oracle_apply] >>
      pairarg_tac >> gvs[SF SFY_ss]
      )
    )
QED

Theorem inr_INL[local,simp]:
  inr P (INL x)
Proof
  simp[]
QED

(* upstream's statement, recovered from the general one *)
Theorem oracle_IMP_itree_preservation_again:
  s.eval_state = NONE ∧
  (∀f:(((ffi_outcome + word8 list) list) ffi_state).
    ffi_respects_convention (inr P) (f.oracle, f.ffi_state) ⇒
    Fail ∉ semantics_prog (s with ffi := f) env prog ∧
    machine_sem (mc:(α,β,γ) machine_config) f ms ⊆
      extend_with_resource_limit' safe_for_space
        (semantics_prog (s with ffi := f) env prog))
  ⇒ prune (inr P) safe_for_space (itree_of s env prog) (machine_sem_itree (mc,ms))
Proof
  strip_tac >> irule tree_spec_IMP_prune >> simp[ffi_invariant_itree_of] >>
  qexists_tac `λxs. semantics_prog (s with ffi := make_ffi xs) env prog` >>
  simp[itree_of_tree_spec] >> rpt gen_tac >> strip_tac >>
  first_x_assum (qspec_then `make_ffi xs` mp_tac) >>
  impl_tac >- (simp[] >> irule list_oracle_respects >> simp[]) >>
  simp[IN_DEF]
QED

(* E5: the same for the Eval tree, given its three clauses *)
Theorem oracle_IMP_itree_preservation_eval:
  itree_of_sem_spec_goal s env prog ∧
  (∀f:(((ffi_outcome + word8 list) list) ffi_state).
    ffi_respects_convention (inr P) (f.oracle, f.ffi_state) ⇒
    Fail ∉ semantics_prog (s with ffi := f) env prog ∧
    machine_sem (mc:(α,β,γ) machine_config) f ms ⊆
      extend_with_resource_limit' safe_for_space
        (semantics_prog (s with ffi := f) env prog))
  ⇒ prune (inr P) safe_for_space (itree_of_sem s env prog)
      (machine_sem_itree (mc,ms))
Proof
  strip_tac >> irule tree_spec_IMP_prune >>
  simp[ffi_invariant_itree_of_sem] >>
  qexists_tac `λxs. semantics_prog (s with ffi := make_ffi xs) env prog` >>
  gvs[itree_of_sem_spec_goal_eq] >> rpt gen_tac >> strip_tac >>
  first_x_assum (qspec_then `make_ffi xs` mp_tac) >>
  impl_tac >- (simp[] >> irule list_oracle_respects >> simp[]) >>
  simp[IN_DEF]
QED

(* ---------- the safety bridge ---------- *)

(* a safe tree never fails (needs the three clauses) *)
Theorem safe_itree_IMP_not_Fail:
  itree_of_sem_spec_goal st env prog ∧
  safe_itree P (itree_of_sem st env prog) ∧
  ffi_respects_convention P
    ((list_oracle : ffiname -> (ffi_outcome + word8 list) list -> word8 list ->
                    word8 list -> (ffi_outcome + word8 list) list oracle_result),
     xs) ⇒
  ¬semantics_prog (st with ffi := make_ffi xs) env prog Fail
Proof
  strip_tac >>
  qpat_x_assum `itree_of_sem_spec_goal _ _ _`
    (strip_assume_tac o Q.SPEC `xs` o
     SRULE [itree_of_sem_spec_goal_eq, tree_spec_def]) >>
  simp[] >> rpt strip_tac >>
  qspecl_then [`n`,`P`,`(list_oracle,xs)`,`io`,`itree_of_sem st env prog`]
    mp_tac safe_itree_trace_prefix_Error >>
  simp[]
QED

Theorem sem_node_Error[local]:
  sem_node st env prog rs = Ret Error ⇒
  semantics_prog (st with ffi := make_ffi (MAP INR rs)) env prog Fail
Proof
  simp[Once sem_node] >>
  Cases_on `probe st env prog rs` >> simp[] >>
  pop_assum (assume_tac o SRULE [GSYM probe_thm, lffi_eq]) >>
  TRY (rename1 `Terminate outc _` >> Cases_on `outc` >> simp[] >>
       gvs[semantics_prog_not_Resource_limit_hit] >>
       rename1 `FFI_outcome fe` >> Cases_on `fe` >> simp[] >> NO_TAC) >>
  simp[]
QED

(* a program that never fails has a safe tree, for every reply predicate
   (does not need the three clauses) *)
Theorem not_Fail_IMP_safe_itree:
  (∀xs. ¬semantics_prog (st with ffi := make_ffi xs) env prog Fail) ⇒
  safe_itree P (itree_of_sem st env prog)
Proof
  strip_tac >> simp[itree_of_sem_def] >>
  irule safe_itree_coind >>
  qexists_tac `λt. (∃rs. t = sem_node st env prog rs) ∨
                   ∃e f. t = Ret (itree_semantics$FinalFFI e f)` >>
  simp[] >> conj_tac >- metis_tac[] >>
  rw[] >> simp[] >>
  strip_assume_tac sem_node_cases >> simp[]
  >- (drule sem_node_Error >> simp[]) >>
  Cases >> simp[] >> rw[] >> metis_tac[]
QED

(* ---------- the compiler theorem ---------- *)

Theorem add_eval_state_prim_ffi[local]:
  add_eval_state ev (FST (THE (prim_sem_env f))) with ffi := f' =
  add_eval_state ev (FST (THE (prim_sem_env f')))
Proof
  Cases_on `ev` >>
  simp[add_eval_state_def, prim_sem_env_eq,
       semanticPrimitivesTheory.state_component_equality]
QED

Theorem itree_compile_correct_eval:
  itree_of_sem_spec_goal
    (add_eval_state ev (FST (THE (prim_sem_env ffi0)))) start_env prog ∧
  safe_itree (inr P)
    (itree_of_sem (add_eval_state ev (FST (THE (prim_sem_env ffi0))))
       start_env prog) ∧
  compile asm_conf c prog = SOME (bytes,bitmaps,c') ∧
  backend_config_ok asm_conf c ∧ lab_to_targetProof$mc_conf_ok mc ∧
  mc_init_ok asm_conf c mc ∧
  opt_eval_config_wf asm_conf c' ev ∧
  installed bytes cbspace bitmaps data_sp c'.lab_conf.ffi_names
    (heap_regs c.stack_conf.reg_names) mc c'.lab_conf.shmem_extra ms
  ⇒ prune (inr P) F
      (itree_of_sem (add_eval_state ev (FST (THE (prim_sem_env ffi0))))
         start_env prog)
      (machine_sem_itree (mc,ms))
Proof
  strip_tac >>
  `∀xs. EVERY (inr P) xs ⇒
        ¬semantics_prog
           (add_eval_state ev (FST (THE (prim_sem_env (make_ffi xs)))))
           start_env prog Fail` by (
    rpt strip_tac >>
    first_assum (mp_then (Pos hd) mp_tac safe_itree_IMP_not_Fail) >>
    disch_then drule >>
    simp[add_eval_state_prim_ffi] >> qexists_tac `xs` >> simp[] >>
    irule list_oracle_respects >> simp[]) >>
  irule tree_spec_IMP_prune >> simp[ffi_invariant_itree_of_sem] >>
  qexists_tac
    `λxs. semantics_prog
            (add_eval_state ev (FST (THE (prim_sem_env (make_ffi xs)))))
            start_env prog` >>
  simp[extend_with_resource_limit'_def] >>
  reverse conj_tac
  >- gvs[itree_of_sem_spec_goal_eq, add_eval_state_prim_ffi] >>
  rpt strip_tac >>
  irule $ SRULE [LET_THM, UNCURRY, start_env] compile_correct_eval >>
  simp[SF SFY_ss]
QED

(* The initial state of a whole program run with the Eval configuration ev,
   and its tree.  The semantics is always taken at st with ffi := make_ffi xs
   and itree_of_sem ignores the ffi field, so the oracle chosen here is
   immaterial (eval_init_state_with_ffi, itree_semantics_eval_ffi). *)
Definition eval_init_state_def:
  eval_init_state ev =
    add_eval_state ev (FST (THE (prim_sem_env (make_ffi []))))
End

Definition itree_semantics_eval_def:
  itree_semantics_eval ev prog =
    itree_of_sem (eval_init_state ev) start_env prog
End

Theorem eval_init_state_with_ffi:
  eval_init_state ev with ffi := f =
  add_eval_state ev (FST (THE (prim_sem_env f)))
Proof
  simp[eval_init_state_def, add_eval_state_prim_ffi]
QED

Theorem itree_semantics_eval_ffi:
  itree_of_sem (add_eval_state ev (FST (THE (prim_sem_env ffi0)))) start_env
    prog =
  itree_semantics_eval ev prog
Proof
  simp[itree_semantics_eval_def, GSYM eval_init_state_with_ffi]
QED

(* without an Eval configuration it is upstream's itree_semantics *)
Theorem itree_semantics_eval_NONE:
  itree_semantics_eval NONE prog = itree_semantics prog
Proof
  simp[itree_semantics_eval_def, eval_init_state_def, add_eval_state_def] >>
  qmatch_goalsub_abbrev_tac `itree_of_sem s0` >>
  `s0.eval_state = NONE` by simp[Abbr `s0`, prim_sem_env_eq] >>
  simp[itree_of_sem_agrees, Abbr `s0`, itree_semantics_itree_of]
QED

Theorem itree_compile_correct_eval_tree:
  itree_of_sem_spec_goal (eval_init_state ev) start_env prog ∧
  safe_itree (inr P) (itree_semantics_eval ev prog) ∧
  compile asm_conf c prog = SOME (bytes,bitmaps,c') ∧
  backend_config_ok asm_conf c ∧ lab_to_targetProof$mc_conf_ok mc ∧
  mc_init_ok asm_conf c mc ∧
  opt_eval_config_wf asm_conf c' ev ∧
  installed bytes cbspace bitmaps data_sp c'.lab_conf.ffi_names
    (heap_regs c.stack_conf.reg_names) mc c'.lab_conf.shmem_extra ms
  ⇒ prune (inr P) F (itree_semantics_eval ev prog) (machine_sem_itree (mc,ms))
Proof
  rw[itree_semantics_eval_def, eval_init_state_def] >>
  irule itree_compile_correct_eval >> simp[] >>
  rpt $ goal_assum $ drule_at Any
QED

(* never failing discharges the safety hypothesis, for every P *)
Theorem not_Fail_IMP_safe_itree_eval:
  (∀xs. ¬semantics_prog
          (add_eval_state ev (FST (THE (prim_sem_env (make_ffi xs)))))
          start_env prog Fail) ⇒
  safe_itree P (itree_semantics_eval ev prog)
Proof
  rw[itree_semantics_eval_def] >> irule not_Fail_IMP_safe_itree >>
  simp[eval_init_state_with_ffi]
QED
