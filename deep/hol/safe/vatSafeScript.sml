(*
  A program that CakeML's type inferencer accepts never reaches a type error:
  its interaction tree is safe_itree P for every P.

  The route: inference soundness gives a typing derivation; type soundness
  says the big-step semantics is never Fail, for any FFI oracle; upstream's
  itree_semantics turns that into "no finite play of the tree against a list
  oracle ends in Error"; and a tree with that property, built by interp, is
  safe (the converse of upstream's safe_itree_trace_prefix_Error).
*)
Theory vatSafe
Ancestors
  itree itree_semantics itree_semanticsProps itree_semanticsEquiv
  alt_semantics ffi semantics typeSystem typeSound typeSoundInvariants
  primSemEnv primTypes infer infer_t inferProps typeSysProps inferSound
  envRel backend_itreeProof
  vatProg vatType
Libs
  preamble

(* ---------- no Error on any list oracle implies safe ---------- *)

Theorem no_error_safe_itree:
  ffi_invariant FinalFFI t ∧
  (∀xs n io. trace_prefix n (list_oracle, xs) t ≠ (io, SOME Error)) ⇒
  safe_itree P t
Proof
  strip_tac >>
  qsuff_tac
    `∀t. ((∃e o'. t = Ret (FinalFFI e o')) ∨
          (ffi_invariant FinalFFI t ∧
           ∀xs n io. trace_prefix n (list_oracle, xs) t ≠ (io, SOME Error))) ⇒
         safe_itree P t`
  >- (disch_then irule >> simp[]) >>
  rpt (pop_assum kall_tac) >>
  ho_match_mp_tac safe_itree_coind >> rw[] >>
  Cases_on `t` >> gvs[]
  >- (
    Cases_on `x` >> gvs[] >>
    first_x_assum (qspecl_then [`[]`,`SUC 0`,`[]`] mp_tac) >>
    simp[trace_prefix_def]) >>
  rpt strip_tac >>
  qpat_x_assum `ffi_invariant _ _` mp_tac >>
  simp[Once ffi_invariant_cases] >> strip_tac >>
  Cases_on `s` >> simp[] >>
  rename1 `g (INR y)` >>
  Cases_on `LENGTH y = LENGTH (SND (SND a))` >> simp[] >>
  disj2_tac >> rpt strip_tac >>
  PairCases_on `a` >> gvs[] >>
  first_x_assum
    (qspecl_then [`INR y::xs`,`SUC n`,`IO_event a0 a1 (ZIP (a2,y))::io`]
       mp_tac) >>
  simp[trace_prefix_def, list_oracle_def]
QED

(* ---------- inference soundness, for the initial environment ---------- *)

(* first conjunct of upstream compilerProofTheory.type_config_ok; that theory
   has the parser proofs as ancestors, so the fact is proved again here *)
Theorem env_rel_prim:
  env_rel prim_tenv infer$init_config
Proof
  rw [env_rel_def, ienv_ok_def, ienv_val_ok_def,
      tenv_ok_def, tenv_ctor_ok_def, tenv_abbrev_ok_def, env_rel_sound_def,
      env_rel_complete_def, init_config_def, primTypesTheory.prim_tenv_def,
      typeSystemTheory.lookup_var_def] >>
  TRY (Cases_on `x`) >>
  rw [namespaceTheory.nsLookupMod_def] >>
  rpt (
    irule namespacePropsTheory.nsAll_nsBind >>
    rw [unconvert_t_def, typeSystemTheory.check_freevars_def]) >>
  rw [typeSystemTheory.prim_type_nums_def]
QED

Theorem infers_type_ds:
  infertype_prog init_config prog = M_success ienv ⇒
  ∃n new_tenv. type_ds T prim_tenv prog (set_ids start_type_id n) new_tenv
Proof
  rw[infertype_prog_def] >>
  qmatch_asmsub_abbrev_tac `infer_ds _ _ st0` >>
  Cases_on `infer_ds init_config prog st0` >> gvs[AllCaseEqs()] >>
  drule (CONJUNCT2 infer_d_sound) >>
  disch_then (qspec_then `prim_tenv` mp_tac) >>
  simp[env_rel_prim, Abbr `st0`, init_infer_state_def] >>
  metis_tac[]
QED

Theorem infers_not_Fail:
  infertype_prog init_config prog = M_success ienv ⇒
  ¬semantics_prog (FST (THE (prim_sem_env (ffi:'ffi ffi_state))))
     start_env prog Fail
Proof
  rpt strip_tac >> drule infers_type_ds >> strip_tac >>
  Cases_on `THE (prim_sem_env ffi)` >>
  `r = start_env` by metis_tac[start_env, SND] >> gvs[] >>
  mp_tac (Q.ISPEC `ffi:'ffi ffi_state`
            (Q.GEN `ffi` prim_type_sound_invariants)) >>
  disch_then
    (qspecl_then [`set_ids start_type_id n`,`q`,`start_env`] mp_tac) >>
  impl_tac
  >- (simp[set_ids_def, start_type_id_def, IN_DISJOINT] >> EVAL_TAC >>
      rw[] >> CCONTR_TAC >> gvs[]) >>
  strip_tac >>
  drule_all semantics_type_sound >> simp[]
QED

(* ---------- the theorem ---------- *)

Theorem infers_no_Error:
  infertype_prog init_config prog = M_success ienv ⇒
  trace_prefix n (list_oracle, xs) (itree_semantics prog) ≠ (io, SOME Error)
Proof
  rpt strip_tac >>
  drule (INST_TYPE [``:'ffi`` |-> ``:(ffi_outcome + word8 list) list``]
           infers_not_Fail) >>
  disch_then (qspec_then `make_ffi xs` mp_tac) >>
  `(FST (THE (prim_sem_env (make_ffi xs)))).eval_state = NONE` by
    (simp[prim_sem_env_eq]) >>
  drule itree_semantics >>
  simp[itree_semantics_itree_of] >>
  simp[prim_sem_env_eq, make_ffi_def] >>
  metis_tac[]
QED

Theorem infers_safe_itree:
  infertype_prog init_config prog = M_success ienv ⇒
  safe_itree P (itree_semantics prog)
Proof
  strip_tac >>
  `ffi_invariant FinalFFI (itree_semantics prog)` by (
    once_rewrite_tac
      [Q.ISPEC `ARB:((ffi_outcome + word8 list) list) ffi_state` $
         GSYM itree_semantics_itree_of] >>
    simp[ffi_invariant_itree_of]) >>
  irule no_error_safe_itree >> simp[] >>
  rpt gen_tac >> drule infers_no_Error >> simp[]
QED

Theorem vat_prog_safe:
  safe_itree P (itree_semantics vat_prog)
Proof
  strip_assume_tac vat_prog_infers >> drule infers_safe_itree >> simp[]
QED
