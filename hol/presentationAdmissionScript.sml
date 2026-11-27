Theory presentationAdmission
Ancestors
  residentPresentation residentReduction residentChecker residentCalculus list pred_set pair

(* Summarize an accepted source for two observations: its let-beta class,
   and whether that same source can be admitted at another cut. *)
Definition pa_image_def:
  pa_image t = (pr_normal t, set (rc_facts t))
End

Definition pa_source_store_def:
  pa_source_store t r q p <=> MEM (r,q,p) (rc_facts t)
End

Theorem pa_supported_at_source:
  rc_supported (pa_source_store t) t
Proof
  simp[rc_supported_def,pa_source_store_def]
QED

Theorem pa_source_least:
  rc_supported (pa_source_store u) t <=> set (rc_facts t) SUBSET set (rc_facts u)
Proof
  simp[rc_supported_def,pa_source_store_def,SUBSET_DEF,FORALL_PROD]
QED

Theorem pa_transfer:
  rc_infer J G t = SOME A ==>
  (rc_infer dest G t = SOME A <=>
    !r q p. (r,q,p) IN SND (pa_image t) ==> dest r q p)
Proof
  simp[pa_image_def,rc_infer_exact] >> metis_tac[rc_retype_at_cut,rc_supported_def]
QED

Theorem pa_indistinguishable_stores:
  rc_infer J G t = SOME A /\ rc_infer J G u = SOME A ==>
  ((!dest. (rc_infer dest G t = SOME A <=> rc_infer dest G u = SOME A)) <=>
    set (rc_facts t) = set (rc_facts u))
Proof
  simp[rc_infer_exact] >> strip_tac >>
  `!dest. (rc_has dest G t A <=> rc_supported dest t) /\
       (rc_has dest G u A <=> rc_supported dest u)` by metis_tac[rc_retype_at_cut] >>
  asm_rewrite_tac[] >> eq_tac
  >- (strip_tac >> irule SUBSET_ANTISYM >>
      metis_tac[pa_source_least,pa_supported_at_source])
  >> rw[rc_supported_def,EXTENSION] >> metis_tac[]
QED

(* Equality of our summary is fully characterized by the specified
   observations, universally over destination admission relations. *)
Theorem pa_full_abstraction:
  rc_infer J G t = SOME A /\ rc_infer J G u = SOME A ==>
  (pa_image t = pa_image u <=>
   pr_eq t u /\ (!dest. (rc_infer dest G t = SOME A <=> rc_infer dest G u = SOME A)))
Proof
  simp[pa_image_def,pr_eq_iff_normal] >> metis_tac[pa_indistinguishable_stores]
QED

(* A cut can revoke a premise discarded by beta. Consequently no
   predicate of the beta class alone computes all destination decisions. *)
Theorem pa_beta_cannot_decide_regraft:
  J r q p /\ ~dest r q p ==>
   ~?keep. !t. rc_infer J [] t = SOME RNat ==>
        (rc_infer dest [] t = SOME RNat <=> keep (pr_normal t))
Proof
  strip_tac >> strip_tac >>
  first_x_assum (fn th => mp_tac (Q.SPEC `RLit 0` th) >>
                          mp_tac (Q.SPEC `RLet (RKnown r q p) (RLit 0)` th)) >>
  simp[rc_infer_def,pr_normal_def]
QED

(* The public checker also validates the captured telescope and result
   type. A redundant source obligation may already be imposed by either. *)
Definition pa_tyfacts_def[simp]:
  pa_tyfacts RNat = [] /\ pa_tyfacts (RGround r q) = rc_facts r ++ rc_facts q
End
Definition pa_ctxfacts_def[simp]:
  pa_ctxfacts [] = [] /\ pa_ctxfacts (A::G) = pa_tyfacts A ++ pa_ctxfacts G
End
Definition pa_manifest_def:
  pa_manifest G t A = pa_ctxfacts G ++ pa_tyfacts A ++ rc_facts t
End

Theorem pa_supported_list:
  rc_supported (rc_admits facts) t <=> set (rc_facts t) SUBSET set facts
Proof
  simp[rc_supported_def,rc_admits_def,SUBSET_DEF,FORALL_PROD]
QED

Theorem pa_ty_transfer:
  rc_wft J G A ==>
  (rc_wft (rc_admits facts) G A <=> set (pa_tyfacts A) SUBSET set facts)
Proof
  Cases_on `A` >> simp[] >> metis_tac[rc_retype_at_cut,pa_supported_list]
QED

Theorem pa_ctx_transfer:
  !G. rc_wfctx J G ==>
    (rc_wfctx (rc_admits facts) G <=> set (pa_ctxfacts G) SUBSET set facts)
Proof
  Induct >> simp[] >> metis_tac[pa_ty_transfer]
QED

Theorem pa_decide_transfer:
  rc_decide old G t A ==>
   (rc_decide fresh G t A <=> set (pa_manifest G t A) SUBSET set fresh)
Proof
  simp[rc_decide_exact,pa_manifest_def] >>
  metis_tac[rc_retype_at_cut,pa_supported_list,pa_ctx_transfer,pa_ty_transfer]
QED

Theorem pa_checker_full_abstraction:
  rc_decide old G t A /\ rc_decide old G u A ==>
  ((pr_normal t,set (pa_manifest G t A)) = (pr_normal u,set (pa_manifest G u A)) <=>
   pr_eq t u /\ (!fresh. rc_decide fresh G t A <=> rc_decide fresh G u A))
Proof
  simp[pr_eq_iff_normal] >> strip_tac >>
  `!fresh. (rc_decide fresh G t A <=> set (pa_manifest G t A) SUBSET set fresh) /\
           (rc_decide fresh G u A <=> set (pa_manifest G u A) SUBSET set fresh)`
      by metis_tac[pa_decide_transfer] >>
  asm_rewrite_tac[] >> metis_tac[SUBSET_ANTISYM,SUBSET_REFL]
QED

Theorem pa_args_transfer:
  !G args. rc_check_args J D G args ==>
    (rc_check_args (rc_admits fresh) D G args <=>
     set (FLAT (MAP rc_facts args)) SUBSET set fresh)
Proof
  Induct >> Cases_on `args` >> simp[rc_check_args_def,rc_infer_exact] >>
  metis_tac[rc_retype_at_cut,pa_supported_list]
QED

Theorem pa_inst_transfer:
  rc_inst_check old D G args t A B ==>
  (rc_inst_check fresh D G args t A B <=>
   set (pa_manifest G t A ++ pa_ctxfacts D ++ FLAT (MAP rc_facts args)) SUBSET set fresh)
Proof
  simp[rc_inst_check_def,rc_context_check_exact] >>
  metis_tac[pa_decide_transfer,pa_ctx_transfer,pa_args_transfer]
QED

Theorem pa_run_recheck[local]:
  rc_run_inst old D G args t A B = [1;v] /\
  (rc_inst_check fresh D G args t A B <=> ok) ==>
  rc_run_inst fresh D G args t A B = if ok then [1;v] else [0]
Proof
  Cases_on `ok` >> simp[]
  >- metis_tac[rc_run_inst_exact]
  >> strip_tac >> simp[rc_run_inst_def]
QED

Theorem pa_run_transfer:
  rc_run_inst old D G args t A B = [1;v] ==>
   rc_run_inst fresh D G args t A B =
    if set (pa_manifest G t A ++ pa_ctxfacts D ++ FLAT (MAP rc_facts args)) SUBSET set fresh
    then [1;v] else [0]
Proof
  strip_tac >> irule pa_run_recheck >> metis_tac[pa_inst_transfer,rc_run_inst_exact]
QED

val _ = List.app (fn (n,th) => if null (hyp th) then () else raise Fail n)
                 (DB.thms "presentationAdmission");
