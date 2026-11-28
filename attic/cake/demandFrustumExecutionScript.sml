Theory demandFrustumExecution
Ancestors demandFrustumTranslation demandFrustumWire demandFrustumDiagnostic demandFrustum
          demandFrustumPartition generativeDemandTranslation generativeDemandWire
          generativeFrameWire interactionResidentParts ml_translator list pair option
Libs preamble

Theorem gdv_preserves_services:
  opn <> 7 /\ opn <> 8 ==>
  (AppReturns (LIST_TYPE NUM (opn::words)) gdv_wire_v (LIST_TYPE NUM out) <=>
   AppReturns (LIST_TYPE NUM (opn::words)) gdw_wire_v (LIST_TYPE NUM out))
Proof simp[gdv_returns_exact,gdw_returns_exact,gdv_old]
QED

(* Guarded comparison sees the public five-word observation of each reopened
   image. Bytes carrying the suspended graph may differ between equivalent runs. *)
Definition gdv_reopen_def:
  gdv_reopen fs im es = 4::(gfw_put_rows fs ++ gdw_put_image (gdv_guard im es))
End

Theorem gdv_visible_native:
  AppReturns (LIST_TYPE NUM (gdv_reopen fs im es)) gdv_wire_v (LIST_TYPE NUM out) ==>
  TAKE 5 out = gdv_visible fs im es
Proof simp[gdv_returns_exact,gdv_reopen_def,gdv_observation_is_header,gdv_old]
QED

Theorem gdv_native_equivalent:
  AppReturns (LIST_TYPE NUM (7::gdv_put_pair (mode,l,r))) gdv_wire_v (LIST_TYPE NUM [10]) <=>
  gdv_valid l /\ gdv_valid r /\
  !fs es u v. gdv_allowed mode fs /\
    AppReturns (LIST_TYPE NUM (gdv_reopen fs l es)) gdv_wire_v (LIST_TYPE NUM u) /\
    AppReturns (LIST_TYPE NUM (gdv_reopen fs r es)) gdv_wire_v (LIST_TYPE NUM v) ==>
    TAKE 5 u = TAKE 5 v
Proof
  simp[gdv_returns_exact,gdv_dispatch_pair,gdv_yes,gdv_exact,gdv_reopen_def,
       gdv_observation_is_header,gdv_old]
QED

(* The installation that witnesses a difference may revoke a historical read.
   The suffix is shortest at the reported installation, including length zero. *)
Theorem gdv_native_diagnostic:
  AppReturns (LIST_TYPE NUM (7::gdv_put_pair (mode,l,r))) gdv_wire_v (LIST_TYPE NUM report) /\
  gdv_hint report = SOME (fs,es,u,v) ==>
    gdv_allowed mode fs /\ u <> v /\
    (!a b. AppReturns (LIST_TYPE NUM (gdv_reopen fs l es)) gdv_wire_v (LIST_TYPE NUM a) /\
           AppReturns (LIST_TYPE NUM (gdv_reopen fs r es)) gdv_wire_v (LIST_TYPE NUM b) ==>
           TAKE 5 a = u /\ TAKE 5 b = v) /\
    (!suffix a b.
       AppReturns (LIST_TYPE NUM (gdv_reopen fs l suffix)) gdv_wire_v (LIST_TYPE NUM a) /\
       AppReturns (LIST_TYPE NUM (gdv_reopen fs r suffix)) gdv_wire_v (LIST_TYPE NUM b) /\
       TAKE 5 a <> TAKE 5 b ==> LENGTH es <= LENGTH suffix)
Proof
  strip_tac >>
  `gdv_compare mode l r = report` by fs[gdv_returns_exact,gdv_dispatch_pair] >>
  `gdv_separate mode l r = SOME (fs,es) /\
   u = gdv_visible fs l es /\ v = gdv_visible fs r es`
    by (irule gdv_hint_fields >> simp[]) >>
  drule gdv_witness >> strip_tac >> asm_rewrite_tac[] >>
  conj_tac
  >- (rpt strip_tac >> imp_res_tac gdv_visible_native >> gvs[]) >>
  rpt strip_tac >> irule gdv_witness_minimum >>
  qexistsl_tac [`fs`,`l`,`mode`,`r`] >> simp[] >>
  imp_res_tac gdv_visible_native >> gvs[]
QED

Triviality gdv_equiv:
  dcp_equiv_on (gdv_same mode) images
Proof rw[dcp_equiv_on_def,gdv_exact] >> metis_tac[]
QED

Definition gdv_plan_words_def:
  gdv_plan_words (kept,reps) =
    12::iwr_pair (iwr_list iwr_word) (iwr_list iwr_word) (kept,reps)
End

Triviality gdv_plan_inj:
  gdv_plan_words pair1 = gdv_plan_words pair2 <=> pair1 = pair2
Proof
  Cases_on `pair1` >> Cases_on `pair2` >> simp[gdv_plan_words_def] >>
  `ird_exact (ird_pair (ird_list ird_word) (ird_list ird_word))
             (iwr_pair (iwr_list iwr_word) (iwr_list iwr_word))` by
    simp[ird_pair_exact,ird_list_exact,ird_word_exact] >>
  metis_tac[ird_exact_def,APPEND_NIL,optionTheory.SOME_11,pairTheory.PAIR_EQ]
QED

Theorem gdv_native_plan:
  AppReturns (LIST_TYPE NUM (8::gdv_put_batch (mode,images))) gdv_wire_v
    (LIST_TYPE NUM (gdv_plan_words (kept,reps))) <=>
  EVERY gdv_valid images /\ dcp_plan (gdv_same mode) images = (kept,reps)
Proof
  simp[gdv_returns_exact,gdv_dispatch_batch,gdv_cull_def] >>
  Cases_on `EVERY gdv_valid images` >> simp[] >>
  Cases_on `dcp_plan (gdv_same mode) images` >> simp[]
  >- (`12::(iwr_list iwr_word q ++ iwr_list iwr_word r) = gdv_plan_words (q,r)`
        by simp[gdv_plan_words_def,iwr_pair_def] >> simp[gdv_plan_inj]) >>
  simp[gdv_plan_words_def]
QED

Theorem gdv_native_plan_kernel:
  AppReturns (LIST_TYPE NUM (8::gdv_put_batch (mode,images))) gdv_wire_v
     (LIST_TYPE NUM (gdv_plan_words (kept,reps))) /\ i < LENGTH images /\ j < LENGTH images ==>
  (EL i reps = EL j reps <=>
    !fs es. gdv_allowed mode fs ==>
      TAKE 5 (gdv_wire (gdv_reopen fs (EL i images) es)) =
      TAKE 5 (gdv_wire (gdv_reopen fs (EL j images) es)))
Proof
  simp[gdv_native_plan,gdv_reopen_def,gdv_old,GSYM gdv_observation_is_header,GSYM gdv_exact] >>
  metis_tac[dcp_plan_kernel,gdv_equiv]
QED

(* An externally supplied label on captured runs is safe to move to the
   displayed representatives exactly when no merged pair disagrees on it.
   Labels may take arbitrary HOL values, including observations or policy. *)
Theorem gdv_native_predicate_descent:
  AppReturns (LIST_TYPE NUM (8::gdv_put_batch (mode,images))) gdv_wire_v
    (LIST_TYPE NUM (gdv_plan_words (kept,reps))) ==>
  ((?f. !i. i < LENGTH images ==> label i = f (EL i reps)) <=>
    !i j. i < LENGTH images /\ j < LENGTH images /\
      (!fs es. gdv_allowed mode fs ==>
         gdv_visible fs (EL i images) es = gdv_visible fs (EL j images) es) ==>
      label i = label j)
Proof
  simp[gdv_native_plan,GSYM gdv_exact] >> metis_tac[dcp_plan_descent,gdv_equiv]
QED

Theorem gdv_native_minimal_cover:
  AppReturns (LIST_TYPE NUM (8::gdv_put_batch (mode,images))) gdv_wire_v
    (LIST_TYPE NUM (gdv_plan_words (kept,reps))) /\
  (!i. i < LENGTH images ==> ?j. MEM j cover /\ j < LENGTH images /\
    !fs es. gdv_allowed mode fs ==>
      gdv_visible fs (EL i images) es = gdv_visible fs (EL j images) es) ==>
  LENGTH kept <= LENGTH cover
Proof
  simp[gdv_native_plan,GSYM gdv_exact] >> metis_tac[dcp_plan_minimum,gdv_equiv]
QED
