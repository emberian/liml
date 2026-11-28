Theory dependentCoordinateRepair
Ancestors
  dependentCoordinateDescent continuationDiscriminator dependentCoordinateProgram
  list option pair arithmetic

(* The extra information is a local number. The receiver sees this number
   and the advertised document. The sender computes the number from the
   original document, including whichever history its continuation reads. *)
Definition dcr_tag_def:
  dcr_tag roster source view obs =
    dcc_compile roster source (λr. SOME (cdi_label roster view obs r))
End

Definition dcr_target_def:
  dcr_target roster view obs =
    dcc_compile roster (λr. [cdi_label roster view obs r] :: view r) obs
End

Theorem dcr_tagged:
  dcc_descends roster source view /\ dcc_descends roster source obs ==>
  !r. MEM r roster ==> dcp_eval (dcr_tag roster source view obs) (source r) =
    SOME (cdi_label roster view obs r)
Proof
  simp[dcr_tag_def,GSYM dcc_internal_descent,dcc_descends_def,cdi_label_def] >>
  metis_tac[]
QED

Theorem dcr_resolved:
  MEM r roster ==>
  dcp_eval (dcr_target roster view obs) ([cdi_label roster view obs r] :: view r) = obs r
Proof
  `dcc_descends roster (λs. [cdi_label roster view obs s] :: view s) obs`
    by (simp[dcc_descends_def] >> metis_tac[cdi_refined_exact,PAIR_EQ]) >>
  drule (iffLR dcc_internal_descent) >> simp[dcr_target_def]
QED

Definition dcr_codes_def:
  dcr_codes roster source view obs here n enc dec <=>
    !r. MEM r roster ==> ?id.
      dcp_eval enc (source r) = SOME id /\
      dcp_eval dec ([id] :: view r) = obs r /\ (view r = here ==> id < n)
End

Triviality dcr_lower:
  dcr_codes roster source view obs here n enc dec ==>
  ?key. cdi_adequate roster view obs key /\
        !r. MEM r roster /\ view r = here ==> key r < n
Proof
  simp[dcr_codes_def] >> strip_tac >> qexists_tac `λr. THE (dcp_eval enc (source r))` >>
  simp[cdi_adequate_def] >> conj_tac
  >- (rpt strip_tac >>
      first_x_assum (fn th =>
        mp_tac (Q.SPEC `r` th) >> mp_tac (Q.SPEC `r'` th)) >>
      simp[] >> rpt strip_tac >> gvs[] >> metis_tac[]) >>
  rpt strip_tac >> res_tac >> gvs[]
QED

Triviality dcr_label_bound:
  MEM r roster ==>
  cdi_label roster view obs r < LENGTH (cdi_values roster view obs (view r))
Proof
  strip_tac >>
  `cdi_label roster view obs r IN set
      (cdi_values roster view (cdi_label roster view obs) (view r))`
    by (simp[cdi_member] >> metis_tac[]) >>
  fs[cdi_exact_range] >> decide_tac
QED

(* The minimum is over actual authored encoder/decoder programs. Empty
   fibers take zero labels. The same numbers can be reused at different views. *)
Theorem dcr_internal_capacity:
  dcc_descends roster source view /\ dcc_descends roster source obs ==>
  ((?enc dec. dcr_codes roster source view obs here n enc dec) <=>
   LENGTH (cdi_values roster view obs here) <= n)
Proof
  strip_tac >> eq_tac >- metis_tac[dcr_lower,cdi_fits] >>
  strip_tac >>
  qexistsl_tac [`dcr_tag roster source view obs`,`dcr_target roster view obs`] >>
  simp[dcr_codes_def] >> rpt strip_tac >>
  qexists_tac `cdi_label roster view obs r` >>
  simp[dcr_tagged,dcr_resolved] >> strip_tac >> gvs[] >>
  metis_tac[dcr_label_bound,LESS_LESS_EQ_TRANS]
QED
