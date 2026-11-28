Theory sectionViewService
Ancestors sectionViewExecution sectionViewInstall sectionViewInstallWire sectionViewWire
  sectionDisclosureGrant sectionDisclosureBit sectionDisclosureInterface
  sectionDisclosureObservations wordWorkerResult ml_translator exportEncoding
Libs preamble ml_translatorLib

val _ = translation_extends "sectionViewExecution";
val _ = use_full_type_names := false;

val _ = List.app (ignore o translate o REWRITE_RULE [ml_translatorTheory.MEMBER_INTRO]) [
  listTheory.mapPartial_def, sdb_signs_def, sdb_reading_def, sdc_bit_def,
  sdc_holds_def, sdc_handle_def, svi_lengths_def, svi_class_def, svi_consistent_def,
  svi_valid_def, svi_path_def, svi_project_def, svw_put_handle_def, svw_put_row_def,
  svi_get_bit_def, svi_get_origin_def, svi_get_body_def, svi_decode_def, svi_reply_def,
  svi_service_def
];

Definition svq_service_def:
  svq_service [] = svw_service [] /\
  svq_service (n::xs) =
    if n = 2 then svi_service (n::xs) else svw_service (n::xs)
End

val _ = next_ml_names := ["svq_service"];
val service_cert = translate svq_service_def;
val _ = if null (hyp service_cert) andalso aconv (concl service_cert)
  “(LIST_TYPE NUM --> LIST_TYPE NUM) svq_service svq_service_v”
  then () else raise Fail "section view service acquired a calling precondition";
Theorem svq_execution = MATCH_MP word_worker_exact service_cert

Theorem svq_native_handshake:
  AppReturns (LIST_TYPE NUM [0]) svq_service_v (LIST_TYPE NUM [39;1])
Proof simp[svq_execution,svq_service_def,svw_handshake]
QED

Theorem svq_read_branch:
  svq_service (svw_packet rows q) = svw_service (svw_packet rows q)
Proof simp[svw_packet_def,svq_service_def]
QED

Theorem svq_install_branch:
  svq_service (svi_packet name rd sel rows origin hops) =
    svi_service (svi_packet name rd sel rows origin hops)
Proof simp[svi_packet_def,svq_service_def]
QED

Theorem svq_native_query:
  svw_wf rows ==>
  (AppReturns (LIST_TYPE NUM (svw_packet rows q)) svq_service_v (LIST_TYPE NUM out) <=>
   svw_answer (sd_read rows q) = out)
Proof simp[svq_execution,svq_read_branch,svw_execute]
QED

Theorem svq_native_install:
  svi_valid rows hops /\ (sel \/ rows = []) ==>
  (AppReturns (LIST_TYPE NUM (svi_packet name rd sel rows origin hops)) svq_service_v
      (LIST_TYPE NUM out) <=> svi_reply (svi_project name rd sel rows origin hops) = out)
Proof pure_rewrite_tac[svq_execution,svq_install_branch] >> metis_tac[svi_execute]
QED

Theorem svq_native_release:
  svi_valid rows hops /\ (sel \/ rows = []) /\
  classes point = svi_class sel rows /\ svi_archive rows paths ==>
  (AppReturns (LIST_TYPE NUM (svi_packet name rd sel rows origin hops)) svq_service_v
      (LIST_TYPE NUM out) <=>
   svi_reply (sdc_emit classes paths
     (SDGrant name point rd origin (MAP svi_grant_hop hops))) = out)
Proof metis_tac[svq_native_install,svi_project_emit]
QED

Theorem svq_native_observations:
  svw_wf left /\ svw_wf right ==>
  ((!q. sdi_installed methods q ==>
    ?out. AppReturns (LIST_TYPE NUM (svw_packet left q)) svq_service_v (LIST_TYPE NUM out) /\
          AppReturns (LIST_TYPE NUM (svw_packet right q)) svq_service_v (LIST_TYPE NUM out)) <=>
   sdo_fields methods left right)
Proof
  pure_rewrite_tac[svq_execution,svq_read_branch] >>
  metis_tac[REWRITE_RULE [svw_execution] svw_native_observations]
QED

val program_state = get_ml_prog_state () |> ml_progLib.clean_state |> ml_progLib.remove_snocs;
Definition svq_ast_def:
  svq_ast = ^(ml_progLib.get_prog program_state)
End
Theorem svq_declarations =
  ml_progLib.get_Decls_thm program_state |> PURE_REWRITE_RULE [GSYM svq_ast_def]
Theorem svq_parser_roundtrip = Q.INST [`ds` |-> `svq_ast`] serialize_kernel_roundtrip
val env = List.nth (snd (strip_comb (concl svq_declarations)), 3);
Theorem svq_lookup = ml_progLib.nsLookup_conv “nsLookup ^env.v (Short «svq_service»)”
