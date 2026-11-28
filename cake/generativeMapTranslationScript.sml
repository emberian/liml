Theory generativeMapTranslation
Ancestors generativePortGrowthTranslation generativeMapWire generativeMap generativeFrameWire
          generativeFrame wordWorkerResult exportEncoding ml_translator
Libs preamble ml_translatorLib

val _ = translation_extends "generativePortGrowthTranslation";
val _ = use_full_type_names := false;

val _ = List.app (ignore o translate o REWRITE_RULE [ml_translatorTheory.MEMBER_INTRO])
 [gms_index_def,gms_lift_def,gms_owner_def,gms_aligned_def,gms_fits_def,
  gms_reindex_def,gms_specialize_def,gms_audit_def,gms_get_cut_def,gms_put_cut_def,
  gms_emit_def,gms_wire_def];

Definition gms_service_def:
  gms_service (10::words) = gms_wire words /\
  gms_service other = gpg_service other
End
val _ = next_ml_names := ["gms_service"];
val cert = translate gms_service_def;
Theorem gms_returns_exact = MATCH_MP word_worker_exact cert

Theorem gms_native_exact:
  AppReturns (LIST_TYPE NUM (10::words)) gms_service_v (LIST_TYPE NUM (gms_wire words))
Proof simp[gms_returns_exact,gms_service_def]
QED
Theorem gms_previous_exact:
  op <> 10 ==> gms_service (op::words) = gpg_service (op::words)
Proof rw[gms_service_def]
QED

val state = get_ml_prog_state () |> ml_progLib.clean_state |> ml_progLib.remove_snocs;
Definition gms_ast_def:
  gms_ast = ^(ml_progLib.get_prog state)
End
Theorem gms_declarations =
  ml_progLib.get_Decls_thm state |> PURE_REWRITE_RULE [GSYM gms_ast_def]
Theorem gms_parse_roundtrip = Q.INST [`ds` |-> `gms_ast`] serialize_kernel_roundtrip
val env = List.nth (snd (strip_comb (concl gms_declarations)), 3);
Theorem gms_lookup = ml_progLib.nsLookup_conv “nsLookup ^env.v (Short «gms_service»)”
