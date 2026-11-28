Theory generativeFrameRosterTranslation
Ancestors generativeFrameServiceTranslation generativeFrameRosterWire
          generativeFrameRoster generativeFrameInquiry generativeFrameAdmission
          generativeFrameWire generativeFrame dependentFrameDemand wordWorkerResult exportEncoding ml_translator
Libs preamble ml_translatorLib

val _ = translation_extends "generativeFrameServiceTranslation";
val _ = use_full_type_names := false;
val _ = List.app (ignore o translate o REWRITE_RULE [ml_translatorTheory.MEMBER_INTRO])
  [gfr_reply_legs_def, gfr_manifest_def, gfr_quote_def, gfr_reason_def,
   gfr_blame_def, gfr_note_def, gfr_report_def, gfr_put_note_def, gfr_open_def];
val _ = next_ml_names := ["gfr_service"];
val cert = translate gfr_service_def;
Theorem gfr_returns_exact = MATCH_MP word_worker_exact cert

val state = get_ml_prog_state () |> ml_progLib.clean_state |> ml_progLib.remove_snocs;
Definition gfr_ast_def:
  gfr_ast = ^(ml_progLib.get_prog state)
End
Theorem gfr_declarations =
  ml_progLib.get_Decls_thm state |> PURE_REWRITE_RULE [GSYM gfr_ast_def]
Theorem gfr_parse_roundtrip = Q.INST [`ds` |-> `gfr_ast`] serialize_kernel_roundtrip
val env = List.nth (snd (strip_comb (concl gfr_declarations)), 3);
Theorem gfr_lookup = ml_progLib.nsLookup_conv “nsLookup ^env.v (Short «gfr_service»)”
