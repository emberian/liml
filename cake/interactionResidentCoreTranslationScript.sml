Theory interactionResidentCoreTranslation
Ancestors std_prelude ml_translator interactionResident alist list option
Libs preamble ml_translatorLib

val _ = translation_extends "std_prelude";
val _ = use_full_type_names := false;

val _ = List.app (ignore o translate) [
  ml_translatorTheory.MEMBER_def, optionTheory.OPTION_MAP_DEF,
  optionTheory.OPTION_BIND_def, optionTheory.IS_SOME_DEF,
  listTheory.MAP, listTheory.LENGTH, listTheory.APPEND, listTheory.FLAT,
  listTheory.EVERY_DEF, listTheory.oEL_def,
  REWRITE_RULE [ml_translatorTheory.MEMBER_INTRO] listTheory.ALL_DISTINCT,
  alistTheory.ALOOKUP_def,
  rr_signature_def, rr_name_def, rr_reply_def, rr_offer_def, rr_advance_def,
  rr_node_ok_def, rr_valid_def, rr_branch_def, rr_link_def, rr_mapped_def,
  rr_compatible_def, rr_row_def, rr_pair_ok_def, rr_compile_def,
  rr_mountable_def, rr_mount_def, rr_install_def
];
