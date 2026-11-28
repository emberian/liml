Theory chartSafetyArenaTranslation
Ancestors chartSafetyArena chartSafetyFramesTranslation ml_translator list
Libs preamble ml_translatorLib

val _ = translation_extends "chartSafetyFramesTranslation";
val _ = use_full_type_names := false;

val _ = List.app (ignore o translate o REWRITE_RULE [ml_translatorTheory.MEMBER_INTRO]) [
  cg_kind_def, cg_safe_def, cg_moves_def, cg_consent_def, cg_targets_def,
  cg_src_def, cg_dst_def, cg_nth_def, cg_width_def, cg_states_def,
  cg_row_edges_def, cg_edges_def, cg_node_ok_def, cg_perm_ok_def,
  cg_transfer_def, cg_row_ok_def, cg_generator_ok_def, cg_wellformed_def
];
