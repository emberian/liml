Theory chartSafetyFramesTranslation
Ancestors chartSafetyFrames interactionResidentParts interactionResidentWords rich_list list
          std_prelude ml_translator
Libs preamble ml_translatorLib

val _ = translation_extends "std_prelude";
val _ = use_full_type_names := false;

(* Shared primitives for finite traversal, ordinal lookup and the checked wire format. *)
val _ = List.app (ignore o translate) [
  ml_translatorTheory.MEMBER_def, listTheory.LENGTH, listTheory.MAP,
  listTheory.APPEND, listTheory.FLAT, listTheory.EVERY_DEF, listTheory.EXISTS_DEF,
  listTheory.FILTER, listTheory.FIND_thm, listTheory.oEL_def, listTheory.NULL,
  REWRITE_RULE [ml_translatorTheory.MEMBER_INTRO] listTheory.ALL_DISTINCT,
  rich_listTheory.COUNT_LIST_AUX_def, rich_listTheory.COUNT_LIST_compute,
  listTheory.GENLIST_AUX, listTheory.GENLIST_GENLIST_AUX, rich_listTheory.MAX_LIST_def,
  ird_word_def,iwr_word_def,ird_pair_def,iwr_pair_def,ird_many_def,ird_list_def,iwr_list_def,
  ird_bit_def,iwr_bit_def,csw_get_states_def,csw_get_charts_def,csw_get_cert_def,
  csw_put_cert_def,csw_dispatch_def
];
