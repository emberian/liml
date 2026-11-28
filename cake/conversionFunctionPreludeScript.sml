Theory conversionFunctionPrelude
Ancestors
  std_prelude ml_translator natFrames capsuleWords conversionScriptRows
  list option pair
Libs
  preamble ml_translatorLib

(* A stand-alone CakeML program. Its translation state only contains the
   standard prelude and functions reachable from portable application. *)
val _ = translation_extends "std_prelude";
val _ = use_full_type_names := false;

val _ = List.app (ignore o translate) [
  optionTheory.OPTION_MAP_DEF, optionTheory.OPTION_BIND_def,
  listTheory.MAP, listTheory.LENGTH, listTheory.APPEND, listTheory.FLAT,
  listTheory.EVERY_DEF, listTheory.oEL_def,
  natFramesTheory.take_fields_def,
  capsuleWordsTheory.oi_read_rows_def, capsuleWordsTheory.oi_read_block_def,
  conversionScriptRowsTheory.csw_block_def, conversionScriptRowsTheory.csw_get_block_def,
  conversionScriptRowsTheory.csw_batch_def, conversionScriptRowsTheory.csw_get_batch_def,
  conversionScriptRowsTheory.csw_phase_def, conversionScriptRowsTheory.csw_phase_num_def
];
