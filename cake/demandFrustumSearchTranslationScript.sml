Theory demandFrustumSearchTranslation
Ancestors generativeDemandTranslation demandFrustum generativeDemandCutEquivalence generativeDemandEquivalence
          generativeDemandProgress generativeDemandCut generativeDemand
          dependentCoordinateStrategy dependentRepairSupport ml_translator
Libs preamble ml_translatorLib

val _ = translation_extends "generativeDemandTranslation";
val _ = use_full_type_names := false;
val _ = List.app (ignore o translate o REWRITE_RULE [ml_translatorTheory.MEMBER_INTRO])
  [gd_event_bound_def, gd_remaining_def, gde_events_def, gde_pick_def, gde_front_def,
   gde_search_def, gde_distinguish_def, gd_complete_grants_def, drs_subsets_def, dcs_first_def,
   gdce_cuts_def, gdce_prepare_def, gdce_restore_def, gdce_at_def, gdce_all_def,
   gd_active_def, gdv_visible_def, gdv_separate_def, optionTheory.IS_NONE_DEF, gdv_same_def,
   gdv_valid_def, gdv_compare_def];
