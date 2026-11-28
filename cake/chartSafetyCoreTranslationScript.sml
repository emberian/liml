Theory chartSafetyCoreTranslation
Ancestors chartSafetyArenaTranslation chartSafetyFixpoint chartSafetyRank
          chartSafetyOrbit chartSafetyLedger ml_translator list rich_list option
Libs preamble ml_translatorLib

val _ = translation_extends "chartSafetyArenaTranslation";
val _ = use_full_type_names := false;

(* A round visits every numbered state exactly once. Using the total
   option lookup here also gives the standalone worker a closed certificate. *)
Theorem cs_step_lookup:
  cs_step arena region =
    FILTER (λi. case oEL i arena of NONE => F | SOME nodeValue => cs_accept region nodeValue)
           (COUNT_LIST (LENGTH arena))
Proof
  rw[cs_step_def,rich_listTheory.FILTER_EQ,MEM_COUNT_LIST] >> simp[oEL_THM]
QED

Triviality cs_map_suc:
  OPTION_MAP SUC answer = OPTION_MAP (λi. i + 1) answer
Proof Cases_on `answer` >> simp[arithmeticTheory.ADD1]
QED

val _ = List.app (ignore o translate o REWRITE_RULE [ml_translatorTheory.MEMBER_INTRO]) [
  cs_guard_def, cs_accept_def, cs_step_lookup, cs_round_def, cs_solve_def,
  cs_pick_def, optionTheory.OPTION_MAP_DEF, REWRITE_RULE [cs_map_suc] cs_first_def, cs_rank_def,
  optionTheory.IS_SOME_DEF, listTheory.MAP2_DEF, rich_listTheory.REPLICATE,
  csl_ids_def, csl_stamp_def, csl_run_def, cs_run_ledger_def, cs_ranks_def,
  csl_losses_def, cs_ledger_def, cso_peel_def
];

val _ = translate_no_ind (REWRITE_RULE [ml_translatorTheory.MEMBER_INTRO] cso_search_def);
Theorem csw_orbit_induction[local]:
  cso_search_ind (:'a)
Proof
  once_rewrite_tac [fetch "-" "cso_search_ind_def"] >>
  gen_tac >> strip_tac >> ho_match_mp_tac chartSafetyOrbitTheory.cso_search_ind >>
  rpt strip_tac >> last_x_assum irule >>
  simp[GSYM (List.last (CONJUNCTS ml_translatorTheory.MEMBER_INTRO))] >> metis_tac[]
QED
val _ = update_precondition csw_orbit_induction;

val _ = List.app (ignore o translate) [cso_orbit_def, cso_fixed_def, cso_coherent_def];

