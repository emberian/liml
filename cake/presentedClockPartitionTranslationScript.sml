Theory presentedClockPartitionTranslation
Ancestors
  chartSafetyArena chartSafetyArenaTranslation presentedClockPartitionWords presentedClockPartitionRows
  presentedClockPermutation presentedClockPartition presentedClockPartitionClosure
  presentedClockDeductions presentedClockComponents presentedClockObservation indexedLists
  ml_translator
Libs preamble ml_translatorLib

val _ = translation_extends "chartSafetyArenaTranslation";
val _ = use_full_type_names := false;

(* All table accesses have an executable default. The checker consults
   an entry only after verifying its ordinal or obtaining it from a parser. *)
Theorem pcp_ends_lookup[local]:
  pco_endpoints ps ns f g rs (PCOStep i x w reverse) =
  if i < LENGTH rs /\ MEM x ps /\ pco_legal ns w then
    let (u,v) = cg_nth ([],[]) rs i in
    if pco_legal ns u /\ pco_legal ns v then
      let a = pco_word f g (u ++ w) x; b = pco_word f g (v ++ w) x in
      SOME (if reverse then (b,a) else (a,b))
    else NONE
  else NONE
Proof
  rw[pco_endpoints_def,LET_THM,cg_nth_el] >>
  Cases_on `EL i rs` >> gvs[]
QED

Theorem pcp_join_lookup[local]:
  pcp_join (a,b) reps =
    if a < LENGTH reps /\ b < LENGTH reps then
      let u = cg_nth 0 reps a; v = cg_nth 0 reps b in
      MAP (pcp_replace (MAX u v) (MIN u v)) reps
    else reps
Proof rw[pcp_join_def,cg_nth_el]
QED

val closed_names = REWRITE_RULE [ml_translatorTheory.MEMBER_INTRO,
                                 GSYM rich_listTheory.COUNT_LIST_GENLIST];
val _ = List.app (ignore o translate o closed_names) [
  indexedListsTheory.findi_def, pcw_actions_def, pcw_inverses_def, pcw_forward_def,
  pco_letter_def, pco_legal_def, pco_word_def, pcp_ends_lookup,
  listTheory.FOLDL, pcp_replace_def, pcp_join_lookup, pcp_components_def
];

Theorem pcp_edge_lookup[local]:
  pcp_edge ps ns f g rs done (PCPSeed i x) =
    pco_endpoints ps ns f g rs (PCOStep i x [] F) /\
  pcp_edge ps ns f g rs done (PCPSuffix i s) =
    if i < LENGTH done /\ MEM (SND s) ns then
      let (x,y) = cg_nth (0,0) done i in
      SOME (pco_letter f g s x,pco_letter f g s y)
    else NONE
Proof rw[pcp_edge_def,cg_nth_el]
QED

Theorem pcp_label_lookup[local]:
  pcp_label reps x = if x < LENGTH reps then cg_nth 0 reps x else x
Proof rw[pcp_label_def,cg_nth_el]
QED

val _ = List.app (ignore o translate o closed_names) [
  pcp_edge_lookup, pcp_edges_def, pcp_label_lookup, pcp_letter_ok_def,
  pcp_closed_def, pcp_prepared_def, pcp_check_def,
  pcw_sign_def, pcw_relations_def, pcw_legal_def, pcw_row_def, pcw_rows_def
];

val _ = next_ml_names := ["pcp_words_check"];
val check_cert = translate (closed_names pcp_words_check_def);
val _ = if null (hyp check_cert) andalso aconv (concl check_cert)
  “(NUM --> LIST_TYPE (LIST_TYPE NUM) -->
    LIST_TYPE (PAIR_TYPE (LIST_TYPE NUM) (LIST_TYPE NUM)) --> LIST_TYPE NUM -->
    LIST_TYPE (LIST_TYPE NUM) --> BOOL) pcp_words_check pcp_words_check_v”
  then () else raise Fail "clock partition checker acquired a calling precondition";
Theorem pcp_words_certificate = check_cert

(* Apply the five arguments to the generated ML closures in order. The
   returned boolean describes exactly the checked partition of this action. *)
Theorem pcp_words_returns_exact =
  BETA_RULE (REWRITE_RULE [Arrow_def] check_cert)
  |> REWRITE_RULE [pcp_words_exact]
