Theory demandFrustum
Ancestors generativeDemandCutEquivalence generativeDemandEquivalence generativeDemandProgress
          generativeDemandWire generativeDemand generativeFrameWire list pair option

(* NONE quantifies over every fixed installation; SOME fs compares one.
   In either mode reopening charges the reads made BEFORE the archived cut. *)
Definition gdv_allowed_def:
  gdv_allowed mode fs <=> mode = NONE \/ mode = SOME fs
End
Definition gdv_visible_def:
  gdv_visible fs image events = gd_observe (gd_replay fs (gdw_run fs image) events)
End
Definition gdv_separate_def:
  gdv_separate NONE left right = gdce_all left right /\
  gdv_separate (SOME fs) left right =
    OPTION_MAP (λevents. (fs,events))
      (gde_distinguish fs (gdw_run fs left) (gdw_run fs right))
End
Definition gdv_same_def:
  gdv_same mode left right <=> IS_NONE (gdv_separate mode left right)
End
Definition gdv_valid_def:
  gdv_valid image <=> gd_active (gdw_run gd_complete_grants image)
End
Definition gdv_guard_def:
  gdv_guard image suffix =
    case image of (home,rows,history,code) => (home,rows,history ++ suffix,code)
End

Theorem gdv_replay_suffix:
  gdw_run fs (gdv_guard im es) = gd_replay fs (gdw_run fs im) es
Proof
  PairCases_on `im` >> simp[gdv_guard_def,gdw_run_def] >>
  CASE_TAC >> simp[gd_replay_append]
QED
Theorem gdv_observation_is_header:
  gdv_visible fs im es = TAKE 5 (gdw_wire (4::(gfw_put_rows fs ++ gdw_put_image (gdv_guard im es))))
Proof
  simp[gdw_open_words,gdv_replay_suffix,gdv_visible_def] >>
  Cases_on `gd_replay fs (gdw_run fs im) es` >> simp[gdw_emit_def,gdw_pending_def,gd_observe_def]
QED

Theorem gdv_exact:
  gdv_same mode left right <=>
  !fs es. gdv_allowed mode fs ==> gdv_visible fs left es = gdv_visible fs right es
Proof
  Cases_on `mode` >> simp[gdv_same_def,gdv_separate_def,gdv_allowed_def,gdv_visible_def,
                           gdce_all_none,gde_distinguish_none,optionTheory.IS_NONE_EQ_NONE] >>
  metis_tac[]
QED

Theorem gdv_witness:
  gdv_separate mode left right = SOME (fs,events) ==>
    gdv_allowed mode fs /\ gdv_visible fs left events <> gdv_visible fs right events
Proof
  Cases_on `mode` >>
  simp[gdv_separate_def,gdv_allowed_def,gdv_visible_def,optionTheory.OPTION_MAP_EQ_SOME] >>
  metis_tac[gde_distinguish_sound,gdce_all_some]
QED

Theorem gdv_fixed_shortest:
  gdv_separate (SOME fs) left right = SOME (fs,events) /\
  gdv_visible fs left other <> gdv_visible fs right other ==> LENGTH events <= LENGTH other
Proof simp[gdv_separate_def,gdv_visible_def,optionTheory.OPTION_MAP_EQ_SOME] >>
  metis_tac[gde_distinguish_shortest]
QED

Definition gdv_compare_def:
  gdv_compare mode left right =
    if ~gdv_valid left \/ ~gdv_valid right then [0] else
    case gdv_separate mode left right of NONE => [10] | SOME (fs,events) =>
      11::(gfw_put_rows fs ++ gfw_put_rows events ++ iwr_list iwr_word (gdv_visible fs left events) ++
            iwr_list iwr_word (gdv_visible fs right events))
End
