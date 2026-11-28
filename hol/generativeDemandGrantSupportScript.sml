Theory generativeDemandGrantSupport
Ancestors generativeDemandProgress generativeDemandTyping generativeDemandCut
          generativeDemand dependentFrameDemand rich_list list pair

(* Even malformed input has finite grant support. Once replay reaches a
   refusal, every suffix consumes no additional grants. *)
Definition gd_supported_state_def:
  gd_supported_state s <=> (gd_active s ==> gd_admitted s /\ gd_site s <= 1)
End
Theorem gd_start_supported:
  gd_supported_state (gd_start rows home tree)
Proof simp[gd_supported_state_def,gd_start_site,gd_start_admitted_when_active]
QED
Theorem gd_replay_supported:
  gd_supported_state s ==> gd_supported_state (gd_replay g s es)
Proof
  simp[gd_supported_state_def] >>
  metis_tac[gd_replay_active_origin,gd_replay_residual,gd_replay_site]
QED
Theorem gd_step_supported:
  gd_supported_state s ==> gd_supported_state (gd_step g s e)
Proof metis_tac[gd_replay_singleton,gd_replay_supported]
QED
Theorem gd_required_supported:
  gd_supported_state s ==> EVERY (\r. MEM r gd_complete_grants) (gd_required s e)
Proof
  simp[EVERY_MEM,gd_required_read,gd_supported_state_def] >>
  rpt strip_tac >> gvs[gd_active_def,gd_admitted_def,gd_site_def,gd_complete_grants_member]
QED
Theorem gd_transcript_supported:
  !es s. gd_supported_state s ==>
    EVERY (\r. MEM r gd_complete_grants) (SND (gd_transcript s es))
Proof
  Induct >> simp[gd_transcript_def,LET_THM] >>
  metis_tac[gd_required_supported,gd_step_supported]
QED
Theorem gd_replay_supported_projection:
  gd_supported_state s ==>
  gd_replay (FILTER (\f. MEM f g) gd_complete_grants) s es = gd_replay g s es
Proof
  strip_tac >>
  `EVERY (\r. MEM r gd_complete_grants) (SND (gd_transcript s es))`
    by metis_tac[gd_transcript_supported] >>
  simp[gd_replay_transcript,EVERY_MEM,MEM_FILTER] >> fs[EVERY_MEM]
QED
Theorem gd_replay_project_grants:
  gd_replay (FILTER (\f. MEM f g) gd_complete_grants) (gd_start rows home tree) es =
  gd_replay g (gd_start rows home tree) es
Proof simp[gd_replay_supported_projection,gd_start_supported]
QED
Theorem gd_quote_project_grants:
  gd_quote (FILTER (\f. MEM f g) gd_complete_grants) (gd_start rows home tree) es =
  gd_quote g (gd_start rows home tree) es
Proof
  mp_tac (Q.SPECL [`es`,`gd_start rows home tree`] gd_transcript_supported) >>
  simp[gd_start_supported,gd_quote_def,df_missing_def,FILTER_EQ,MEM_FILTER,MEM_nub,EVERY_MEM] >>
  metis_tac[]
QED
