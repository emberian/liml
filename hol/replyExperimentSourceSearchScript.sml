Theory replyExperimentSourceSearch
Ancestors replyExperimentMinimal replyExperimentSearch replyExperimentDepth
          replyExperimentRound replyExperimentPolicy replyAdaptive
          replyProtocolObservation list pair pred_set

(* Quote the future of each source at its own pinned history. The caller
   supplies the send dialect and the two current cuts. The residual source
   bound is computed from the pair and needs no experiment-length input. *)
Definition res_source_shortest_def:
  res_source_shortest alphabet G vs p past xs fs H ws q other ys gs =
    res_shortest (red_bound G vs p past xs H ws q other ys) alphabet
      (λmore. rpo_describe G vs p (past ++ more)) xs fs
      (λmore. rpo_describe H ws q (other ++ more)) ys gs
End

Triviality res_source_view:
  rex_view (λmore. rpo_describe G vs p (past ++ more)) = rpa_pin G vs p past
Proof simp[FUN_EQ_THM,FORALL_PROD,rex_view_def,rpa_pin_def]
QED

Theorem res_source_none:
  res_source_shortest alphabet G vs p past xs fs H ws q other ys gs = NONE <=>
  !ms. EVERY (res_allowed alphabet) ms ==>
    rpa_trace (rpa_pin G vs p past) (xs,fs) ms =
    rpa_trace (rpa_pin H ws q other) (ys,gs) ms
Proof simp[res_source_shortest_def,res_shortest_none,res_source_view,red_complete]
QED

Theorem res_source_policies:
  res_source_shortest alphabet G vs p past xs fs H ws q other ys gs = NONE <=>
  !plan hist. EVERY (λchoose. !seen. res_allowed alphabet (choose seen)) plan ==>
    rpa_play (rpa_pin G vs p past) (xs,fs) hist plan =
    rpa_play (rpa_pin H ws q other) (ys,gs) hist plan
Proof simp[res_source_shortest_def,res_shortest_none,res_source_view,red_policies]
QED

Theorem res_source_witness =
  res_shortest_script |> Q.INST [
    `cap` |-> `red_bound G vs p past xs H ws q other ys`,
    `d` |-> `λmore. rpo_describe G vs p (past ++ more)`,
    `e` |-> `λmore. rpo_describe H ws q (other ++ more)`]
  |> REWRITE_RULE [GSYM res_source_shortest_def,res_witness_def,res_source_view]

Theorem res_source_adaptive_minimum =
  res_shortest_adaptive |> Q.INST [
    `cap` |-> `red_bound G vs p past xs H ws q other ys`,
    `d` |-> `λmore. rpo_describe G vs p (past ++ more)`,
    `e` |-> `λmore. rpo_describe H ws q (other ++ more)`]
  |> REWRITE_RULE [GSYM res_source_shortest_def,res_source_view]
