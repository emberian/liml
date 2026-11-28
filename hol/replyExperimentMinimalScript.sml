Theory replyExperimentMinimal
Ancestors replyExperimentFirst replyExperimentSearch replyExperimentPolicy
          replyExperimentRound replyAdaptive list arithmetic option

(* A failed level certifies all cheaper scripts, including scripts containing
   arbitrarily many donations. The caller receives the original runnable
   tape from the first level which can distinguish the states. *)
Definition res_shortest_def:
  res_shortest cap alphabet d xs fs e ys gs =
    res_first cap (λn. res_search n alphabet d xs fs e ys gs)
End

Theorem res_shortest_none:
  res_shortest cap alphabet d xs fs e ys gs = NONE <=>
  res_agree alphabet cap (rex_view d) (xs,fs) (rex_view e) (ys,gs)
Proof
  simp[res_shortest_def,res_first_none,res_search_none] >>
  metis_tac[res_budget_mono,LESS_EQ_REFL]
QED

Theorem res_shortest_certificate:
  res_shortest cap alphabet d xs fs e ys gs = SOME ms ==>
  res_witness alphabet cap d xs fs e ys gs ms /\
  !n. n < rpa_sends ms ==>
    res_agree alphabet n (rex_view d) (xs,fs) (rex_view e) (ys,gs)
Proof
  simp[res_shortest_def,res_first_some,res_search_none] >> strip_tac >>
  drule res_search_sound >> simp[res_witness_def] >> rpt strip_tac >>
  metis_tac[LESS_EQ_TRANS,LESS_LESS_EQ_TRANS]
QED

Theorem res_shortest_script:
  res_shortest cap alphabet d xs fs e ys gs = SOME ms ==>
  res_witness alphabet cap d xs fs e ys gs ms /\
  !p. EVERY (res_allowed alphabet) p /\
      rpa_trace (rex_view d) (xs,fs) p <> rpa_trace (rex_view e) (ys,gs) p ==>
      rpa_sends ms <= rpa_sends p
Proof
  strip_tac >> drule res_shortest_certificate >>
  simp[res_agree_def] >> metis_tac[NOT_LESS_EQUAL,LESS_EQ_REFL]
QED

Theorem res_shortest_adaptive:
  res_shortest cap alphabet d xs fs e ys gs = SOME ms ==>
  !plan hist. let moves = rpa_choices (rex_view d) (xs,fs) hist plan in
    EVERY (res_allowed alphabet) moves /\
    rpa_play (rex_view d) (xs,fs) hist plan <> rpa_play (rex_view e) (ys,gs) hist plan ==>
    rpa_sends ms <= rpa_sends moves
Proof
  strip_tac >> drule res_shortest_certificate >>
  simp[res_agree_policies,LET_THM] >> metis_tac[NOT_LESS_EQUAL,LESS_EQ_REFL]
QED
