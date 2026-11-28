Theory observationJointFoliation
Ancestors observationJointDialogue foliationAdaptiveProbe interactionFoliationProbe list rich_list pair option

(* The recorded (segment,site) request has a state effect. The selected
   foliation and its initial armed fiber stay pinned throughout all stages. *)
Definition ojf_position_def:
  ojf_position g live past =
    FOLDL (λarmed e. ifp_run g armed (FST (FST e))) live past
End

Definition ojf_read_def:
  ojf_read g live past (segment,site) =
    ifp_run g (ojf_position g live past) segment site
End

Definition ojf_ask_def:
  ojf_ask policy past = policy (MAP SND past)
End

Definition ojf_menu_def:
  ojf_menu policy past =
    case ojf_ask policy past of NONE => [] | SOME q => [q]
End

Triviality ojf_push:
  FST (ojd_cons x v) = x::FST v
Proof Cases_on `v` >> simp[ojd_cons_def]
QED

Triviality ojf_snoc:
  ojf_position g live (past ++ [((seg,site),b)]) =
      ifp_run g (ojf_position g live past) seg
Proof simp[ojf_position_def,FOLDL_APPEND]
QED

Theorem ojf_clock_policy:
  !n past.
    MAP SND (FST (ojd_play (REPLICATE n (ojf_ask policy)) (ojf_menu policy)
             (ojf_read g live) finish past)) =
    fap_play n policy g (ojf_position g live past) (MAP SND past)
Proof
  Induct >> simp[ojd_play_def,fap_play_def] >>
  gen_tac >> Cases_on `policy (MAP SND past)` >> gvs[ojf_ask_def,ojf_menu_def] >>
  PairCases_on `x` >>
  simp[LET_THM,ojf_read_def,ojf_push,ojf_snoc,ojf_ask_def,ojf_menu_def]
QED
