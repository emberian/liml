Theory conversionSpineObstruction
Ancestors
  conversionSpineFootprint conversionSpineEquivalence conversionSpineFusion
  conversionSpineRegraft conversionSpineReplay conversionSpine dependentFrame
  residentCalculus list pair pred_set option arithmetic

(* An endpoint's accepting every donated cut implies the staged archive's
   acceptance exactly when every staged debt also occurs at that endpoint.
   The least endpoint donation itself separates the two if inclusion fails. *)
Definition dso_accepts_def:
  dso_accepts vs start old edit n s cmds now batch <=>
    dsa_record (dsa_frame_step vs start (λj. dsf_facts_at j batch ++ now j) edit) n s cmds =
    dsa_record (dsa_frame_step vs start old edit) n s cmds
End

Theorem dso_admission_order:
  dsf_profile vs start old edit n s cmds = SOME staged /\
  dsf_profile ws start' base change m t path = SOME fused ==>
  ((!batch.
    dso_accepts ws start' base change m t path now batch ==>
    dso_accepts vs start old edit n s cmds now batch) <=>
   set (dsf_debt now staged) SUBSET set (dsf_debt now fused))
Proof
  strip_tac >>
  `!batch. dso_accepts vs start old edit n s cmds now batch <=>
    set (dsf_debt now staged) SUBSET set batch`
    by (simp[dso_accepts_def] >> metis_tac[dsf_donation_iff]) >>
  `!batch. dso_accepts ws start' base change m t path now batch <=>
    set (dsf_debt now fused) SUBSET set batch`
    by (simp[dso_accepts_def] >> metis_tac[dsf_donation_iff]) >>
  simp[] >> metis_tac[SUBSET_TRANS,SUBSET_REFL]
QED

(* The saved callback reads its complete clock at variable 2. Each hop
   gives the same key a new source presentation and changes the port. *)
Definition dso_initial_def:
  dso_initial = <| ds_key := RLit 13; ds_clock := []; ds_warrant := 100;
                  ds_prior := SOME 200 |>
End

Definition dso_edge_def:
  dso_edge target path =
    <| ds_name := 4; ds_count := 1; ds_witness := [13]; ds_mode := 1;
       ds_case := 9; ds_old := [(9,[],RVar 2)]; ds_fresh := []; ds_donors := [];
       ds_seams := []; ds_post := path; ds_target := target; ds_type := RNat |>
End

Definition dso_one_def:
  dso_one = dso_edge (RAdd (RLit 13) (RLit 0)) [T]
End

Definition dso_two_def:
  dso_two = dso_edge (RLet (RLit 13) (RVar 0)) [T]
End

Definition dso_fused_def:
  dso_fused = dso_edge dso_two.ds_target [T;T]
End

Definition dso_mid_def:
  dso_mid = <| ds_key := dso_one.ds_target; ds_clock := [T]; ds_warrant := 101;
               ds_prior := SOME 201 |>
End

Definition dso_final_def:
  dso_final = <| ds_key := dso_two.ds_target; ds_clock := [T;T]; ds_warrant := 100;
                 ds_prior := SOME 200 |>
End

Definition dso_endpoints_def:
  dso_endpoints = [(0n,13n,100n);(2,13,200)]
End

Definition dso_full_def:
  dso_full = [(1n,13n,101n);(3,13,201)] ++ dso_endpoints
End

Definition dso_withdrawn_def:
  dso_withdrawn = FILTER (λf. f <> (1,13,101)) dso_full
End

Definition dso_staged_def:
  dso_staged = [DSPIssue dso_one;DSPReturn dso_one 201;DSPIssue dso_two;DSPReturn dso_two 200]
End

Definition dso_tape_def:
  dso_tape =
    [(DSPIssue dso_one, DSPWire 4 1 9 [7;13;0;1;3;100;101]);
     (DSPReturn dso_one 201,DSPWire 4 1 9 [1;13;0;1;3;100;101;200;201;3]);
     (DSPIssue dso_two,DSPWire 4 1 9 [7;13;1;0;7;101;100]);
     (DSPReturn dso_two 200,DSPWire 4 1 9 [1;13;1;0;7;101;100;201;200;7])]
End

Theorem dso_honest_two_hops:
  dsa_record (dsa_frame_step [] F (K dso_full) (λn opn. opn))
    0 (DSPAt dso_initial) dso_staged = (dso_tape,DSPAt dso_final)
Proof EVAL_TAC
QED

(* Both direct endpoints still authorize the same tickets and the very same
   final clock code 7, which the fused callback returns. *)
Theorem dso_endpoint_accepts:
  dsa_record (dsa_frame_step [] F (K dso_withdrawn) (λn opn. opn))
    0 (DSPAt dso_initial) [DSPIssue dso_fused;DSPReturn dso_fused 200] =
    ([(DSPIssue dso_fused,DSPWire 4 1 9 [7;13;0;0;7;100;100]);
      (DSPReturn dso_fused 200,DSPWire 4 1 9 [1;13;0;0;7;100;100;200;200;7])],
     DSPAt dso_final)
Proof EVAL_TAC
QED

(* Let the first leg complete, then withdraw exactly the intermediate warrant
   on the second dispatch. Replay retains the true first callback (clock 3)
   and gives the first changed wire observation and its exact offset. *)
Theorem dso_midpoint_stops:
  dsa_run (dsa_frame_step [] F
     (λn. if n = 2 then dso_withdrawn else dso_full)
     (λn opn. opn)) 0 (DSPAt dso_initial) dso_tape =
    (TAKE 2 dso_tape,DSPAt dso_mid,
     SOME (2, DSPIssue dso_two,DSPWire 4 1 9 [7;13;1;0;7;101;100],
                              DSPWire 4 1 9 [6;1;1;13;101]))
Proof EVAL_TAC
QED

Definition dso_fold_input_def:
  dso_fold_input (DSPIssue e) = DSPIssue dso_fused /\
  dso_fold_input (DSPReturn e a) = DSPReturn dso_fused a
End

(* At the identical receiving database, the observer can submit a single
   public dispatch. The staged program reports a missing warrant; the
   endpoint implementation emits its authorized send. *)
Triviality dso_entry_offer:
  FST (dse_frame_step df_run [] F (λs opn. (dso_withdrawn,opn))
         (DSPAt dso_initial) (DSPIssue dso_one)) =
    DSPWire 4 1 9 [6;1;1;13;101] /\
  FST (dse_frame_step df_run [] F (λs opn. (dso_withdrawn,dso_fold_input opn))
         (DSPAt dso_initial) (DSPIssue dso_one)) =
    DSPWire 4 1 9 [7;13;0;0;7;100;100]
Proof EVAL_TAC
QED

Theorem dso_no_interactive_fusion:
  ~csf_equivalent (dse_cut [] F)
     (dse_feed df_run [] F (λs opn. (dso_withdrawn,opn))) (DSPAt dso_initial)
     (dse_cut [] F) (dse_feed df_run [] F (λs opn. (dso_withdrawn,dso_fold_input opn)))
     (DSPAt dso_initial)
Proof
  strip_tac >>
  drule (iffLR dse_exact) >>
  disch_then (qspecl_then [`[]`,`DSPAt dso_initial`,`DSPAt dso_initial`] mp_tac) >>
  simp[] >> qexists_tac `DSPIssue dso_one` >>
  simp[dso_entry_offer]
QED
