Theory dependentRepairAtlasWitness
Ancestors
  dependentRepairAtlas dependentRepairComposition dependentRepairWorker dependentFrameRepair
  dependentFrameWarrant frontierNative residentCalculus list pred_set

(* Both frames were parked halfway through normalizing x+1 against 1+x,
   and sent a warrant from port 0 back to port 0. Two swaps and two idles
   have different observable clocks. The selected closure returns its
   incoming reply at the ground type indexed by the captured x and port. *)
Definition daw_lhs_def:
  daw_lhs = RAdd (RVar 0) (RLit 1)
End

Definition daw_frame_def:
  daw_frame path clock reply =
    let family = <| old_rows := [(clock,path,RVar 0)]; new_cases := [2n];
                    donor_rows := [(2n,path,RVar 0)]; overlaps := [(clock,2)] |> ;
        q = <| family := family; new_side := T; case_number := 2n;
               locals := [6]; start_port := F; prefix_word := []; suffix_word := [];
               source_key := daw_lhs; target_key := RAdd (RLit 1) (RVar 0);
               warrant_number := 20; reply_number := reply;
               result_type := RGround (RAdd (RLit 2) (RVar 3))
                                      (RAdd (RVar 4) (RLit 1)) |>
    in DRWCall 3 1 [1;7;0;0;clock;20;20] F q
End

Definition daw_left_def:
  daw_left = [(daw_frame [T;T] 7 31,[1n;7;0;0;7;20;20;31;31;31])]
End

Definition daw_right_def:
  daw_right = [(daw_frame [F;F] 4 33,[1n;7;0;0;4;20;20;33;33;33])]
End

Definition daw_common_def:
  daw_common = (0n,7n,20n)
End

Definition daw_swap_def:
  daw_swap = (2n,7n,31n)
End

Definition daw_idle_def:
  daw_idle = (2n,7n,33n)
End

(* The complete native return, including the endpoint warrants, the two
   copies of the transported reply, and its evaluated closure result. *)
Theorem daw_receipts:
  drw_native [daw_common;daw_swap] (FST (HD daw_left)) = SND (HD daw_left) /\
  drw_native [daw_common;daw_idle] (FST (HD daw_right)) = SND (HD daw_right)
Proof EVAL_TAC
QED

Theorem daw_required:
  drw_need (FST (HD daw_left)) = [daw_common;daw_common;daw_swap;daw_swap] /\
  drw_need (FST (HD daw_right)) = [daw_common;daw_common;daw_idle;daw_idle]
Proof EVAL_TAC
QED

Definition daw_atlas_def:
  daw_atlas = [((7n,2n),daw_left); ((4,2),daw_right)]
End

Definition daw_anchors_def:
  daw_anchors = [(7n,T); (4,F)]
End

Theorem daw_attested:
  EVERY drw_attested daw_left /\ EVERY drw_attested daw_right
Proof
  simp[daw_left_def,daw_right_def,drw_attested_def,df_live_result_def] >>
  conj_tac >- (qexists_tac `[daw_common;daw_swap]` >> EVAL_TAC) >>
  qexists_tac `[daw_common;daw_idle]` >> EVAL_TAC
QED

Theorem daw_gate_evidence:
  (dra_replay fs daw_left <=> MEM daw_common fs /\ MEM daw_swap fs) /\
  (dra_replay fs daw_right <=> MEM daw_common fs /\ MEM daw_idle fs)
Proof
  `dra_ground daw_left = [daw_common;daw_common;daw_swap;daw_swap] /\
   dra_ground daw_right = [daw_common;daw_common;daw_idle;daw_idle]`
   by EVAL_TAC >>
  simp[dra_replay_exact,daw_attested,SUBSET_DEF] >> metis_tac[]
QED

(* The two guards can be arbitrary tests on whole bundles. The common new
   case forces the two pinned old predicates to coincide exactly when both
   gates pass. The diagnostic names the new case and its incompatible bits. *)
Theorem daw_shared_case:
  drp_check (dra_edges test [((7n,2n),left);((4,2),right)]) daw_anchors =
    (if test left /\ test right then SOME (2n,F,T) else NONE) /\
  (dra_ready test [[left;right]] [((7n,2n),left);((4,2),right)] daw_anchors <=>
    (test left <> test right))
Proof
  Cases_on `test left` >> Cases_on `test right` >>
  simp[dra_ready_def,dra_obligations_def,dra_edges_def] >> EVAL_TAC
QED

Theorem daw_native_seam:
  (dra_ready (dra_replay fs) [[daw_left;daw_right]] daw_atlas daw_anchors <=>
    MEM daw_common fs /\ (MEM daw_swap fs <> MEM daw_idle fs)) /\
  (drp_check (dra_edges (dra_replay fs) daw_atlas) daw_anchors =
    if MEM daw_common fs /\ MEM daw_swap fs /\ MEM daw_idle fs
    then SOME (2n,F,T) else NONE)
Proof
  simp[daw_atlas_def,daw_shared_case,daw_gate_evidence] >> metis_tac[]
QED

(* At the initial cut, either single reply repairs the screenshot. Supplying
   both still executes both typed callbacks, but identifies two pinned values.
   The actual repair enumerator returns exactly the two minimal additions. *)
Theorem daw_alternative_repairs:
  dra_repairs [daw_common;daw_swap;daw_idle] [daw_common]
    [[daw_left;daw_right]] daw_atlas daw_anchors = [[daw_idle];[daw_swap]] /\
  drp_lookup (dra_edges (dra_replay [daw_common;daw_swap]) daw_atlas)
             daw_anchors 2 = SOME T /\
  drp_lookup (dra_edges (dra_replay [daw_common;daw_idle]) daw_atlas)
             daw_anchors 2 = SOME F
Proof EVAL_TAC
QED
