Theory conversionSourceFrameErasure
Ancestors
  conversionSourceFrame conversionSource conversionSourceResume openImage
  list option pair sum arithmetic

(* Native images and final receipts commit. A denial, hole, missing fact
   report or malformed response returns its exact words to the scheduler. *)
Definition sdf_commits_def:
  sdf_commits [] = F /\ sdf_commits (h::rest) = (h = 1n \/ h = 5 \/ h = 7)
End

Definition sdf_retry_act_def:
  sdf_retry_act live origin op =
    case sdf_act live origin op of INL _ => INL [2n]
    | INR frame => let words = sdf_words frame.sdf_phase in
        if sdf_commits words then INR frame else INL words
End

Theorem sdf_retry_accept:
  sdf_retry_act live origin op = INR next <=>
  sdf_act live origin op = INR next /\ sdf_commits (sdf_words next.sdf_phase)
Proof
  Cases_on `sdf_act live origin op` >> simp[sdf_retry_act_def,LET_THM] >> metis_tac[]
QED

Theorem sdf_retry_refuse:
  sdf_retry_act live origin op = INL words <=>
  (sdf_act live origin op = INL SDFWrongPhase /\ words = [2]) \/
  ?next. sdf_act live origin op = INR next /\ words = sdf_words next.sdf_phase /\
         ~sdf_commits words
Proof
  Cases_on `sdf_act live origin op` >-
    (Cases_on `x` >> simp[sdf_retry_act_def,EQ_SYM_EQ]) >>
  simp[sdf_retry_act_def,LET_THM] >> rw[] >> metis_tac[]
QED

(* All observable source, lexical, tape, stage, and response information
   in a frame; only the external database is omitted from this projection. *)
Definition sdf_image_def:
  sdf_image f = (f.sdf_req,f.sdf_phase)
End

Definition sdf_event_def:
  sdf_event (ph,op,origin,next) = (ph,op,sdf_image origin,sdf_image next)
End

Definition sdf_active_def:
  sdf_active [] = NONE /\ sdf_active (f::fs) = SOME f.sdf_facts
End

Definition sdf_related_def:
  sdf_related s t <=>
    MAP sdf_image s.cs_history = MAP sdf_image t.cs_history /\
    sdf_active s.cs_history = sdf_active t.cs_history /\
    MAP sdf_event s.cs_path = MAP sdf_event t.cs_path /\
    s.cs_fuel = t.cs_fuel
End

Definition sdf_result_rel_def:
  sdf_result_rel (x,s) (y,t) <=> x = y /\ sdf_related s t
End

(* A worker can consult the latest database and the chosen lexical frame.
   It has no operational use for the chosen frame's old database. *)
Definition sdf_current_def:
  sdf_current act <=> !live live' origin origin' op.
    live.sdf_facts = live'.sdf_facts /\ sdf_image origin = sdf_image origin' ==>
    act live origin op = act live' origin' op
End

Theorem sdf_current_workers:
  sdf_current sdf_act /\ sdf_current sdf_retry_act
Proof simp[sdf_current_def,sdf_image_def,sdf_act_def,sdf_retry_act_def]
QED

Triviality sdf_fetch_map:
  !h i. oi_fetch (MAP f h) i = OPTION_MAP f (oi_fetch h i)
Proof Induct >> simp[oi_fetch_def] >> Cases_on `i` >> simp[oi_fetch_def]
QED

Triviality sdf_at_map:
  cs_at ph (MAP f h) = OPTION_MAP f (cs_at ph h)
Proof Cases_on `ph` >> simp[cs_at_def,sdf_fetch_map]
QED

Triviality sdf_selected:
  sdf_related s t ==>
  OPTION_MAP sdf_image (cs_at ph s.cs_history) =
  OPTION_MAP sdf_image (cs_at ph t.cs_history)
Proof simp[sdf_related_def,GSYM sdf_at_map]
QED

Triviality sdf_active_at:
  cs_at ph hs = SOME x ==> sdf_active hs = SOME (HD hs).sdf_facts
Proof Cases_on `hs` >> Cases_on `ph` >> simp[cs_at_def,oi_fetch_def,sdf_active_def]
QED

Theorem sdf_step_erasure:
  sdf_current act /\ sdf_related s t ==>
  sdf_result_rel (cs_step act ph op s) (cs_step act ph op t)
Proof
  strip_tac >>
  `OPTION_MAP sdf_image (cs_at ph s.cs_history) =
   OPTION_MAP sdf_image (cs_at ph t.cs_history)` by metis_tac[sdf_selected] >>
  `s.cs_fuel = t.cs_fuel` by fs[sdf_related_def] >>
  Cases_on `cs_at ph s.cs_history` >> Cases_on `cs_at ph t.cs_history` >>
  fs[cs_step_def,sdf_result_rel_def] >>
  `(HD s.cs_history).sdf_facts = (HD t.cs_history).sdf_facts`
    by (fs[sdf_related_def] >> metis_tac[sdf_active_at,SOME_11]) >>
  `act (HD s.cs_history) x op = act (HD t.cs_history) x' op`
    by metis_tac[sdf_current_def] >>
  Cases_on `t.cs_fuel = 0` >> simp[sdf_result_rel_def,LET_THM] >>
  Cases_on `act (HD t.cs_history) x' op` >>
  simp[sdf_result_rel_def] >> fs[sdf_related_def,sdf_event_def,sdf_active_def]
QED

Theorem sdf_guard_erasure:
  sdf_related s t ==> cs_condition sdf_read ph k v s = cs_condition sdf_read ph k v t
Proof
  strip_tac >>
  `OPTION_MAP sdf_image (cs_at ph s.cs_history) =
   OPTION_MAP sdf_image (cs_at ph t.cs_history)` by metis_tac[sdf_selected] >>
  Cases_on `cs_at ph s.cs_history` >> Cases_on `cs_at ph t.cs_history` >>
  gvs[cs_condition_def,sdf_image_def,sdf_read_def]
QED

Theorem sdf_exec_erasure:
  !p s t. sdf_current act /\ sdf_related s t ==>
    sdf_result_rel (cs_exec sdf_read act p s) (cs_exec sdf_read act p t)
Proof
  Induct >> simp[cs_exec_def,sdf_result_rel_def] >-
   (rpt strip_tac >>
    `sdf_result_rel (cs_step act c0 a s) (cs_step act c0 a t)`
      by metis_tac[sdf_step_erasure] >>
    Cases_on `cs_step act c0 a s` >> Cases_on `cs_step act c0 a t` >>
    gvs[sdf_result_rel_def,cs_bind_def] >> rw[] >> simp[sdf_result_rel_def]) >>
  rpt strip_tac >>
  `cs_condition sdf_read c1 n0 n s = cs_condition sdf_read c1 n0 n t`
     by metis_tac[sdf_guard_erasure] >>
  Cases_on `cs_condition sdf_read c1 n0 n t` >> simp[cs_branch_def,sdf_result_rel_def] >>
  Cases_on `x` >> simp[]
QED

Theorem sdf_source_erasure:
  sdf_related s t ==>
  sdf_result_rel (cs_eval sdf_read sdf_act p s) (cs_eval sdf_read sdf_act p t) /\
  sdf_result_rel (cs_eval sdf_read sdf_retry_act p s) (cs_eval sdf_read sdf_retry_act p t)
Proof metis_tac[cs_compile_exact,sdf_exec_erasure,sdf_current_workers]
QED

(* The typed archive has no database field. A receiving vat supplies the
   active fact table once. The old lexical environments and all actual path
   entries survive, including the source and result of every operation. *)
Definition sdf_snapshot_def:
  sdf_snapshot st =
    (MAP sdf_image st.cs_history, MAP sdf_event st.cs_path, st.cs_fuel)
End

Definition sdf_unpack_def:
  sdf_unpack (q,ph) = sdf_record q [] ph
End

Definition sdf_unpack_event_def:
  sdf_unpack_event (ph,op,x,y) = (ph,op,sdf_unpack x,sdf_unpack y)
End

Definition sdf_attach_def:
  sdf_attach fs [] = [] /\
  sdf_attach fs (x::xs) = (x with sdf_facts := fs)::xs
End

Definition sdf_rebase_def:
  sdf_rebase fs st = st with cs_history := sdf_attach fs st.cs_history
End

Definition sdf_restore_def:
  sdf_restore fs (hs,events,fuel) =
    <| cs_history := sdf_attach fs (MAP sdf_unpack hs);
       cs_path := MAP sdf_unpack_event events; cs_fuel := fuel |>
End

Triviality sdf_unpack_history:
  !hs. MAP sdf_image (MAP sdf_unpack (MAP sdf_image hs)) = MAP sdf_image hs
Proof Induct >> simp[sdf_image_def,sdf_unpack_def,sdf_record_def]
QED

Triviality sdf_unpack_one_event:
  !e. sdf_event (sdf_unpack_event (sdf_event e)) = sdf_event e
Proof Cases_on `e` >> PairCases_on `r` >> simp[sdf_event_def,sdf_unpack_event_def,
                                               sdf_image_def,sdf_unpack_def,sdf_record_def]
QED

Triviality sdf_unpack_path:
  !es. MAP sdf_event (MAP sdf_unpack_event (MAP sdf_event es)) = MAP sdf_event es
Proof Induct >> simp[sdf_unpack_one_event]
QED

Theorem sdf_restored_related:
  sdf_related (sdf_restore fs (sdf_snapshot st)) (sdf_rebase fs st)
Proof
  Cases_on `st.cs_history` >>
  simp[sdf_related_def,sdf_restore_def,sdf_rebase_def,sdf_snapshot_def,sdf_attach_def,
       sdf_active_def,sdf_unpack_path,sdf_unpack_history,sdf_image_def,sdf_unpack_def,
       sdf_record_def]
QED

(* The two observations include statuses and exact errors, all historical
   guards' data, the chosen phases and actions, and both endpoints of each
   logged operation. Both runs use the receiver's grant table. *)
Theorem sdf_restore_compiled:
  sdf_current act ==>
  sdf_result_rel
    (cs_exec sdf_read act (cs_compile p) (sdf_restore fs (sdf_snapshot st)))
    (cs_exec sdf_read act (cs_compile p) (sdf_rebase fs st))
Proof metis_tac[sdf_restored_related,sdf_exec_erasure]
QED

Definition sdf_drive_rel_def:
  sdf_drive_rel (x,s,k) (y,t,k') <=> x = y /\ k = k' /\ sdf_related s t
End

Theorem sdf_resume_erasure:
  !p s t. sdf_current act /\ sdf_related s t ==>
    sdf_drive_rel (csr_drive sdf_read act p s) (csr_drive sdf_read act p t)
Proof
  Induct >> simp[csr_drive_def,sdf_drive_rel_def] >-
   (rpt strip_tac >>
    `sdf_result_rel (cs_step act c0 a s) (cs_step act c0 a t)`
      by metis_tac[sdf_step_erasure] >>
    Cases_on `cs_step act c0 a s` >> Cases_on `cs_step act c0 a t` >>
    gvs[sdf_result_rel_def] >> rw[] >> simp[sdf_drive_rel_def]) >>
  rpt strip_tac >>
  `cs_condition sdf_read c1 n0 n s = cs_condition sdf_read c1 n0 n t`
     by metis_tac[sdf_guard_erasure] >>
  Cases_on `cs_condition sdf_read c1 n0 n t` >> simp[sdf_drive_rel_def] >>
  Cases_on `x` >> simp[]
QED

Theorem sdf_restore_residual:
  sdf_drive_rel
    (csr_drive sdf_read sdf_retry_act code (sdf_restore fs (sdf_snapshot st)))
    (csr_drive sdf_read sdf_retry_act code (sdf_rebase fs st))
Proof metis_tac[sdf_resume_erasure,sdf_current_workers,sdf_restored_related]
QED

(* One checked refusal preserves the unconsumed return operation. Attaching
   the repaired table and granting one unit executes that same return against
   the same issued image, with the actual reply still in the residual code. *)
Theorem sdf_revocation_retry:
  let issued = sdf_apply 2 1 [0] sdf_grants (sdf_grow (sdf_birth T) sdf_lexical) 19;
      now = FILTER (λf. f <> (1,7,13)) sdf_grants;
      code = cs_compile (CSDo (CSPast 0) (SDFReturn 21));
      stop = csr_drive sdf_read sdf_retry_act code (sdf_initial now issued 1)
  in stop = (CSRefused (CSPast 0) (SDFReturn 21) [6;1;1;7;13],
             sdf_initial now issued 0,code) /\
     sdf_observation (csr_view (csr_drive sdf_read sdf_retry_act (SND (SND stop))
       (sdf_restore sdf_grants (sdf_snapshot (csr_credit 1 (FST (SND stop))))))) =
       (CSOK,[1;7;0;1;3;12;13;20;21;20],0,[SDFReturn 21])
Proof EVAL_TAC
QED
