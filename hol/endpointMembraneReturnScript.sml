Theory endpointMembraneReturn
Ancestors endpointObservation endpointCustody regraftGuard arithmetic list option pred_set

(* One origin world and branch. The host keys a writer by source root, grants
   by branch and object, and protected targets by object. The three address
   spaces stay distinct even when root and object numbers coincide. Holder
   numbers stand for remote (world,branch) identities. *)
Definition emr_writer_def:
  emr_writer (n:num) = 3 * n
End
Definition emr_target_def:
  emr_target (n:num) = 3 * n + 1
End
Definition emr_grant_def:
  emr_grant (n:num) = 3 * n + 2
End

Theorem emr_addresses[simp]:
  (emr_writer x = emr_writer y <=> x = y) /\
  (emr_target x = emr_target y <=> x = y) /\
  (emr_grant x = emr_grant y <=> x = y) /\
  emr_writer x <> emr_target y /\ emr_target x <> emr_writer y /\
  emr_writer x <> emr_grant y /\ emr_grant x <> emr_writer y /\
  emr_target x <> emr_grant y /\ emr_grant x <> emr_target y
Proof simp[emr_writer_def,emr_target_def,emr_grant_def] >> Omega.OMEGA_TAC
QED

Datatype:
  emr_opening = <| root:num; holder:num; generation:num; key:num; epoch:num; version:num |>
End

Datatype:
  emr_action = EMRTransfer num | EMRCommit num
End

Datatype:
  emr_session = EMRWriter | EMRClosed | EMRTarget (num option) | EMRGrant bool
End

(* Common admission represents a fresh request at a staged, still unsettled
   source: the publication was imported, its source and original match the
   staging record, its world/branch equals the current holder, and no escrow
   or pending proposal encumbers the key. 'checked' comes from verify_image.
   A transfer can carry a suspended image; a commit consumes its checked result.
   Replay of an already decided request is a different host operation. *)
Datatype:
  emr_evidence = <| staged:bool; unsettled:bool; imported:bool; pinned:bool;
                    custodian:num; unencumbered:bool; checked:(num # num # num) option |>
End

Definition emr_candidate_def:
  emr_candidate r ev act <=>
    ev.staged /\ ev.unsettled /\ ev.imported /\ ev.pinned /\
    ev.custodian = r.holder /\ ev.unencumbered /\
    case act of EMRTransfer next => T
              | EMRCommit value => ev.checked = SOME (r.key,r.version,value)
End

Definition emr_live_def[simp]:
  emr_live s <=> s <> EMRClosed
End

(* Closing the writer and installing a value are the only advance operations.
   ECDelegate changes custody while leaving the writer session open. *)
Definition emr_delta_def:
  emr_delta s input =
    case (s,input) of
      (EMRWriter,NONE) => SOME EMRClosed
    | (EMRTarget old,SOME value) => SOME (EMRTarget (SOME value))
    | _ => NONE
End

Definition emr_head_def:
  emr_head owner epoch s =
    <| ec_owner := owner; ec_epoch := epoch; ec_session := s |>
End

Definition emr_turn_def:
  emr_turn k who epoch act =
    EOConsume <| ec_endpoint := k; ec_actor := who; ec_expect := epoch; ec_action := act |>
End

(* The virtual head EMRTarget NONE at epoch zero is the representation of a
   missing SQL target row. Its first successful installation creates version 1. *)
Definition emr_cut_def:
  emr_cut actor r b grantEpoch active version old <=>
    b (emr_grant r.key) = SOME (emr_head actor grantEpoch (EMRGrant active)) /\
    b (emr_target r.key) = SOME (emr_head actor version (EMRTarget old)) /\
    (old = NONE ==> version = 0) /\
    b (emr_writer r.root) = SOME (emr_head r.holder r.generation EMRWriter)
End

Definition emr_log_def:
  emr_log actor r act =
    EOPeek (emr_grant r.key) r.epoch ::
      (case act of
       EMRTransfer next =>
        [EOPeek (emr_target r.key) r.version;
         emr_turn (emr_writer r.root) r.holder r.generation (ECDelegate next)]
     | EMRCommit value =>
        [emr_turn (emr_writer r.root) r.holder r.generation (ECAdvance NONE);
         emr_turn (emr_target r.key) actor r.version (ECAdvance (SOME value))])
End

Definition emr_admit_def:
  emr_admit world actor r ev act b <=>
    emr_candidate r ev act /\
    ?epoch active version old.
      emr_cut actor r b epoch active version old /\
      regraft_decision [world;actor;r.key;r.epoch] [world;actor;r.key;epoch]
                       r.version version active T = 0
End

Definition emr_apply_def:
  emr_apply world actor r ev act b =
    if emr_admit world actor r ev act b then eo_run emr_live emr_delta (emr_log actor r act) b
    else NONE
End

Theorem emr_admit_exact:
  emr_admit world actor r ev act b <=>
    emr_candidate r ev act /\ ?old. emr_cut actor r b r.epoch T r.version old
Proof simp[emr_admit_def,admit_regraft_iff] >> metis_tac[]
QED

Definition emr_put_def:
  emr_put b k h = (λj. if j = k then SOME h else b j)
End

Definition emr_post_def:
  emr_post actor r (EMRTransfer next) b =
    emr_put b (emr_writer r.root) (emr_head next (SUC r.generation) EMRWriter) /\
  emr_post actor r (EMRCommit value) b =
    emr_put (emr_put b (emr_writer r.root)
                       (emr_head r.holder (SUC r.generation) EMRClosed))
            (emr_target r.key) (emr_head actor (SUC r.version) (EMRTarget (SOME value)))
End

Theorem emr_cut_executes:
  emr_cut actor r b r.epoch T r.version old ==>
  eo_run emr_live emr_delta (emr_log actor r act) b = SOME (emr_post actor r act b)
Proof
  Cases_on `act` >>
  simp[emr_cut_def,emr_log_def,emr_post_def,emr_head_def,emr_turn_def,
       emr_put_def,eo_run_def,ec_stamp_def,ec_step_def,ec_effect_def,emr_delta_def]
QED

Theorem emr_fresh_exact:
  emr_apply world actor r ev act b = SOME after <=>
  emr_candidate r ev act /\ (?old. emr_cut actor r b r.epoch T r.version old) /\
  after = emr_post actor r act b
Proof
  rw[emr_apply_def,emr_admit_exact] >> metis_tac[emr_cut_executes,SOME_11]
QED

Theorem emr_observes_spends:
  eo_access (emr_log a r act) = {emr_grant r.key; emr_writer r.root; emr_target r.key} /\
  eo_writes (emr_log a r (EMRTransfer next)) = {emr_writer r.root} /\
  eo_writes (emr_log a r (EMRCommit value)) = {emr_writer r.root; emr_target r.key}
Proof
  Cases_on `act` >> simp[emr_log_def,emr_turn_def,EXTENSION] >> metis_tac[]
QED

(* Both requests are available at the same cut. A commit invalidates every
   other observer of the same target version. A transfer changes only the
   writer generation, so an unrelated writer can still use the shared target. *)
Definition emr_before_def:
  emr_before r act s <=>
    r.root <> s.root /\ (case act of EMRTransfer next => T | EMRCommit v => r.key <> s.key)
End

Theorem emr_before_is_footprint:
  emr_before r act s <=>
  DISJOINT (eo_writes (emr_log a r act)) (eo_access (emr_log a s other))
Proof
  Cases_on `act` >> simp[emr_before_def,emr_observes_spends,DISJOINT_INSERT]
QED

Theorem emr_cut_after:
  emr_cut a r b r.epoch T r.version x /\ emr_cut a s b s.epoch T s.version y ==>
  ((?z. emr_cut a s (emr_post a r act b) s.epoch T s.version z) <=>
   emr_before r act s)
Proof
  Cases_on `act` >> Cases_on `r.root = s.root` >> Cases_on `r.key = s.key` >>
  simp[emr_before_def,emr_cut_def,emr_post_def,emr_put_def,emr_head_def] >>
  rpt strip_tac >> fs[] >> metis_tac[]
QED

Theorem emr_serial_order:
  emr_apply w a r ev act b = SOME left /\
  emr_apply w a s evidence other b = SOME right ==>
  (emr_apply w a s evidence other left = SOME final <=>
   emr_before r act s /\ final = emr_post a s other left)
Proof simp[emr_fresh_exact] >> metis_tac[emr_cut_after]
QED

Theorem emr_serial_result:
  emr_apply w a r ev act b = SOME left /\
  emr_apply w a s evidence other b = SOME right ==>
  emr_apply w a s evidence other left =
    if emr_before r act s then SOME (emr_post a s other left) else NONE
Proof
  strip_tac >>
  `!z. emr_apply w a s evidence other left = SOME z <=>
        emr_before r act s /\ z = emr_post a s other left` by metis_tac[emr_serial_order] >>
  Cases_on `emr_before r act s` >>
  Cases_on `emr_apply w a s evidence other left` >> fs[] >> metis_tac[]
QED

Theorem emr_two_commits_conflict:
  r.key = s.key /\
  emr_apply w a r ev (EMRCommit x) b = SOME left /\
  emr_apply w a s es (EMRCommit y) b = SOME right ==>
  emr_apply w a s es (EMRCommit y) left = NONE /\
  emr_apply w a r ev (EMRCommit x) right = NONE
Proof
  strip_tac >> imp_res_tac emr_serial_result >> gvs[emr_before_def]
QED

Theorem emr_transfer_then_commit:
  r.root <> s.root /\ r.key = s.key /\
  emr_apply w a r ev (EMRTransfer n) b = SOME left /\
  emr_apply w a s es (EMRCommit v) b = SOME right ==>
  emr_apply w a s es (EMRCommit v) left = SOME (emr_post a s (EMRCommit v) left) /\
  emr_apply w a r ev (EMRTransfer n) right = NONE
Proof
  strip_tac >> imp_res_tac emr_serial_result >> gvs[emr_before_def]
QED

Theorem emr_transfers_share_reads:
  r.root <> s.root /\
  emr_apply w a r ev (EMRTransfer n) b = SOME left /\
  emr_apply w a s es (EMRTransfer m) b = SOME right ==>
  ?final. emr_apply w a s es (EMRTransfer m) left = SOME final /\
          emr_apply w a r ev (EMRTransfer n) right = SOME final
Proof
  strip_tac >>
  `emr_post a s (EMRTransfer m) left = emr_post a r (EMRTransfer n) right`
    by (fs[emr_fresh_exact,emr_post_def,emr_put_def,FUN_EQ_THM] >> rw[] >> fs[]) >>
  imp_res_tac emr_serial_result >> gvs[emr_before_def]
QED

(* Two differently published images may be staged for the same previously
   absent target. The first actual installation closes its writer and creates
   version 1, even while the other image's writer remains in custody. *)
Theorem emr_first_installation:
  emr_candidate r ev (EMRCommit v) /\
  emr_cut a r b r.epoch T 0 NONE /\ r.version = 0 ==>
  ?after. emr_apply w a r ev (EMRCommit v) b = SOME after /\
          after (emr_target r.key) = SOME (emr_head a 1 (EMRTarget (SOME v))) /\
          after (emr_writer r.root) = SOME (emr_head r.holder (SUC r.generation) EMRClosed) /\
          after (emr_grant r.key) = b (emr_grant r.key)
Proof
  strip_tac >> qexists_tac `emr_post a r (EMRCommit v) b` >>
  simp[emr_fresh_exact,emr_post_def,emr_put_def] >> metis_tac[]
QED

(* An old receipt can describe an earlier accepted generation. Fresh work at a
   now revoked grant or a different epoch must go through the actual live gate. *)
Theorem emr_changed_grant_refuses:
  b (emr_grant r.key) = SOME (emr_head a epoch (EMRGrant active)) /\
  (~active \/ epoch <> r.epoch) ==>
  emr_apply w a r ev act b = NONE
Proof
  strip_tac >> Cases_on `emr_apply w a r ev act b` >> gvs[emr_fresh_exact] >>
  fs[emr_cut_def,emr_head_def]
QED

Definition emr_successor_def:
  emr_successor r n = r with <| holder := n; generation := SUC r.generation |>
End

(* A completed transfer admits the successor's checked continuation at the
   next generation, including when the candidate used for transfer was still
   suspended. The old writer can no longer consume this source generation. *)
Theorem emr_handoff_commit:
  emr_apply w a r ev (EMRTransfer n) b = SOME moved /\
  emr_candidate (emr_successor r n) fresh (EMRCommit v) ==>
  emr_apply w a (emr_successor r n) fresh (EMRCommit v) moved =
    SOME (emr_post a (emr_successor r n) (EMRCommit v) moved) /\
  emr_apply w a r stale (EMRCommit v) moved = NONE
Proof
  simp[emr_fresh_exact] >> rpt strip_tac >> gvs[] >-
    (fs[emr_successor_def,emr_post_def,emr_put_def,emr_cut_def] >> metis_tac[]) >>
  Cases_on `emr_apply w a r stale (EMRCommit v) (emr_post a r (EMRTransfer n) b)` >>
  gvs[emr_fresh_exact,emr_cut_def,emr_post_def,emr_put_def,emr_head_def]
QED

(* Construct the initial cut for *any* two independently staged roots at one
   unoccupied object. Thus the conflict above can already arise on the very
   first installation, with no previously committed target or spent writer. *)
Definition emr_initial_def:
  emr_initial a r s =
    emr_put (emr_put (emr_put (emr_put (λk. NONE)
        (emr_writer r.root) (emr_head r.holder r.generation EMRWriter))
        (emr_writer s.root) (emr_head s.holder s.generation EMRWriter))
        (emr_grant r.key) (emr_head a r.epoch (EMRGrant T)))
        (emr_target r.key) (emr_head a 0 (EMRTarget NONE))
End

Theorem emr_shared_initial_cut:
  r.root <> s.root /\ r.key = s.key /\ r.epoch = s.epoch /\
  r.version = 0 /\ s.version = 0 ==>
  emr_cut a r (emr_initial a r s) r.epoch T r.version NONE /\
  emr_cut a s (emr_initial a r s) s.epoch T s.version NONE
Proof simp[emr_initial_def,emr_cut_def,emr_put_def]
QED

Theorem emr_first_writers_compete:
  r.root <> s.root /\ r.key = s.key /\ r.epoch = s.epoch /\
  r.version = 0 /\ s.version = 0 /\
  emr_candidate r ev (EMRCommit x) /\ emr_candidate s es (EMRCommit y) ==>
  ?left right.
    emr_apply w a r ev (EMRCommit x) (emr_initial a r s) = SOME left /\
    emr_apply w a s es (EMRCommit y) (emr_initial a r s) = SOME right /\
    emr_apply w a s es (EMRCommit y) left = NONE /\
    emr_apply w a r ev (EMRCommit x) right = NONE
Proof
  strip_tac >>
  `emr_cut a r (emr_initial a r s) r.epoch T r.version NONE /\
   emr_cut a s (emr_initial a r s) s.epoch T s.version NONE` by
     metis_tac[emr_shared_initial_cut] >>
  qexists_tac `emr_post a r (EMRCommit x) (emr_initial a r s)` >>
  qexists_tac `emr_post a s (EMRCommit y) (emr_initial a r s)` >>
  metis_tac[emr_fresh_exact,emr_two_commits_conflict]
QED
