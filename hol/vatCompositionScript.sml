Theory vatComposition
Ancestors
  liveVat carryAlgebra list option pair pred_set

(* Traverse the actual run in the vat's wire order, newest event first. *)
Definition pull_run_def:
  pull_run [] t = t /\
  pull_run (e::es) t = pull_run es (pull e t)
End

Definition lineage_def:
  lineage [] t = [] /\
  lineage (e::es) t = t :: lineage es (pull e t)
End

Theorem walk_normal_form:
  !run home t. walk run home t =
    if pull_run run t = home then SOME (lineage run t) else NONE
Proof
  Induct >> rw[walk_def, pull_run_def, lineage_def]
QED

Theorem pull_run_append:
  !late early t.
    pull_run (late ++ early) t = pull_run early (pull_run late t)
Proof
  Induct >> simp[pull_run_def]
QED

Theorem lineage_append:
  !late early t.
    lineage (late ++ early) t =
    lineage late t ++ lineage early (pull_run late t)
Proof
  Induct >> simp[lineage_def, pull_run_def]
QED

(* Synthesis across a cut appends the two trails of intermediate addresses. *)
Theorem walk_append:
  walk (late ++ early) home t =
  OPTION_MAP (APPEND (lineage late t)) (walk early home (pull_run late t))
Proof
  rw[walk_normal_form, pull_run_append, lineage_append]
QED

Theorem tip_append:
  tip home (ls ++ es) = tip (tip home es) ls
Proof
  Cases_on `ls` >> simp[tip_def]
QED

(* The length check prevents an adversary from sliding the supplied cut to
   a different event. Both sides use the same independently received trail. *)
Theorem checks_append:
  !late ls. LENGTH ls = LENGTH late ==>
    (checks (late ++ early) home (ls ++ es) <=>
     checks early home es /\ checks late (tip home es) ls)
Proof
  Induct >> Cases_on `ls` >> simp[checks_def, tip_append] >> metis_tac[]
QED

Theorem healthy_append:
  !late early. healthy (late ++ early) <=>
    healthy late /\ healthy early /\ ~(MEM Grow late /\ MEM Grow early)
Proof
  Induct >> simp[healthy_def, MEM_APPEND] >> metis_tac[]
QED

(* The early stage issues an ordinary receipt using the saved image. The
   later stage starts at that carry's actual endpoint, which may be Arrival. *)
Theorem issue_stages:
  issue (late ++ early) image t = SOME (Receipt (late ++ early) tr) <=>
  healthy (late ++ early) /\
  ?ls es. issue early image (pull_run late t) = SOME (Receipt early es) /\
          walk late (pull_run late t) t = SOME ls /\ tr = ls ++ es
Proof
  rw[issue_def, walk_normal_form, pull_run_append, lineage_append,
     healthy_append] >> metis_tac[]
QED

Theorem candidates_are_fiber:
  healthy run ==>
    set (candidates run image) =
    carry_fiber (\t. SOME (pull_run run t)) (anchor image)
Proof
  strip_tac >> rewrite_tac[EXTENSION, candidates_def, carry_fiber_def,
                           MEM_FILTER] >>
  Cases >> rw[issue_def, walk_normal_form] >> Cases_on `s` >> simp[]
QED

Theorem pull_old_onto:
  !e p. ?q. pull e (Old q) = Old p
Proof
  Cases >> Cases >> simp[pull_def, opposite_def] >> metis_tac[flip_side_def]
QED

Theorem pull_run_old_onto:
  !es p. ?q. pull_run es (Old q) = Old p
Proof
  Induct >> simp[pull_run_def] >> metis_tac[pull_old_onto]
QED

(* The host admits a pending image by asking for its candidate lifts.
   Every old port has an old lift through every healthy history. *)
Theorem pending_nonempty_iff_healthy:
  candidates run image <> [] <=> healthy run
Proof
  Cases_on `image` >> rename1 `Saved code p` >>
  Cases_on `healthy run`
  >- (`?q. pull_run run (Old q) = Old p` by metis_tac[pull_run_old_onto] >>
      `MEM (Old q) (candidates run (Saved code p))` by
        (rewrite_tac[candidates_def, MEM_FILTER] >>
         simp[issue_def, walk_normal_form, anchor_def] >>
         Cases_on `q` >> simp[]) >>
      metis_tac[listTheory.MEM]) >>
  simp[candidates_def, issue_def]
QED

(* This instantiates the abstract bijection on the complete target list that
   the translated vat exposes, including any new arrival created by Grow. *)
Theorem candidate_carry_composition:
  healthy (late ++ early) ==>
  BIJ (\t. (pull_run late t,t)) (set (candidates (late ++ early) image))
    (staged_fiber (\b. SOME (pull_run early b))
                  (\c. SOME (pull_run late c)) (anchor image))
Proof
  strip_tac >>
  drule candidates_are_fiber >> disch_then (fn th => rewrite_tac[th]) >>
  `(\t. (pull_run late t,t)) = factor_carry (\c. SOME (pull_run late c))`
    by simp[FUN_EQ_THM, factor_carry_def] >>
  `(\t. SOME (pull_run (late ++ early) t)) =
   restrict_then (\b. SOME (pull_run early b)) (\c. SOME (pull_run late c))`
    by simp[FUN_EQ_THM, restrict_then_def, pull_run_append] >>
  asm_rewrite_tac[carry_composition]
QED

Theorem same_composite_restriction:
  pull_run [Grow;Idle;Idle] = pull_run [Grow;Swap;Swap]
Proof
  simp[FUN_EQ_THM, pull_run_def, pull_def, opposite_involution]
QED

(* Exposing the entire endpoint restriction function still omits the
   address observed by the continuation at the first temporal cut. *)
Theorem no_composite_only_resume:
  ~(?f. !run image t cert reply.
     issue run image t = SOME cert /\ restore run image cert = SOME reply ==>
     f (observe run image t, pull_run run) = reply)
Proof
  metis_tac[same_composite_restriction, same_observation, straight_image,
            crossed_image, addr_11, side_distinct]
QED
