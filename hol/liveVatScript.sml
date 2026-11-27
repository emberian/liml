Theory liveVat
Ancestors
  list option

(* A saved continuation on a named departure port. Each run starts on a
   two-port board. Grow adds a third address over the left port of the board
   immediately before that event. Both histories and trails are newest first. *)
Datatype:
  side = Lhs | Rhs
End
Datatype:
  addr = Old side | Arrival
End
Datatype:
  event = Idle | Swap | Grow
End
Datatype:
  opcode = Echo | Other
End
Datatype:
  saved = Saved opcode side
End
Datatype:
  receipt = Receipt (event list) (addr list)
End

Definition flip_side_def:
  flip_side Lhs = Rhs /\
  flip_side Rhs = Lhs
End

Definition opposite_def:
  opposite (Old p) = Old (flip_side p) /\
  opposite Arrival = Arrival
End

Definition pull_def:
  pull Idle p = p /\
  pull Swap p = opposite p /\
  pull Grow (Old p) = Old p /\
  pull Grow Arrival = Old Lhs
End

(* Grow can occur once in a run. Validity at the departure rules out an
   Arrival on a two-port board, even when the run never contains a Grow. *)
Definition healthy_def:
  healthy [] = T /\
  healthy (e::es) = ((e <> Grow \/ ~MEM Grow es) /\ healthy es)
End

Definition anchor_def:
  anchor (Saved opn p) = Old p
End

Definition tip_def:
  tip home [] = home /\
  tip home (x::xs) = x
End

(* Synthesize a trail by restricting the destination one event at a time. *)
Definition walk_def:
  walk [] home target = (if target = home then SOME [] else NONE) /\
  walk (e::es) home target =
    OPTION_MAP (CONS target) (walk es home (pull e target))
End

(* Validate a received trail using the local restriction at every edge. *)
Definition checks_def:
  checks [] home tr = (tr = []) /\
  checks (e::es) home [] = F /\
  checks (e::es) home (x::xs) =
    (pull e x = tip home xs /\ checks es home xs)
End

Definition issue_def:
  issue run image target =
    if healthy run then
      OPTION_MAP (Receipt run) (walk run (anchor image) target)
    else NONE
End

(* The continuation inspects the first post-departure address along this
   lift. On an empty run it still has its captured departure address. *)
Definition first_slot_def:
  first_slot home [] = home /\
  first_slot home (x::xs) = first_slot x xs
End

Definition execute_def:
  execute (Saved Echo p) tr = first_slot (Old p) tr /\
  execute (Saved Other p) tr = opposite (first_slot (Old p) tr)
End

Definition restore_def:
  restore expected image (Receipt actual tr) =
    if actual = expected /\ healthy expected /\ checks expected (anchor image) tr
    then SOME (execute image tr) else NONE
End

Definition candidates_def:
  candidates run image =
    FILTER (\p. IS_SOME (issue run image p)) [Old Lhs; Old Rhs; Arrival]
End

(* This observation even exposes all possible endpoints. *)
Definition observe_def:
  observe run image target = (image, target, candidates run image)
End

Theorem flip_has_no_fixed_port:
  !p. flip_side p <> p
Proof
  Cases >> simp[flip_side_def]
QED

Theorem unique_other_reply:
  !p q. q <> p <=> q = flip_side p
Proof
  Cases >> Cases >> simp[flip_side_def]
QED

Theorem opposite_involution:
  !p. opposite (opposite p) = p
Proof
  Cases >> simp[opposite_def] >> Cases_on `s` >> simp[flip_side_def]
QED

(* Renaming the old board and then computing its unique reply agrees with
   computing the reply and then renaming. Growth remains asymmetric because
   its new address restricts to a particular old port. *)
Theorem other_natural_on_old_board:
  !e p. pull e (Old (flip_side p)) = opposite (pull e (Old p))
Proof
  Cases >> Cases >> simp[pull_def, opposite_def, flip_side_def]
QED

Theorem no_renaming_stable_default:
  ~(?p. pull Swap (Old p) = Old p)
Proof
  simp[pull_def, opposite_def, flip_has_no_fixed_port]
QED

Theorem blind_reply_loses:
  ~(?q:side. !p. q <> p)
Proof
  metis_tac[]
QED

Theorem walk_checks_iff:
  !run home target tr.
    walk run home target = SOME tr <=>
    checks run home tr /\ tip home tr = target
Proof
  Induct
  >- (rpt gen_tac >> Cases_on `tr` >> simp[walk_def, checks_def, tip_def] >>
      metis_tac[])
  >> rpt gen_tac >> Cases_on `tr` >>
     simp[walk_def, checks_def, tip_def, optionTheory.OPTION_MAP_EQ_SOME] >>
     metis_tac[]
QED

Theorem issue_iff:
  issue run image target = SOME (Receipt actual tr) <=>
  actual = run /\ healthy run /\ checks run (anchor image) tr /\
  tip (anchor image) tr = target
Proof
  rw[issue_def, optionTheory.OPTION_MAP_EQ_SOME, walk_checks_iff] >>
  metis_tac[]
QED

Theorem restore_iff_issued:
  restore run image (Receipt actual tr) = SOME reply <=>
  issue run image (tip (anchor image) tr) = SOME (Receipt actual tr) /\
  reply = execute image tr
Proof
  rw[restore_def, issue_iff] >> metis_tac[]
QED

Theorem wrong_run_rejected:
  actual <> expected ==> restore expected image (Receipt actual tr) = NONE
Proof
  simp[restore_def]
QED

Theorem checks_length:
  !run home tr. checks run home tr ==> LENGTH tr = LENGTH run
Proof
  Induct >> rpt gen_tac >> Cases_on `tr` >> simp[checks_def] >> metis_tac[]
QED

Theorem growth_changes_fiber:
  candidates [] (Saved Echo Lhs) = [Old Lhs] /\
  candidates [Grow] (Saved Echo Lhs) = [Old Lhs; Arrival] /\
  candidates [Grow] (Saved Echo Rhs) = [Old Rhs] /\
  candidates [Grow;Swap] (Saved Echo Rhs) = [Old Lhs; Arrival] /\
  candidates [Grow;Grow] (Saved Echo Lhs) = []
Proof
  EVAL_TAC
QED

Theorem same_observation:
  observe [Grow;Idle;Idle] (Saved Echo Lhs) Arrival =
  observe [Grow;Swap;Swap] (Saved Echo Lhs) Arrival
Proof
  EVAL_TAC
QED

Theorem straight_image:
  issue [Grow;Idle;Idle] (Saved Echo Lhs) Arrival =
    SOME (Receipt [Grow;Idle;Idle] [Arrival;Old Lhs;Old Lhs]) /\
  restore [Grow;Idle;Idle] (Saved Echo Lhs)
    (Receipt [Grow;Idle;Idle] [Arrival;Old Lhs;Old Lhs]) = SOME (Old Lhs)
Proof
  EVAL_TAC
QED

Theorem crossed_image:
  issue [Grow;Swap;Swap] (Saved Echo Lhs) Arrival =
    SOME (Receipt [Grow;Swap;Swap] [Arrival;Old Lhs;Old Rhs]) /\
  restore [Grow;Swap;Swap] (Saved Echo Lhs)
    (Receipt [Grow;Swap;Swap] [Arrival;Old Lhs;Old Rhs]) = SOME (Old Rhs)
Proof
  EVAL_TAC
QED

Theorem false_lineage_rejected:
  restore [Grow;Swap;Swap] (Saved Echo Lhs)
    (Receipt [Grow;Swap;Swap] [Arrival;Old Lhs;Old Lhs]) = NONE
Proof
  EVAL_TAC
QED

(* Even given the image, destination and all legal targets, no function of
   that observation supplies the reply of every successfully resumed image. *)
Theorem no_observation_only_resume:
  ~(?f. !run image target cert reply.
    issue run image target = SOME cert /\ restore run image cert = SOME reply ==>
    f (observe run image target) = reply)
Proof
  `Old Lhs <> Old Rhs` by simp[] >>
  metis_tac[straight_image, crossed_image, same_observation]
QED
