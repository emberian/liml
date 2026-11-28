Theory fieldJournal
Ancestors list alist option pair arithmetic

(* A literal and the result of a named producer run are distinct submissions
   even when their numerical values coincide. Revision counts the inherited
   prefix as well as fields accepted by this custodian. *)
Datatype:
  fj_intent = FJLiteral num | FJFromRun num
End

Datatype:
  fj_state =
    FJState (num list) ((num # num list) option)
            ((num # (fj_intent # num # num list)) list)
End

Datatype:
  fj_result = FJConflict | FJRefused (num list)
            | FJAccepted num (num list) | FJDuplicate num (num list)
End

Definition fj_success_def:
  fj_success words <=> case words of [] => F | h::t => h = 8 \/ h = 9
End

(* `judge` is the canonical opcode-32 call at a receiver's fact cut; the
   executable instantiation fixes the same source, flight and actual answer.
   `resolve` supplies a literal or the checked value of a producing run. *)
Definition fj_supply_def:
  fj_supply judge resolve stamp facts expected intent (FJState xs done entries) =
    if expected <> LENGTH xs then
      (FJState xs done entries,
       case ALOOKUP entries expected of
         SOME (old,at,words) => if intent = old then FJDuplicate at words else FJConflict
       | NONE => FJConflict)
    else if IS_SOME done then (FJState xs done entries,FJConflict)
    else case resolve intent of NONE => (FJState xs done entries,FJConflict)
    | SOME x =>
      let words = judge facts xs [x] in
      if fj_success words then
        (FJState (xs ++ [x]) (if HD words = 9 then SOME (stamp,words) else NONE)
                 ((expected,(intent,stamp,words))::entries), FJAccepted stamp words)
      else (FJState xs done entries,FJRefused words)
End

(* A duplicate remains a receipt from its original cut. Merely reading the
   journal never recreates membership at the new cut. *)
Definition fj_tick_def:
  fj_tick judge stamp facts (FJState xs done entries) =
    case done of NONE => (stamp,judge facts xs []) | SOME historical => historical
End

Theorem fj_commit_iff:
  (fj_supply judge resolve stamp facts expected intent (FJState xs done entries) =
     (after,FJAccepted at words)) <=>
  expected = LENGTH xs /\ done = NONE /\
  ?x. resolve intent = SOME x /\ judge facts xs [x] = words /\ fj_success words /\
      at = stamp /\ after =
        FJState (xs ++ [x]) (if HD words = 9 then SOME (stamp,words) else NONE)
                ((expected,(intent,stamp,words))::entries)
Proof
  Cases_on `expected = LENGTH xs` >-
    (Cases_on `done` >> Cases_on `resolve intent` >> simp[fj_supply_def,LET_THM] >>
     rw[] >> gvs[] >> metis_tac[]) >>
  simp[fj_supply_def] >> BasicProvers.every_case_tac >> simp[]
QED

Theorem fj_retry_no_rejudgment:
  fj_supply judge resolve stamp facts expected intent before = (after,FJAccepted at words) ==>
  fj_supply nextJudge nextResolve now current expected intent after = (after,FJDuplicate at words)
Proof
  Cases_on `before` >> simp[fj_commit_iff] >> rw[] >> simp[fj_supply_def]
QED

Theorem fj_rival_same_revision:
  fj_supply judge resolve stamp facts expected intent before = (after,FJAccepted at words) /\
  rival <> intent ==>
  fj_supply nextJudge nextResolve now current expected rival after = (after,FJConflict)
Proof
  Cases_on `before` >> simp[fj_commit_iff] >> rw[] >> simp[fj_supply_def]
QED

Theorem fj_refused_preserves_branch:
  fj_supply judge resolve stamp facts expected intent before = (after,FJRefused reason) ==>
  after = before
Proof
  Cases_on `before` >> simp[fj_supply_def,LET_THM] >>
  BasicProvers.every_case_tac >> gvs[]
QED

Theorem fj_imported_prefix_is_not_a_local_turn:
  expected < LENGTH inherited ==>
  fj_supply judge resolve stamp facts expected intent (FJState inherited NONE []) =
  (FJState inherited NONE [],FJConflict)
Proof simp[fj_supply_def]
QED
