Theory regraftGuard
Ancestors
  arithmetic list pair

(* The published token is a description of authority as it stood at capture.
   The custodian supplies the second stamp, the active bit and the object's
   version from the transaction in which it attempts the write. *)
Definition regraft_decision_def:
  regraft_decision (captured:num list) (current:num list)
                   (expected:num) (version:num) active ready =
    case (captured,current) of
      ([w;a;k;e],[w';a';k';e']) =>
        if w <> w' \/ a <> a' \/ k <> k' then 1n
        else if ~active \/ e <> e' then 2
        else if expected <> version then 3
        else if ~ready then 4
        else 0
    | _ => 1
End

Theorem admit_regraft_iff:
  (regraft_decision [w;a;k;e] [w';a';k';e'] expected version active ready = 0 <=>
   w = w' /\ a = a' /\ k = k' /\ e = e' /\ active /\ expected = version /\ ready)
Proof
  rw[regraft_decision_def] >> fs[]
QED

Theorem different_grantee_or_object:
  w <> w' \/ a <> a' \/ k <> k' ==>
  regraft_decision [w;a;k;e] [w';a';k';e'] expected version active ready = 1
Proof
  simp[regraft_decision_def]
QED

(* Ordinary updates and policy edits are distinct owner transactions. An
   edit sets the current grant status and advances its epoch. A duplicate
   transport delivery may return its recorded answer without a new edit. *)
Definition set_policy_def:
  set_policy enabled (epoch:num, active:bool) = (SUC epoch, enabled:bool)
End

Definition run_policy_def:
  run_policy [] law = law /\
  run_policy (enabled::edits) law =
    run_policy edits (set_policy enabled law)
End

Theorem policy_generation:
  !edits e active. FST (run_policy edits (e,active)) = e + LENGTH edits
Proof
  Induct >> simp[run_policy_def,set_policy_def]
QED

(* After the first revocation every possible suffix of local policy edits
   still excludes the old token, including a later explicit regrant. *)
Theorem revoked_never_resurrects:
  !edits w a k e initially expected version ready.
    let law = run_policy (F::edits) (e,initially) in
      regraft_decision [w;a;k;e] [w;a;k;FST law] expected version (SND law) ready = 2
Proof
  simp[LET_THM,regraft_decision_def,policy_generation]
QED

Theorem new_grant_has_fresh_authority:
  let law = run_policy [F;T] (e,initially) in
    regraft_decision [w;a;k;FST law] [w;a;k;FST law] version version (SND law) T = 0 /\
    regraft_decision [w;a;k;e] [w;a;k;FST law] version version (SND law) T = 2
Proof
  simp[LET_THM,run_policy_def,set_policy_def,regraft_decision_def]
QED

(* A generic target state consists of its version, a value of arbitrary
   type, and a historical evidence archive of arbitrary type. *)
Definition regraft_step_def:
  regraft_step captured current expected active ready replacement
               (version,old,archive) =
    if regraft_decision captured current expected version active ready = 0
    then (SUC version,replacement,archive)
    else (version,old,archive)
End

Theorem historical_archive_invariant:
  SND (SND (regraft_step captured current expected active ready replacement
                (version,old,archive))) = archive
Proof
  rw[regraft_step_def]
QED

Theorem change_exactly_on_admission:
  (regraft_step captured current expected active ready replacement (version,old,archive)
   <> (version,old,archive)) <=>
  regraft_decision captured current expected version active ready = 0
Proof
  rw[regraft_step_def]
QED

Theorem revoked_regraft_keeps_target:
  !edits. let law = run_policy (F::edits) (e,initially) in
    regraft_step [w;a;k;e] [w;a;k;FST law] expected (SND law) ready replacement
                 (version,old,archive) = (version,old,archive)
Proof
  simp[LET_THM,regraft_step_def,revoked_never_resurrects,regraft_decision_def,
       policy_generation]
QED

Theorem stale_or_unmet_keeps_target:
  expected <> version \/ ~ready ==>
  regraft_step [w;a;k;e] [w2;a2;k2;e2] expected active ready replacement (version,old,archive)
    = (version,old,archive)
Proof
  Cases_on `expected = version` >> Cases_on `ready` >> simp[regraft_step_def,admit_regraft_iff]
QED

Theorem successful_regraft_only_once:
  regraft_step [w;a;k;e] [w;a;k;e] version T T replacement (version,old,archive)
      = (SUC version,replacement,archive) /\
  regraft_step [w;a;k;e] [w;a;k;e] version T T another
               (SUC version,replacement,archive) = (SUC version,replacement,archive)
Proof
  simp[regraft_step_def,regraft_decision_def]
QED
