Theory witnessHole
Ancestors
  commonWitness regraftGuard list option pair

(* A proof service returns a candidate and a derivation for an addressed
   question. A claim is the exact scope together with its ordered cases.
   The replay relation abstracts the receiving Candle invocation. Its
   arguments include the whole claim and the *returned* candidate. *)
Type hole_claim = ``:num list # (num # num list) list``
Type hole_question = ``:num list # hole_claim``

Definition return_guard_def:
  return_guard replay (pending:hole_question) (scope,cases)
    (ticket,issued,original) w proof =
    if pending = (ticket,issued,original) /\ original = cases /\
       replay (issued,original) w proof /\ common_decision scope issued cases w = 0
    then SOME ((ticket,issued,original),w,proof)
    else NONE
End

(* A read of the active binding consults the live class again. Replaying
   Candle at every read would be redundant: successful fills retain their
   checked provenance, established below for every input transcript. *)
Definition read_guard_def:
  read_guard (live:hole_claim) NONE = NONE /\
  read_guard (scope,cases) (SOME ((ticket:num list,issued,original),w,proof)) =
    if original = cases /\ common_decision scope issued cases w = 0
    then SOME w else NONE
End

Theorem fill_exact:
  (return_guard replay pending (scope,cases) (ticket,issued,original) w proof =
     SOME binding <=>
   pending = (ticket,issued,original) /\ (issued,original) = (scope,cases) /\
   replay (scope,cases) w proof /\ cases <> [] /\
   (!id allowed. MEM (id,allowed) cases ==> MEM w allowed) /\
   binding = ((ticket,scope,cases),w,proof))
Proof
  rw[return_guard_def,common_decision_exact] >> gvs[] >> metis_tac[]
QED

Theorem read_exact:
  (read_guard (scope,cases) (SOME ((ticket,issued,original),w,proof)) = SOME result <=>
   (issued,original) = (scope,cases) /\ cases <> [] /\
   (!id allowed. MEM (id,allowed) cases ==> MEM w allowed) /\ result = w)
Proof
  rw[read_guard_def,common_decision_exact] >> gvs[] >> metis_tac[]
QED

(* The cut can change twice: during transport, then after admission and
   before the suspended suffix uses its variable. Neither gap is trusted. *)
Theorem return_then_read:
  (read_guard (s2,c2) (return_guard replay pending (s1,c1) (t,s0,c0) w p) =
     SOME answer <=>
   pending = (t,s0,c0) /\ (s0,c0) = (s1,c1) /\ (s1,c1) = (s2,c2) /\
   replay (s2,c2) w p /\ c2 <> [] /\
   (!id allowed. MEM (id,allowed) c2 ==> MEM w allowed) /\ answer = w)
Proof
  rw[return_guard_def,read_guard_def,common_decision_exact] >> gvs[] >> metis_tac[]
QED

Theorem cannot_substitute_ticket_or_witness:
  pending <> (t,s,cs) \/ ~replay (s,cs) w p ==>
    return_guard replay pending live (t,s,cs) w p = NONE
Proof
  Cases_on `live` >> simp[return_guard_def] >> metis_tac[]
QED

(* Project a journal onto successful fills. Events outside receipt
   admission, such as an unanswered request, a duplicate acknowledgement
   or a view edit, append no new fill. The caller chooses the active
   binding; archival membership by itself never makes a binding active. *)
Definition fill_archive_def:
  fill_archive replay [] = [] /\
  fill_archive replay ((pending,live,offered,w,proof)::tail) =
    case return_guard replay pending live offered w proof of
      NONE => fill_archive replay tail
    | SOME binding => binding :: fill_archive replay tail
End

Theorem archived_fill_occurrence:
  !trace binding. MEM binding (fill_archive replay trace) <=>
    ?pending live offered w proof. MEM (pending,live,offered,w,proof) trace /\
      return_guard replay pending live offered w proof = SOME binding
Proof
  Induct >> simp[fill_archive_def] >> rpt gen_tac >>
  PairCases_on `h` >> simp[fill_archive_def] >>
  CASE_TAC >> simp[] >> metis_tac[optionTheory.NOT_NONE_SOME,optionTheory.SOME_11]
QED

Theorem archived_use_has_provenance:
  MEM binding (fill_archive replay trace) /\
  read_guard (s,cs) (SOME binding) = SOME w ==>
  ?ticket proof.
    binding = ((ticket,s,cs),w,proof) /\
    MEM ((ticket,s,cs),(s,cs),(ticket,s,cs),w,proof) trace /\
    replay (s,cs) w proof /\ cs <> [] /\
    (!id allowed. MEM (id,allowed) cs ==> MEM w allowed)
Proof
  simp[archived_fill_occurrence] >> strip_tac >>
  PairCases_on `live` >> PairCases_on `offered` >>
  fs[fill_exact] >> gvs[read_exact] >> metis_tac[]
QED

Theorem archive_preserves_prefix:
  !xs ys. fill_archive replay (xs ++ ys) =
          fill_archive replay xs ++ fill_archive replay ys
Proof
  Induct >> simp[fill_archive_def] >> rpt gen_tac >>
  PairCases_on `h` >> simp[fill_archive_def] >> CASE_TAC >> simp[]
QED

(* A pinned old decision can be recorded as a singleton acceptable set in
   an event contract. These finite premises express the original
   observer-section condition, including agreement of historical choices. *)
Definition singleton_pins_def:
  singleton_pins (pins:(num # num) list) =
    MAP (\row. (FST row,[SND row])) pins
End

Theorem pinned_class_witness_at:
  common_value (singleton_pins pins ++ cases) w <=>
    witness_at (\row. MEM row pins) (\row. ()) SND
      (\row. MEM row cases) (\row. ()) (\row v. MEM v (SND row)) () w
Proof
  simp[common_value_def,EVERY_APPEND,singleton_pins_def,EVERY_MAP,
       EVERY_MEM,MEM_MAP,PULL_EXISTS,fiberEvidenceTheory.witness_at_def] >> metis_tac[]
QED

Theorem conflicting_pins_leave_hole:
  MEM (i,a) pins /\ MEM (j,b) pins /\ a <> b ==>
    !w. ~common_value (singleton_pins pins ++ cases) w
Proof
  simp[pinned_class_witness_at,fiberEvidenceTheory.witness_at_def] >>
  metis_tac[pairTheory.SND]
QED

(* Even a valid read on the live cut leaves the owner's write epoch and
   version untouched. A regrant cannot turn the old token into authority. *)
Theorem checked_fill_cannot_restore_authority:
  !edits. let law = run_policy (F::edits) (epoch,initially) in
    regraft_step [owner;actor;key;epoch] [owner;actor;key;FST law]
      version (SND law) (IS_SOME (read_guard live bound) /\ other_evidence)
      replacement (version,old,archive) = (version,old,archive)
Proof
  simp[LET_THM,regraft_step_def,regraft_decision_def,policy_generation]
QED

val _ = List.app (fn (n,th) => if null (hyp th) then () else raise Fail n)
  (DB.thms "witnessHole");
