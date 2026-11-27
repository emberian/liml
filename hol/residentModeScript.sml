Theory residentMode
Ancestors
  list option arithmetic pred_set

(* A suspended environment consists of programs for its arguments. A stored
   observation keeps its disclosure lock. A live tether is read at use time.
   A recipient can fill an ordinary hole with another open argument program. *)
Datatype:
  rq_arg = RQValue num | RQHole num | RQTether num num
         | RQLock num rq_arg | RQPlus rq_arg rq_arg
End

Definition rq_asub_def:
  rq_asub s (RQValue n) = RQValue n /\
  rq_asub s (RQHole i) = s i /\
  rq_asub s (RQTether m k) = RQTether m k /\
  rq_asub s (RQLock m a) = RQLock m (rq_asub s a) /\
  rq_asub s (RQPlus a b) = RQPlus (rq_asub s a) (rq_asub s b)
End

Theorem rq_substitution_identity[simp]:
  !a. rq_asub RQHole a = a
Proof
  Induct >> simp[rq_asub_def]
QED

Theorem rq_substitution_composition:
  !a s t. rq_asub t (rq_asub s a) = rq_asub (\i. rq_asub t (s i)) a
Proof
  Induct >> simp[rq_asub_def]
QED

Definition rq_read_def:
  rq_read allow live h (RQValue n) = SOME n /\
  rq_read allow live h (RQHole i) = h i /\
  rq_read allow live h (RQTether m k) = (if allow m then live m k else NONE) /\
  rq_read allow live h (RQLock m a) =
    (if allow m then rq_read allow live h a else NONE) /\
  rq_read allow live h (RQPlus a b) =
    OPTION_BIND (rq_read allow live h a)
      (\x. OPTION_MAP (\y. x + y) (rq_read allow live h b))
End

Theorem rq_substitution_read:
  !a s allow live h. rq_read allow live h (rq_asub s a) =
    rq_read allow live (\i. rq_read allow live h (s i)) a
Proof
  Induct >> simp[rq_read_def,rq_asub_def]
QED

Datatype:
  rq_need = HoleAt num | PermitAt num | TetherAt num num
End

Definition rq_debt_def:
  rq_debt allow live h (RQValue n) = {} /\
  rq_debt allow live h (RQHole i) = (if IS_SOME (h i) then {} else {HoleAt i}) /\
  rq_debt allow live h (RQTether m k) =
    (if ~allow m then {PermitAt m} else if IS_SOME (live m k) then {} else {TetherAt m k}) /\
  rq_debt allow live h (RQLock m a) =
    (if allow m then rq_debt allow live h a else {PermitAt m}) /\
  rq_debt allow live h (RQPlus a b) = rq_debt allow live h a UNION rq_debt allow live h b
End

Theorem rq_add_available[local]:
  IS_SOME (OPTION_BIND a (\x. OPTION_MAP (\y. x + y) b)) <=> IS_SOME a /\ IS_SOME b
Proof
  Cases_on `a` >> Cases_on `b` >> simp[]
QED

Theorem rq_exact_demand:
  !a allow live h. IS_SOME (rq_read allow live h a) <=> rq_debt allow live h a = {}
Proof
  Induct >> simp[rq_read_def,rq_debt_def,rq_add_available] >> rw[] >> simp[]
QED

Definition rq_ports_def:
  rq_ports (RQValue n) = {} /\ rq_ports (RQHole i) = {i} /\
  rq_ports (RQTether m k) = {} /\ rq_ports (RQLock m a) = rq_ports a /\
  rq_ports (RQPlus a b) = rq_ports a UNION rq_ports b
End

Theorem rq_substitution_ports:
  !a s i. i IN rq_ports (rq_asub s a) <=>
    ?j. j IN rq_ports a /\ i IN rq_ports (s j)
Proof
  Induct >> simp[rq_ports_def,rq_asub_def] >> metis_tac[]
QED

(* A strict source can depend on several holes. Revisit binds all its
   arguments systematically; a suspended composite can itself be replanted. *)
Definition rq_arguments_def:
  rq_arguments args s = MAP (rq_asub s) args
End

Theorem rq_revisit_composes:
  rq_arguments (rq_arguments args s) t =
    rq_arguments args (\i. rq_asub t (s i))
Proof
  simp[rq_arguments_def] >> Induct_on `args` >> simp[rq_substitution_composition]
QED

Datatype:
  rq_capture = Freeze num num | Parameter num | Follow num num
End

Definition rq_capture_def:
  rq_capture allow live (Freeze m k) =
    (if allow m then OPTION_MAP (\n. RQLock m (RQValue n)) (live m k) else NONE) /\
  rq_capture allow live (Parameter i) = SOME (RQHole i) /\
  rq_capture allow live (Follow m k) = SOME (RQTether m k)
End

Theorem rq_freeze_no_laundering:
  rq_capture issue initial (Freeze m k) = SOME a ==>
    !s use current inputs.
      rq_read use current inputs (rq_asub s a) =
        if use m then initial m k else NONE
Proof
  Cases_on `issue m` >> Cases_on `initial m k` >>
  rw[rq_capture_def] >> simp[rq_read_def,rq_asub_def]
QED

Theorem rq_follow_current:
  rq_capture issue initial (Follow m k) = SOME a ==>
    rq_read use current inputs (rq_asub s a) = if use m then current m k else NONE
Proof
  rw[rq_capture_def] >> simp[rq_asub_def,rq_read_def]
QED

Theorem rq_recipient_holes_and_tethers:
  let a = RQPlus (RQLock 4 (RQHole 0)) (RQPlus (RQTether 7 11) (RQHole 1)) in
  let s = \i. if i = 0 then RQValue 10 else RQHole 3 in
  let live = \m k. if (m = 7 /\ k = 11) then SOME 2 else NONE in
    rq_debt (\_.T) live (\_.NONE:num option) (rq_asub s a) = {HoleAt 3} /\
    rq_read (\_.T) live (\i. if i = 3 then SOME 5 else NONE) (rq_asub s a) = SOME 17 /\
    rq_debt (\m. m <> 7) live (\_. SOME 5) (rq_asub s a) = {PermitAt 7}
Proof
  simp[LET_THM,rq_debt_def,rq_asub_def,rq_read_def]
QED

val _ = List.app (fn (name,th) => if null (hyp th) then () else raise Fail name)
  (DB.thms "residentMode");
