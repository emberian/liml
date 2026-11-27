Theory residentLockFace
Ancestors
  residentQuotation residentMode higherTransport arithmetic list option pred_set combin

(* A chart path acts on mode names. A tether's key is relative to its mode.
   The custody predicate and lookup must change variance with this action. *)
Definition rq_mren_def:
  rq_mren f (RQValue n) = RQValue n /\
  rq_mren f (RQHole i) = RQHole i /\
  rq_mren f (RQTether m k) = RQTether (f m) k /\
  rq_mren f (RQLock m a) = RQLock (f m) (rq_mren f a) /\
  rq_mren f (RQPlus a b) = RQPlus (rq_mren f a) (rq_mren f b)
End

Theorem rq_mren_id:
  !a. rq_mren I a = a
Proof
  Induct >> simp[rq_mren_def]
QED

Theorem rq_mren_comp:
  !a f g. rq_mren g (rq_mren f a) = rq_mren (g o f) a
Proof
  Induct >> simp[rq_mren_def]
QED

Theorem rq_face_substitution_square:
  !a f s. rq_mren f (rq_asub s a) =
    rq_asub (rq_mren f o s) (rq_mren f a)
Proof
  Induct >> simp[rq_asub_def,rq_mren_def]
QED

Theorem rq_mode_read_square:
  !a f. rq_read allow live h (rq_mren f a) =
    rq_read (allow o f) (live o f) h a
Proof
  Induct >> simp[rq_read_def,rq_mren_def]
QED

Theorem rq_mode_env_square:
  !G args. rq_env J allow live h G (MAP (rq_mren f) args) =
    rq_env J (allow o f) (live o f) h G args
Proof
  Induct >> Cases_on `args` >> simp[rq_env_def,rq_mode_read_square]
QED

Theorem rq_mode_force_square:
  !b. rq_instantiate J allow live h (MAP (rq_mren f) args) b =
    rq_instantiate J (allow o f) (live o f) h args b
Proof
  Cases >> simp[rq_instantiate_def,rq_mode_env_square]
QED

Definition rq_modes_def:
  rq_modes (RQValue n) = {} /\ rq_modes (RQHole i) = {} /\
  rq_modes (RQTether m k) = {m} /\ rq_modes (RQLock m a) = m INSERT rq_modes a /\
  rq_modes (RQPlus a b) = rq_modes a UNION rq_modes b
End

Theorem rq_mren_only_uses_named_modes:
  !a f g. (!m. m IN rq_modes a ==> f m = g m) ==> rq_mren f a = rq_mren g a
Proof
  Induct >> simp[rq_mren_def,rq_modes_def] >> metis_tac[]
QED

Definition rq_mode_path_def:
  rq_mode_path up down p args = MAP (rq_mren (hact up down F p)) args
End

(* A square between chart paths acts coherently on an entire suspended
   package. Its hypotheses constrain precisely the modes that its environment
   mentions. An arbitrary pair of paths with the same endpoints need not
   give equal observations. *)
Theorem rq_checked_face_agrees:
  hframe fam dom cod up down /\ hcell_ok dom cod l r ok c /\
  (!s. ok s ==> haligned fam dom cod up down (l s) (r s)) /\
  (!a m. MEM a args /\ m IN rq_modes a ==>
    fam (hdom dom cod (hface dom cod l r F c)) m) ==>
  rq_mode_path up down (hface dom cod l r F c) args =
  rq_mode_path up down (hface dom cod l r T c) args
Proof
  strip_tac >>
  `haligned fam dom cod up down (hface dom cod l r F c) (hface dom cod l r T c)`
    by metis_tac[hcell_sound] >>
  simp[rq_mode_path_def,MAP_EQ_f] >>
  metis_tac[rq_mren_only_uses_named_modes,haligned_def]
QED

Theorem rq_force_on_parallel_faces:
  hframe fam dom cod up down /\ hcell_ok dom cod l r ok c /\
  (!s. ok s ==> haligned fam dom cod up down (l s) (r s)) /\
  (!a m. MEM a args /\ m IN rq_modes a ==>
    fam (hdom dom cod (hface dom cod l r F c)) m) ==>
  rq_instantiate J allow live h (rq_mode_path up down (hface dom cod l r F c) args) box =
  rq_instantiate J allow live h (rq_mode_path up down (hface dom cod l r T c) args) box
Proof
  metis_tac[rq_checked_face_agrees]
QED

Definition rq_exchange_def:
  rq_exchange (e:unit) m = if m = 4 then 5 else if m = 5 then 4 else m
End

Theorem rq_exchange_chart:
  hframe (\(_ :unit) (_:num). T) (\(_ :unit). ()) (\_. ()) rq_exchange rq_exchange
Proof
  rw[hframe_def,rq_exchange_def] >> simp[]
QED

Theorem rq_cycle_observable_at_typed_quote:
  let accept = (\r q n. r = 73 /\ q = 11 /\ n = 23) in
  let live = (\m k. if m = 7 /\ k = 3 then SOME 23 else NONE) in
  let args = [RQTether 7 3;RQHole 0;RQLock 4 (RQValue 73)] in
  let observe = \p.
    rq_instantiate accept (\m. m <> 5) live (\_. SOME 11)
      (rq_mode_path rq_exchange rq_exchange p args) rq_ticket in
  let loop = HEdge () in
    IS_SOME (observe (HId ())) /\ observe loop = NONE /\
    observe (HSeq loop (HInv loop)) = observe (HId ())
Proof
  EVAL_TAC
QED

val _ = List.app (fn (name,th) => if null (hyp th) then () else raise Fail name)
  (DB.thms "residentLockFace");
