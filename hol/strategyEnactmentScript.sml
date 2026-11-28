Theory strategyEnactment
Ancestors
  frontierReplay uniformStrategy list option pair sum

(* Resolve existential proof choices while planning. A deployed image contains
   only the selected subarena, policy decisions and genuinely adversarial
   branches. No evaluator of future outcomes is needed at an execution cut. *)
Datatype:
  seplan = SEEnd bool | SEAct num num seplan | SEFork seplan seplan
End

Definition se_compile_def:
  se_compile f (USStop b) = SEEnd b /\
  se_compile f (USGuard k a t) = SEAct k a (se_compile f t) /\
  se_compile f (USAny t u) =
    (if us_holds f t then se_compile f t else se_compile f u) /\
  se_compile f (USAll t u) = SEFork (se_compile f t) (se_compile f u)
End

Definition se_good_def:
  se_good f (SEEnd b) = b /\
  se_good f (SEAct k a t) = (f k = a /\ se_good f t) /\
  se_good f (SEFork t u) = (se_good f t /\ se_good f u)
End

Theorem se_plan_correct:
  !t. se_good f (se_compile f t) <=> us_holds f t
Proof
  Induct >> simp[se_compile_def,se_good_def,us_holds_def] >>
  rw[] >> gvs[]
QED

(* The environment may choose independently on different visits to the same
   scenario. An action grant is stable within one cut, addressed by the
   observation available to the actor and the action proposed at that point. *)
Datatype:
  sekey = SEOpp (bool list) | SEPermit num num
End
Datatype:
  sestate = SEAt (bool list) seplan | SERefused num num
End
Datatype:
  seout = SEValue bool | SERevoked num num | SEWrongPolicy num num
End

Definition se_step_def:
  se_step (f:num -> num) (SEAt h (SEEnd b)) = INL (SEValue b) /\
  se_step f (SEAt h (SEAct k a p)) =
    (if f k = a then
       INR (SEPermit k a, λapproved. if approved then SEAt h p else SERefused k a)
     else INL (SEWrongPolicy k a)) /\
  se_step f (SEAt h (SEFork p q)) =
    INR (SEOpp h, λb. SEAt (b::h) (if b then q else p)) /\
  se_step f (SERefused k a) = INL (SERevoked k a)
End

Definition se_tape_def:
  se_tape enemy h (SEEnd b) = [] /\
  se_tape enemy h (SEAct k a t) = (SEPermit k a,T)::se_tape enemy h t /\
  se_tape enemy h (SEFork p q) =
    (if enemy h then (SEOpp h,T)::se_tape enemy (T::h) q
     else (SEOpp h,F)::se_tape enemy (F::h) p)
End
Definition se_tip_def:
  se_tip enemy h (SEEnd b) = (h,b) /\
  se_tip enemy h (SEAct k a t) = se_tip enemy h t /\
  se_tip enemy h (SEFork p q) =
    (if enemy h then se_tip enemy (T::h) q else se_tip enemy (F::h) p)
End

Definition se_reference_def:
  se_reference enemy (SEOpp h) = SOME (enemy h) /\
  se_reference enemy (SEPermit k a) = SOME T
End

Definition se_agrees_def:
  se_agrees (f:num -> num) (SEOpp h) = T /\
  se_agrees f (SEPermit k a) = (f k = a)
End

(* This equivalence also applies to partial or losing plans. The record
   concerns a particular branch, including its final hidden history and leaf. *)
Theorem se_archive_control:
  !p h. (af_control (se_step f) (SEAt h p) (se_tape enemy h p) =
           SOME (SEAt (FST (se_tip enemy h p)) (SEEnd (SND (se_tip enemy h p))))) <=>
         EVERY (λ(q,b). se_agrees f q) (se_tape enemy h p)
Proof
  Induct >> rw[se_tape_def,se_tip_def,se_step_def,af_control_def,af_next_def,se_agrees_def] >>
  CASE_TAC >> gvs[se_step_def]
QED

Theorem se_archive_exact:
  af_run (se_step f) db (SEAt h p) (se_tape enemy h p)
    (SEAt (FST (se_tip enemy h p)) (SEEnd (SND (se_tip enemy h p)))) <=>
  EVERY (λ(q,b). se_agrees f q) (se_tape enemy h p) /\
  af_valid db (se_tape enemy h p)
Proof
  simp[af_run_def,se_archive_control]
QED

Theorem se_reference_answers:
  !p h. af_valid (se_reference enemy) (se_tape enemy h p)
Proof
  Induct >> rw[af_valid_def,se_tape_def,se_reference_def] >> fs[af_valid_def]
QED

Theorem se_good_path:
  !p h. se_good f p ==> SND (se_tip enemy h p) /\
         EVERY (λ(q,b). se_agrees f q) (se_tape enemy h p)
Proof
  Induct >> rw[se_good_def,se_tip_def,se_tape_def,se_agrees_def] >> gvs[]
QED

Theorem se_solved_enacts:
  us_solve t = SOME row /\ us_matches f row /\ p = se_compile f t ==>
    SND (se_tip enemy h p) /\
    af_run (se_step f) (se_reference enemy) (SEAt h p) (se_tape enemy h p)
      (SEAt (FST (se_tip enemy h p)) (SEEnd T))
Proof
  strip_tac >>
  `se_good f p` by metis_tac[se_plan_correct,us_solve_guarantee] >>
  `SND (se_tip enemy h p) /\
    EVERY (λ(q,b). se_agrees f q) (se_tape enemy h p)` by metis_tac[se_good_path] >>
  `af_run (se_step f) (se_reference enemy) (SEAt h p) (se_tape enemy h p)
      (SEAt (FST (se_tip enemy h p)) (SEEnd (SND (se_tip enemy h p))))`
    by simp[se_archive_exact,se_reference_answers] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qpat_x_assum `af_run _ _ _ _ _` mp_tac >>
  qpat_x_assum `SND _` (fn th => PURE_REWRITE_TAC [EQT_INTRO th]) >> simp[]
QED

(* Reinstalling a policy can change future moves. A prefix constrains
   precisely its recorded actor decisions. Opponent choices are supplied
   by the database and never inferred from the replacement policy. *)
Theorem se_reinstall_next:
  af_next (se_step f) s q a = SOME v ==>
  af_next (se_step g) s q a = (if se_agrees g q then SOME v else NONE)
Proof
  Cases_on `s` >> simp[se_step_def,af_next_def] >>
  rename1 `SEAt h p` >> Cases_on `p` >>
  rw[se_step_def,af_next_def] >> gvs[se_agrees_def]
QED

Theorem se_reinstall_control:
  !t s u. af_control (se_step f) s t = SOME u ==>
    af_control (se_step g) s t =
      if EVERY (λ(q,b). se_agrees g q) t then SOME u else NONE
Proof
  Induct >- simp[af_control_def] >>
  gen_tac >> PairCases_on `h` >> rpt gen_tac >> simp[af_control_def] >>
  Cases_on `af_next (se_step f) s h0 h1` >> simp[] >>
  strip_tac >>
  `af_next (se_step g) s h0 h1 = (if se_agrees g h0 then SOME x else NONE)`
    by metis_tac[se_reinstall_next] >>
  Cases_on `se_agrees g h0` >> simp[] >> metis_tac[]
QED

Theorem se_transfer_prefix:
  af_run (se_step f) db s t u ==>
  (af_run (se_step g) current s t u <=>
   EVERY (λ(q,b). se_agrees g q) t /\
   !q. q IN af_reads t ==> current q = db q)
Proof
  simp[af_run_def] >> strip_tac >>
  drule (Q.INST [`g` |-> `g`] se_reinstall_control) >>
  Cases_on `EVERY (λ(q,b). se_agrees g q) t` >> simp[] >>
  fs[af_valid_mem,af_read_mem] >> metis_tac[SOME_11]
QED

Triviality se_same_end:
  af_run (se_step f) db s t u /\ af_run (se_step g) current s t v ==> u = v
Proof
  simp[af_run_def] >> rpt strip_tac >>
  `af_control (se_step g) s t =
    (if EVERY (λ(q,b). se_agrees g q) t then SOME u else NONE)`
     by metis_tac[se_reinstall_control] >>
  Cases_on `EVERY (λ(q,b). se_agrees g q) t` >> fs[]
QED

Theorem se_transfer_continuation:
  af_run (se_step f) db s t u ==>
  (af_run (se_step g) current s (t ++ tail) target <=>
   EVERY (λ(q,b). se_agrees g q) t /\
   (!q. q IN af_reads t ==> current q = db q) /\
   af_run (se_step g) current u tail target)
Proof
  simp[af_run_append] >> metis_tac[se_same_end,se_transfer_prefix]
QED

Triviality se_refusing_reply:
  af_next (se_step g) s (SEPermit k a) T = SOME v ==>
  af_next (se_step g) s (SEPermit k a) F = SOME (SERefused k a)
Proof
  Cases_on `s` >> simp[se_step_def,af_next_def] >>
  rename1 `SEAt h p` >> Cases_on `p` >>
  rw[se_step_def,af_next_def] >> gvs[]
QED

(* A revoked authorisation is an explicit outcome and leaves a short
   receipt. The part after this action in the planning trace is immaterial. *)
Theorem se_revoked_at_slot:
  af_run (se_step f) db s (prefix ++ (SEPermit k a,T)::after) goal /\
  EVERY (λ(q,b). se_agrees g q) prefix /\
  (!q. q IN af_reads prefix ==> current q = db q) /\
  g k = a /\ current (SEPermit k a) = SOME F ==>
  af_run (se_step g) current s (prefix ++ [(SEPermit k a,F)]) (SERefused k a)
Proof
  simp[af_run_append,af_run_cons] >> rpt strip_tac >>
  qexists_tac `m` >> conj_tac >- metis_tac[se_transfer_prefix] >>
  simp[af_run_def,af_control_def,af_valid_def] >>
  irule se_refusing_reply >> qexists_tac `v` >>
  drule (Q.INST [`g` |-> `g`] se_reinstall_next) >> simp[se_agrees_def]
QED
