Theory strategyEnactmentTotal
Ancestors
  strategyEnactment frontierReplay uniformStrategy arithmetic list pair option

(* The opponent receives its own past choices. The resident still reads
   only its declared observation, even when the opponent could distinguish
   two histories that the resident cannot. *)
Definition se_accept_def:
  se_accept ok e h (SEEnd b) = b /\
  se_accept ok e h (SEAct k a p) = (ok k a /\ se_accept ok e h p) /\
  se_accept ok e h (SEFork p q) =
    (if e h then se_accept ok e (T::h) q else se_accept ok e (F::h) p)
End

Triviality seen_below:
  !p h e d.
    (!u. LENGTH h <= LENGTH u ==> e u = d u) ==>
    (se_accept ok e h p <=> se_accept ok d h p)
Proof
  Induct >> rpt gen_tac >> strip_tac >> simp[se_accept_def] >>
  TRY (`e h = d h` by simp[]) >> BasicProvers.every_case_tac >> gvs[] >>
  metis_tac[LENGTH,LESS_EQ_TRANS,LESS_EQ_SUC_REFL]
QED

Triviality se_install:
  se_accept ok (λu. if u = h then b else e u) (b::h) p = se_accept ok e (b::h) p
Proof
  irule seen_below >> rw[] >> gvs[]
QED

Triviality se_both:
  (!e. se_accept ok e h (SEFork p q)) <=>
  (!e. se_accept ok e (F::h) p) /\ (!e. se_accept ok e (T::h) q)
Proof
  eq_tac
  >- (strip_tac >> conj_tac >> gen_tac >| [
        first_x_assum (qspec_then `λu. if u=h then F else e u` mp_tac),
        first_x_assum (qspec_then `λu. if u=h then T else e u` mp_tac)] >>
      simp[se_accept_def,se_install])
  >> simp[se_accept_def] >> metis_tac[]
QED

Definition se_require_def:
  se_require ok (SEEnd b) = b /\
  se_require ok (SEAct k a p) = (ok k a /\ se_require ok p) /\
  se_require ok (SEFork p q) = (se_require ok p /\ se_require ok q)
End

Theorem se_against_all:
  !p h. se_require ok p <=> !e. se_accept ok e h p
Proof
  Induct >> simp[se_require_def,se_accept_def,se_both] >> metis_tac[]
QED

(* Finite structural fuel counts actual interactions. Compilation has
   already selected each existential alternative. *)
Definition se_budget_def:
  se_budget (SEEnd b) = 0 /\
  se_budget (SEAct k a p) = SUC (se_budget p) /\
  se_budget (SEFork p q) = SUC (MAX (se_budget p) (se_budget q))
End

Definition se_host_def:
  se_host e grants (SEOpp h) = SOME (e h) /\
  se_host e grants (SEPermit k a) = grants k a
End
Definition se_cursor_def:
  se_cursor f e grants n s = SND (af_walk (se_step f) (se_host e grants) n s)
End

Triviality se_cursor_zero[simp]:
  se_cursor f e grants 0 s = s
Proof
  simp[se_cursor_def,af_walk_def]
QED

Triviality se_cursor_suc:
  se_cursor f e grants (SUC n) s =
  case af_transition (se_step f) (se_host e grants) s of NONE => s
    | SOME (edge,v) => se_cursor f e grants n v
Proof
  simp[se_cursor_def,af_walk_def] >>
  Cases_on `af_transition (se_step f) (se_host e grants) s` >>
  simp[] >> PairCases_on `x` >> simp[] >> pairarg_tac >> simp[]
QED

Triviality se_cursor_refused[simp]:
  se_cursor f e grants n (SERefused k a) = SERefused k a
Proof
  Cases_on `n` >> simp[se_cursor_suc,af_transition_def,se_step_def]
QED

Theorem se_run_budget:
  !p n h. se_budget p <= n ==>
    ((?last. se_cursor f e grants n (SEAt h p) = SEAt last (SEEnd T)) <=>
     se_accept (λk a. f k = a /\ grants k a = SOME T) e h p)
Proof
  Induct
  >- (gen_tac >> Cases >> simp[se_cursor_suc,af_transition_def,se_step_def,se_budget_def,se_accept_def])
  >- (gen_tac >> gen_tac >> rename1 `SEAct k a p` >>
      Cases >> simp[se_budget_def,se_accept_def,se_cursor_suc,af_transition_def,se_step_def,
                    se_host_def] >> rpt strip_tac >>
      Cases_on `f k = a` >> gvs[se_host_def] >> Cases_on `grants k (f k)` >> gvs[se_host_def] >>
      Cases_on `x` >> gvs[])
  >> Cases >> simp[se_budget_def,se_accept_def,se_cursor_suc,af_transition_def,se_step_def,se_host_def] >>
  rpt strip_tac >> Cases_on `e h` >> gvs[] >> fs[MAX_LE]
QED

Definition se_enabled_def:
  se_enabled f grants p h <=>
    !enemy. ?last.
      se_cursor f enemy grants (se_budget p) (SEAt h p) = SEAt last (SEEnd T)
End

Theorem se_enabled_exact:
  se_enabled f grants p h <=>
  se_require (λk a. f k = a /\ grants k a = SOME T) p
Proof
  simp[se_enabled_def,se_run_budget,se_against_all]
QED

Triviality se_positive:
  !p. se_require (λk a. f k = a) p = se_good f p
Proof
  Induct >> simp[se_good_def,se_require_def]
QED

(* The physical machine, including all opponent moves and every policy action,
   decides at the finite structural bound. The converse supplies an opponent
   for any falsely claimed universally winning deployed policy. *)
Theorem se_physical_synthesis:
  IS_SOME (us_solve t) <=>
  ?f. se_enabled f (λk a. SOME T) (se_compile f t) h
Proof
  simp[se_enabled_exact,se_positive,se_plan_correct,us_solve_exists]
QED

Definition se_gate_def:
  se_gate (SEEnd b) k a = F /\
  se_gate (SEAct j b p) k a = ((k = j /\ a = b) \/ se_gate p k a) /\
  se_gate (SEFork p q) k a = (se_gate p k a \/ se_gate q k a)
End

Triviality se_gate_suffices:
  !p. se_good f p ==>
    (se_require ok p <=> !k a. se_gate p k a ==> ok k a)
Proof
  Induct >> simp[se_good_def,se_require_def,se_gate_def] >> metis_tac[]
QED

(* A full grant to an unselected existential alternative is irrelevant.
   Inside the residual plan each remaining adversarial branch is possible.
   A retained policy may be replaced on every observation outside this set. *)
Theorem se_redeploy_exact:
  se_good original plan ==>
    (se_enabled replacement grants plan history <=>
      !k a. se_gate plan k a ==> replacement k = a /\ grants k a = SOME T)
Proof
  strip_tac >> simp[se_enabled_exact] >>
  mp_tac (Q.SPEC `plan` (Q.INST [`f` |-> `original`,
    `ok` |-> `λk a. replacement k = a /\ grants k a = SOME T`] se_gate_suffices)) >> simp[]
QED

Theorem se_solved_redeployment:
  us_solve t = SOME row ==>
  (se_enabled replacement grants (se_compile (us_policy row) t) h <=>
   !k a. se_gate (se_compile (us_policy row) t) k a ==>
         replacement k = a /\ grants k a = SOME T)
Proof
  strip_tac >> irule se_redeploy_exact >>
  metis_tac[se_plan_correct,us_solve_guarantee]
QED

Definition se_past_def:
  se_past archived grants (SEOpp h) = archived h /\
  se_past archived grants (SEPermit k a) = grants k a
End

(* A living image stores a pending program as well as the consumed tape.
   Revalidate both against the receiving vat's history and present grants.
   The continued run uses those same grants and takes its next environmental
   choices from the live opponent. *)
Definition se_reopen_def:
  se_reopen g archived grants s tape h p enemy =
    if af_walk (se_step g) (se_past archived grants) (LENGTH tape) s =
       (tape,SEAt h p)
    then SOME (se_cursor g enemy grants (se_budget p) (SEAt h p))
    else NONE
End

Theorem se_live_strategy_transfer:
  af_run (se_step before) db s tape (SEAt h p) /\ se_good original p ==>
  ((!enemy. ?last. se_reopen after archived grants s tape h p enemy =
                         SOME (SEAt last (SEEnd T))) <=>
   EVERY (λ(q,b). se_agrees after q) tape /\
   (!q. q IN af_reads tape ==> se_past archived grants q = db q) /\
   (!k a. se_gate p k a ==> after k = a /\ grants k a = SOME T))
Proof
  strip_tac >>
  `(af_walk (se_step after) (se_past archived grants) (LENGTH tape) s =
        (tape,SEAt h p)) <=>
   EVERY (λ(q,b). se_agrees after q) tape /\
   (!q. q IN af_reads tape ==> se_past archived grants q = db q)`
    by metis_tac[af_walk_exact,se_transfer_prefix] >>
  `se_enabled after grants p h <=>
    !k a. se_gate p k a ==> after k = a /\ grants k a = SOME T`
    by metis_tac[se_redeploy_exact] >>
  Cases_on `af_walk (se_step after) (se_past archived grants) (LENGTH tape) s =
             (tape,SEAt h p)` >> fs[se_reopen_def,se_enabled_def] >> metis_tac[]
QED
