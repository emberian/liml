Theory uniformStrategyGame
Ancestors
  uniformStrategy dynamicGame residentDynamics list pair arithmetic option

(* Forget the opponent's implementation but retain every one of its moves.
   Only the resident is forced to choose uniformly on its observation. *)
Definition ugs_run_def:
  ugs_run view pol H (GStop p) hist env s tr w r = drun H p env s tr w r /\
  ugs_run view pol H (GResident p q) hist env s tr w r =
    (if pol (view hist)
     then ?u. tr = Arm T::u /\ ugs_run view pol H q (T::hist) env s u w r
     else ?u. tr = Arm F::u /\ ugs_run view pol H p (F::hist) env s u w r) /\
  ugs_run view pol H (GOpponent p q) hist env s tr w r =
    ((?u. tr = Arm F::u /\ ugs_run view pol H p (F::hist) env s u w r) \/
     (?u. tr = Arm T::u /\ ugs_run view pol H q (T::hist) env s u w r))
End

Theorem ugs_forget_enemy:
  !g hist tr. dg_play view pol enemy H g hist env s tr w r ==>
              ugs_run view pol H g hist env s tr w r
Proof
  Induct >> rw[dg_play_def,ugs_run_def] >> metis_tac[]
QED

Theorem ugs_future_enemy:
  !g hist tr e d.
    (!h. LENGTH hist <= LENGTH h ==> e h = d h) ==>
    (dg_play view pol e H g hist env s tr w r <=>
     dg_play view pol d H g hist env s tr w r)
Proof
  Induct >> rpt gen_tac >> strip_tac >> simp[dg_play_def] >>
  TRY (`e hist = d hist` by simp[]) >>
  BasicProvers.every_case_tac >> gvs[] >>
  metis_tac[listTheory.LENGTH,arithmeticTheory.LESS_EQ_TRANS,arithmeticTheory.LESS_EQ_SUC_REFL]
QED

Theorem ugs_install_head:
  dg_play view pol e H g (b::hist) env s tr w r ==>
  dg_play view pol (λh. if h = hist then b else e h) H g (b::hist) env s tr w r
Proof
  strip_tac >>
  mp_tac (Q.SPECL [`g`,`b::hist`,`tr`,`e`,`λh. if h = hist then b else e h`]
            ugs_future_enemy) >>
  impl_tac >- (rw[] >> gvs[]) >> simp[]
QED

Theorem ugs_enemy_left:
  dg_play view pol e H p (F::hist) env s tr w r ==>
  ?d. dg_play view pol d H (GOpponent p q) hist env s (Arm F::tr) w r
Proof
  strip_tac >> qexists_tac `λh. if h = hist then F else e h` >>
  mp_tac (Q.INST [`b` |-> `F`, `g` |-> `p`] ugs_install_head) >>
  simp[dg_play_def]
QED

Theorem ugs_enemy_right:
  dg_play view pol e H q (T::hist) env s tr w r ==>
  ?d. dg_play view pol d H (GOpponent p q) hist env s (Arm T::tr) w r
Proof
  strip_tac >> qexists_tac `λh. if h = hist then T else e h` >>
  mp_tac (Q.INST [`b` |-> `T`, `g` |-> `q`] ugs_install_head) >>
  simp[dg_play_def]
QED

Theorem ugs_realize_enemy:
  !g hist tr. ugs_run view pol H g hist env s tr w r ==>
              ?e. dg_play view pol e H g hist env s tr w r
Proof
  Induct
  >- simp[ugs_run_def,dg_play_def]
  >- (rw[ugs_run_def,dg_play_def] >> metis_tac[])
  >> rw[ugs_run_def] >> metis_tac[ugs_enemy_left,ugs_enemy_right]
QED

Theorem ugs_all_enemies:
  (!enemy tr w r. dg_play view pol enemy H g hist env s tr w r ==> payoff tr w r) <=>
  (!tr w r. ugs_run view pol H g hist env s tr w r ==> payoff tr w r)
Proof metis_tac[ugs_realize_enemy,ugs_forget_enemy]
QED

(* Compile an adaptive resident game at an arbitrary current history. The
   leaf checker quantifies over the finite interpreter's actual outcomes.
   Each move extends both the history visible to later actors and the
   trace passed to the final payoff. No hidden payoff oracle is needed. *)
Definition ugs_compile_def:
  ugs_compile view H (GStop p) hist env s pay =
    USStop (EVERY (λ(tr,w,r). pay tr w r) (dexec H p env s)) /\
  ugs_compile view H (GResident p q) hist env s pay =
    USAny (USGuard (view hist) 0
           (ugs_compile view H p (F::hist) env s (λtr w r. pay (Arm F::tr) w r)))
          (USGuard (view hist) 1
           (ugs_compile view H q (T::hist) env s (λtr w r. pay (Arm T::tr) w r))) /\
  ugs_compile view H (GOpponent p q) hist env s pay =
    USAll (ugs_compile view H p (F::hist) env s (λtr w r. pay (Arm F::tr) w r))
          (ugs_compile view H q (T::hist) env s (λtr w r. pay (Arm T::tr) w r))
End

Theorem ugs_binary_exact:
  !g hist pay.
  us_holds (λx. if pol x then 1 else 0) (ugs_compile view H g hist env s pay) <=>
  !tr w r. ugs_run view pol H g hist env s tr w r ==> pay tr w r
Proof
  Induct
  >- simp[ugs_compile_def,us_holds_def,ugs_run_def,drun_def,EVERY_MEM,FORALL_PROD]
  >- (rpt gen_tac >> Cases_on `pol (view hist)` >>
      simp[ugs_compile_def,us_holds_def,ugs_run_def] >> metis_tac[])
  >> simp[ugs_compile_def,us_holds_def,ugs_run_def] >> metis_tac[]
QED

(* A partial numeric table need only choose a legal binary action at the
   resident nodes it actually reaches. Its other entries are irrelevant. *)
Theorem ugs_binary_decode:
  !g hist pay. us_holds f (ugs_compile view H g hist env s pay) ==>
       us_holds (λx. if f x = 1 then 1 else 0) (ugs_compile view H g hist env s pay)
Proof
  Induct >> rpt gen_tac >> simp[ugs_compile_def,us_holds_def] >>
  Cases_on `f (view hist) = 1` >> simp[] >> metis_tac[]
QED

Theorem ugs_policy_wins:
  us_holds f (ugs_compile view H g hist env s pay) ==>
  !enemy tr w r. dg_play view (λx. f x = 1) enemy H g hist env s tr w r ==> pay tr w r
Proof
  strip_tac >> simp[ugs_all_enemies] >>
  mp_tac (Q.SPECL [`g`,`hist`,`pay`]
    (Q.INST [`pol` |-> `λx. f x = 1`] ugs_binary_exact)) >>
  simp[] >> metis_tac[ugs_binary_decode]
QED

Theorem ugs_synthesis_exact:
  IS_SOME (us_solve (ugs_compile view H g hist env s pay)) <=>
  dg_win view H g hist env s pay
Proof
  rw[us_solve_exists,dg_win_def] >> eq_tac >> strip_tac
  >- (qexists_tac `λx. f x = 1` >> metis_tac[ugs_policy_wins])
  >> qexists_tac `λx. if policy x then 1 else 0` >>
  simp[ugs_binary_exact,GSYM ugs_all_enemies] >> metis_tac[]
QED

Theorem ugs_winning_table:
  us_solve (ugs_compile view H g hist env s pay) = SOME row /\ us_matches f row ==>
  !enemy tr w r. dg_play view (λx. f x = 1) enemy H g hist env s tr w r ==> pay tr w r
Proof metis_tac[ugs_policy_wins,us_solve_guarantee]
QED

Theorem ugs_refuted:
  us_solve (ugs_compile view H g hist env s pay) = NONE <=>
  !pol. ?e tr w r. dg_play view pol e H g hist env s tr w r /\ ~pay tr w r
Proof
  `IS_SOME (us_solve (ugs_compile view H g hist env s pay)) <=> dg_win view H g hist env s pay`
    by simp[ugs_synthesis_exact] >>
  Cases_on `us_solve (ugs_compile view H g hist env s pay)` >> fs[dg_win_def] >> metis_tac[]
QED

(* Inspect a losing policy constructively. The trace contains the concrete
   opponent's branches and the actual effects and result of the leaf. *)
Definition ugs_outcomes_def:
  ugs_outcomes view pol H (GStop p) hist env s = dexec H p env s /\
  ugs_outcomes view pol H (GResident p q) hist env s =
    (if pol (view hist)
     then dprefix (Arm T) (ugs_outcomes view pol H q (T::hist) env s)
     else dprefix (Arm F) (ugs_outcomes view pol H p (F::hist) env s)) /\
  ugs_outcomes view pol H (GOpponent p q) hist env s =
    dprefix (Arm F) (ugs_outcomes view pol H p (F::hist) env s) ++
    dprefix (Arm T) (ugs_outcomes view pol H q (T::hist) env s)
End

Theorem ugs_outcomes_exact:
  !g hist tr. MEM (tr,w,r) (ugs_outcomes view pol H g hist env s) <=>
              ugs_run view pol H g hist env s tr w r
Proof
  Induct >> simp[ugs_outcomes_def,ugs_run_def,drun_def,dprefix_def,member_prefix] >>
  rpt gen_tac >> Cases_on `pol (view hist)` >>
  simp[dprefix_def,member_prefix]
QED

Definition ugs_counter_def:
  ugs_counter view pol H g hist env s pay =
    FIND (λ(tr,w,r). ~pay tr w r) (ugs_outcomes view pol H g hist env s)
End

Triviality ugs_find_none:
  !xs. FIND pred xs = NONE <=> !v. MEM v xs ==> ~pred v
Proof Induct >> simp[FIND_thm] >> metis_tac[]
QED

Triviality ugs_find_some:
  !xs v. FIND pred xs = SOME v ==> MEM v xs /\ pred v
Proof Induct >> simp[FIND_thm] >> rw[] >> gvs[]
QED

Theorem ugs_no_counter:
  ugs_counter view pol H g hist env s pay = NONE <=>
    !enemy tr w r. dg_play view pol enemy H g hist env s tr w r ==> pay tr w r
Proof
  simp[ugs_counter_def,ugs_find_none,ugs_all_enemies,FORALL_PROD,ugs_outcomes_exact]
QED

Theorem ugs_counter_play:
  ugs_counter view pol H g hist env s pay = SOME (tr,w,r) ==>
    ~pay tr w r /\ ?e. dg_play view pol e H g hist env s tr w r
Proof
  simp[ugs_counter_def] >> strip_tac >>
  drule ugs_find_some >> simp[ugs_outcomes_exact] >> metis_tac[ugs_realize_enemy]
QED
