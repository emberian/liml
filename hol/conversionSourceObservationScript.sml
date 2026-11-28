Theory conversionSourceObservation
Ancestors
  conversionSource openImage arithmetic list option pair

(* A fact names the cut at which a guard was observed. Committing a
   primitive preserves that cut but shifts its name in the history. *)
Datatype:
  cso_fact = CSFact cs_phase num num bool
End

Definition cso_older_def[simp]:
  cso_older CSNow = CSPast 0 /\
  cso_older (CSPast k) = CSPast (SUC k)
End

Definition cso_shift_def[simp]:
  cso_shift (CSFact ph k v answer) = CSFact (cso_older ph) k v answer
End

(* A positive equality also settles other equality tests at that field.
   A negative test only settles the particular value it ruled out. *)
Definition cso_predict_def:
  cso_predict ph k v (CSFact ph' k' v' b) =
    if ph = ph' /\ k = k' /\ (b \/ v = v') then SOME (b /\ v = v') else NONE
End

Definition cso_known_def[simp]:
  cso_known [] ph k v = NONE /\
  cso_known (f::fs) ph k v =
    case cso_predict ph k v f of
      NONE => cso_known fs ph k v | SOME b => SOME b
End

Definition cso_prune_def:
  cso_prune fs CSStop = CSStop /\
  cso_prune fs (CSNext ph a next) = CSNext ph a (cso_prune (MAP cso_shift fs) next) /\
  cso_prune fs (CSCase ph k v t f) =
    case cso_known fs ph k v of
      NONE => CSCase ph k v (cso_prune (CSFact ph k v T::fs) t)
                            (cso_prune (CSFact ph k v F::fs) f)
    | SOME b => if b then cso_prune fs t else cso_prune fs f
End

Definition cso_normal_def:
  (cso_normal fs CSStop <=> T) /\
  (cso_normal fs (CSNext ph a next) <=> cso_normal (MAP cso_shift fs) next) /\
  (cso_normal fs (CSCase ph k v t f) <=>
    cso_known fs ph k v = NONE /\
    cso_normal (CSFact ph k v T::fs) t /\ cso_normal (CSFact ph k v F::fs) f)
End

Theorem cso_normalize:
  !p fs. cso_normal fs (cso_prune fs p)
Proof
  Induct >> simp[cso_normal_def,cso_prune_def] >>
  rpt gen_tac >> BasicProvers.every_case_tac >> simp[cso_normal_def]
QED

Theorem cso_normal_fixed:
  !p fs. cso_normal fs p ==> cso_prune fs p = p
Proof
  Induct >> simp[cso_normal_def,cso_prune_def]
QED

Theorem cso_idempotent:
  cso_prune fs (cso_prune fs p) = cso_prune fs p
Proof
  metis_tac[cso_normal_fixed,cso_normalize]
QED

Definition cso_cases_def[simp]:
  cso_cases CSStop = 0n /\
  cso_cases (CSNext ph op p) = cso_cases p /\
  cso_cases (CSCase ph k v t f) = SUC (cso_cases t + cso_cases f)
End

Theorem cso_never_adds_tests:
  !p fs. cso_cases (cso_prune fs p) <= cso_cases p
Proof
  Induct >> simp[cso_prune_def] >> rpt gen_tac >>
  BasicProvers.every_case_tac >> simp[] >> fs[] >> metis_tac[LESS_EQ_MONO,SUC_ADD_SYM,LESS_EQ_LESS_EQ_MONO,LESS_EQ_ADD,LESS_EQ_TRANS,LESS_EQ_SUC_REFL,ADD_COMM]
QED

Definition cso_holds_def:
  cso_holds read st (CSFact ph k v answer) <=>
    cs_condition read ph k v st = SOME answer
End

Theorem cso_old_at[simp]:
  cs_at (cso_older ph) (x::hist) = cs_at ph hist
Proof
  Cases_on `ph` >> simp[cs_at_def,oi_fetch_def,ONE]
QED

Theorem cso_fact_shift:
  !fact. st'.cs_history = next::st.cs_history ==>
    (cso_holds read st' (cso_shift fact) <=> cso_holds read st fact)
Proof
  Cases >> simp[cso_holds_def,cs_condition_def]
QED

Theorem cso_step_push:
  cs_step act ph op st = (CSOK,st') ==> ?z. st'.cs_history = z::st.cs_history
Proof
  simp[cs_step_def] >> BasicProvers.every_case_tac >> simp[] >> strip_tac >> gvs[]
QED

Theorem cso_after_success:
  cs_step act ph op st = (CSOK,st') ==>
  EVERY (cso_holds read st) fs ==> EVERY (cso_holds read st') (MAP cso_shift fs)
Proof
  strip_tac >> drule cso_step_push >> strip_tac >>
  strip_tac >> simp[EVERY_MEM,MEM_MAP,PULL_EXISTS] >>
  rpt strip_tac >> imp_res_tac cso_fact_shift >> fs[EVERY_MEM]
QED

Theorem cso_predict_valid:
  !f. cso_holds read st f /\ cso_predict ph k v f = SOME b ==>
      cs_condition read ph k v st = SOME b
Proof
  Cases >> simp[cso_holds_def,cso_predict_def,cs_condition_def] >>
  BasicProvers.every_case_tac >> gvs[] >> rpt strip_tac >> gvs[] >> metis_tac[SOME_11]
QED

Theorem cso_known_valid:
  !fs. EVERY (cso_holds read st) fs /\ cso_known fs ph k v = SOME b ==>
       cs_condition read ph k v st = SOME b
Proof
  Induct >> simp[] >> gen_tac >> Cases_on `cso_predict ph k v h` >>
  simp[] >> rpt strip_tac >> gvs[] >> irule cso_predict_valid >> qexists_tac `h` >> simp[]
QED

Theorem cso_exec_prune:
  !p st fs. EVERY (cso_holds read st) fs ==>
    cs_exec read act (cso_prune fs p) st = cs_exec read act p st
Proof
  Induct >> simp[cs_exec_def,cso_prune_def] >-
    (rpt gen_tac >> Cases_on `cs_step act c0 a st` >> Cases_on `q` >>
     simp[cs_bind_def] >> strip_tac >> first_x_assum irule >> drule_all cso_after_success >> simp[]) >>
  rpt gen_tac >> strip_tac >>
  Cases_on `cso_known fs c1 n0 n` >> simp[cs_exec_def,cs_branch_def] >-
    (Cases_on `cs_condition read c1 n0 n st` >> simp[] >>
     Cases_on `x` >> fs[cso_holds_def]) >>
  drule_all cso_known_valid >> strip_tac >> simp[] >> Cases_on `x` >> simp[]
QED

Definition cso_compile_def:
  cso_compile source = cso_prune [] (cs_compile source)
End

Theorem cso_compile_exact:
  cs_exec read act (cso_compile p) st = cs_eval read act p st
Proof
  simp[cso_compile_def,cs_compile_exact,cso_exec_prune]
QED

Theorem cso_older_neq[simp]:
  cso_older ph <> ph
Proof
  Cases_on `ph` >> simp[]
QED

Theorem cso_decision_rebased:
  cs_step act via a st = (CSOK,st') ==>
  cs_condition read (cso_older ph) k v st' = cs_condition read ph k v st
Proof
  strip_tac >> drule cso_step_push >> strip_tac >> simp[cs_condition_def]
QED

(* Exact ordering criterion, even for failed guards or failed primitives.
   When the old cut does not exist, performing the step first is equivalent
   only if it already fails on that same phase without changing the state. *)
Theorem cso_factor_exact:
  (cs_exec read act (CSNext via a (CSCase (cso_older ph) k v p q)) st =
   cs_exec read act (CSCase ph k v (CSNext via a p) (CSNext via a q)) st) <=>
  IS_SOME (cs_condition read ph k v st) \/ cs_step act via a st = (CSNoCut ph,st)
Proof
  Cases_on `cs_step act via a st` >> Cases_on `q'` >>
  TRY (drule cso_step_push >> disch_then (qx_choose_then `next` assume_tac) >>
       `cs_condition read (cso_older ph) k v r = cs_condition read ph k v st` by
         simp[cs_condition_def]) >>
  Cases_on `cs_condition read ph k v st` >>
  gvs[cs_exec_def,cs_branch_def,cs_bind_def] >> BasicProvers.every_case_tac >> gvs[]
QED

(* Moving a current-field guard through a primitive without aging it can
   change the number of successful conversions and their observable path. *)
Theorem cso_unshifted_counterexample:
  let st = <| cs_history := [0n]; cs_path := []; cs_fuel := 2 |>;
      read = (λ(s:num) (k:num). SOME s);
      act = (λ(current:num) (chosen:num) (a:num). (INR 1n : unit + num));
      yes = CSNext CSNow 2n CSStop;
      after = CSNext CSNow 1n (CSCase CSNow 0 0 yes CSStop);
      before = CSCase CSNow 0 0 (CSNext CSNow 1n yes) (CSNext CSNow 1n CSStop)
  in LENGTH (SND (cs_exec read act after st)).cs_path = 1 /\
     LENGTH (SND (cs_exec read act before st)).cs_path = 2
Proof
  EVAL_TAC
QED

Theorem cso_source_factor_exact:
  (cs_eval read act (CSSeq (CSDo via a) (CSIf (cso_older ph) k v p q)) st =
   cs_eval read act (CSIf ph k v (CSSeq (CSDo via a) p) (CSSeq (CSDo via a) q)) st) <=>
  IS_SOME (cs_condition read ph k v st) \/ cs_step act via a st = (CSNoCut ph,st)
Proof
  simp[GSYM cs_compile_exact,cs_compile_def,cs_lower_def,cso_factor_exact]
QED

(* Across one step the old comparison is redundant; repeating the very
   same surface spelling at the new current cut is still an observation. *)
Theorem cso_prunes_historical_copy:
  cso_prune [] (CSCase CSNow k v
    (CSNext CSNow a (CSCase (CSPast 0) k v yes no)) CSStop) =
  CSCase CSNow k v (CSNext CSNow a (cso_prune [CSFact (CSPast 0) k v T] yes)) CSStop
Proof
  simp[cso_prune_def,cso_predict_def]
QED

Theorem cso_new_current_unknown:
  cso_known (MAP cso_shift fs) CSNow k v = NONE
Proof
  Induct_on `fs` >> simp[] >> Cases >> Cases_on `c` >> simp[cso_predict_def]
QED
