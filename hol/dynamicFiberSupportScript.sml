Theory dynamicFiberSupport
Ancestors dynamicLogic residentDynamics fiberEvidence list pred_set pair

(* A hidden initial world contributes the readings of its own successful
   runs. The reader can inspect the entire proof trace, world and return.
   An initial world with no success contributes the empty set. *)
Definition dfs_support_def:
  dfs_support H p env s read =
    {a | ?t w v. drun H p env s t w (Returned v) /\ read t w v = a}
End

Theorem dfs_modal:
  (ddia H p env s (λt w v. read t w v IN P) <=>
   ?a. a IN dfs_support H p env s read /\ a IN P) /\
  (dbox H p env s (λt w v. read t w v IN P) <=>
   dfs_support H p env s read SUBSET P)
Proof simp[dfs_support_def,ddia_def,dbox_def,SUBSET_DEF] >> metis_tac[]
QED

(* A contract may also inspect refusals, parked tickets and scope failures.
   The same family-of-sets criterion applies to the all-outcome transformer
   when the observation retains those results at the complete history. *)
Definition dfs_outcomes_def:
  dfs_outcomes H p env s history read =
    {a | ?t w r. drun H p env s t w r /\ read (history ++ t) w r = a}
End

Theorem dfs_weakest_precondition:
  dwp H p env s history (λt w r. read t w r IN P) <=>
  dfs_outcomes H p env s history read SUBSET P
Proof simp[dwp_exact,dfs_outcomes_def,SUBSET_DEF] >> metis_tac[]
QED

(* These are the fresh worlds for which the old proof that every world
   has a suitable continuation can give no guarantee for arbitrary tests.
   The two cuts can have different world types and different readers. *)
Definition dfs_uncovered_def:
  dfs_uncovered X A Y B = {y | y IN Y /\ ~?x. x IN X /\ A x SUBSET B y}
End

Theorem dfs_separating_test:
  y IN dfs_uncovered X A Y B <=>
  y IN Y /\ ?P. (!x. x IN X ==> ?a. a IN A x /\ a IN P) /\
                 ~(?a. a IN B y /\ a IN P)
Proof
  simp[dfs_uncovered_def,SUBSET_DEF] >> eq_tac >> strip_tac >> simp[] >>
  TRY (qexists_tac `COMPL (B y)` >> simp[] >> metis_tac[]) >> metis_tac[]
QED

(* Each side characterizes the same directed coverage. Reversing the cuts
   tests the converse direction without requiring a bijection of worlds. *)
Theorem dfs_diamond_transfer:
  dfs_uncovered X A Y B = {} <=>
  !P. (!x. x IN X ==> ?a. a IN A x /\ a IN P) ==>
      (!y. y IN Y ==> ?a. a IN B y /\ a IN P)
Proof simp[EXTENSION,dfs_separating_test] >> metis_tac[]
QED

Theorem dfs_box_reflection:
  dfs_uncovered X A Y B = {} <=>
  !P. (?y. y IN Y /\ B y SUBSET P) ==> (?x. x IN X /\ A x SUBSET P)
Proof
  simp[EXTENSION,dfs_uncovered_def] >> metis_tac[SUBSET_REFL,SUBSET_TRANS]
QED

Theorem dfs_transfer_pair:
  dfs_uncovered X A Y B = {} /\ dfs_uncovered Y B X A = {} <=>
  !P. ((!x. x IN X ==> ?a. a IN A x /\ a IN P) <=>
       (!y. y IN Y ==> ?a. a IN B y /\ a IN P)) /\
      ((?x. x IN X /\ A x SUBSET P) <=> (?y. y IN Y /\ B y SUBSET P))
Proof metis_tac[dfs_diamond_transfer,dfs_box_reflection]
QED

(* After a particular postcondition passed on all old worlds, only the
   uncovered fresh worlds can contain a failing continuation obligation.
   Every uncovered world really can fail for some such postcondition. *)
Theorem dfs_live_residual:
  residual (λx a. a IN A x) P X = {} ==>
  residual (λy a. a IN B y) P Y =
  residual (λy a. a IN B y) P (dfs_uncovered X A Y B)
Proof
  simp[residual_def,has_support_def,EXTENSION,dfs_uncovered_def,SUBSET_DEF] >>
  metis_tac[]
QED

Theorem dfs_box_residual:
  ~(?x. x IN X /\ A x SUBSET P) ==>
  {y | y IN Y /\ B y SUBSET P} = {y | y IN dfs_uncovered X A Y B /\ B y SUBSET P}
Proof simp[EXTENSION,dfs_uncovered_def] >> metis_tac[SUBSET_TRANS]
QED

Theorem dfs_residual_minimal:
  (dfs_uncovered X A Y B SUBSET D <=>
   !P. residual (λx a. a IN A x) P X = {} ==>
       residual (λy a. a IN B y) P Y SUBSET D)
Proof
  simp[dfs_separating_test,SUBSET_DEF,residual_def,has_support_def,EXTENSION] >>
  metis_tac[]
QED

Theorem dfs_run_transport:
  let A = (λs. dfs_support H p e s old);
      B = (λs. dfs_support G q f s fresh) in
  ((dfs_uncovered X A Y B = {}) <=>
    (!P. (!s. s IN X ==> ddia H p e s (λt w v. old t w v IN P)) ==>
         (!s. s IN Y ==> ddia G q f s (λt w v. fresh t w v IN P)))) /\
  ((dfs_uncovered X A Y B = {}) <=>
    (!P. (?s. s IN Y /\ dbox G q f s (λt w v. fresh t w v IN P)) ==>
         (?s. s IN X /\ dbox H p e s (λt w v. old t w v IN P))))
Proof
  PURE_REWRITE_TAC[LET_THM,dfs_modal] >> BETA_TAC >> conj_tac
  >- simp[dfs_diamond_transfer] >> simp[dfs_box_reflection]
QED

Theorem dfs_outcome_reflection:
  dfs_uncovered X (λs. dfs_outcomes H p e s h old)
                Y (λs. dfs_outcomes G q f s k fresh) = {} <=>
  !P. (?s. s IN Y /\ dwp G q f s k (λt w r. fresh t w r IN P)) ==>
      (?s. s IN X /\ dwp H p e s h (λt w r. old t w r IN P))
Proof simp[dfs_weakest_precondition,dfs_box_reflection]
QED

Theorem dfs_change_composes:
  dfs_uncovered X A Y B = {} /\ dfs_uncovered Y B Z C = {} ==>
  dfs_uncovered X A Z C = {}
Proof simp[EXTENSION,dfs_uncovered_def] >> metis_tac[SUBSET_TRANS]
QED

Definition dfs_suffix_def:
  dfs_suffix H q env read t w v =
    dfs_support H q (v::env) w (λu z a. read (t ++ u) z a)
End

Theorem dfs_bind_member:
  a IN dfs_support H (DBind p q) env s read <=>
  ?t w v. drun H p env s t w (Returned v) /\ a IN dfs_suffix H q env read t w v
Proof simp[dfs_suffix_def,dfs_support_def,run_bind] >> metis_tac[]
QED

(* A coarse terminal reader may be covered by several fresh continuations.
   The exact test therefore chooses the matching prefix after seeing a. *)
Theorem dfs_bind_cover_exact:
  dfs_support H (DBind p q) env s read SUBSET dfs_support G (DBind p' q') env' s' read' <=>
  !t w v a. drun H p env s t w (Returned v) /\ a IN dfs_suffix H q env read t w v ==>
    ?t' w' v'. drun G p' env' s' t' w' (Returned v') /\
               a IN dfs_suffix G q' env' read' t' w' v'
Proof simp[SUBSET_DEF,dfs_bind_member] >> metis_tac[]
QED

Theorem dfs_bind_transport:
  dfs_uncovered X (λs. dfs_support H (DBind p q) env s read)
                Y (λs. dfs_support G (DBind p' q') env' s read') = {} <=>
  !y. y IN Y ==> ?x. x IN X /\
      !t w v a. drun H p env x t w (Returned v) /\ a IN dfs_suffix H q env read t w v ==>
        ?t' w' v'. drun G p' env' y t' w' (Returned v') /\
                   a IN dfs_suffix G q' env' read' t' w' v'
Proof simp[EXTENSION,dfs_uncovered_def,dfs_bind_cover_exact] >> metis_tac[]
QED

(* Choosing a matching continuation before its suffix runs is a sufficient
   check. No equality of states, answers, or trace alphabets is required. *)
Theorem dfs_bind_simulation:
  (!t w v. drun H p env s t w (Returned v) ==>
     ?t' w' v'. drun G p' env' s' t' w' (Returned v') /\
                dfs_suffix H q env read t w v SUBSET dfs_suffix G q' env' read' t' w' v') ==>
  dfs_support H (DBind p q) env s read SUBSET dfs_support G (DBind p' q') env' s' read'
Proof simp[dfs_bind_cover_exact,SUBSET_DEF] >> metis_tac[]
QED

Theorem dfs_bind_late_choice:
  let zero = DReturn (DLit 0); forks = DAlt zero (DReturn (DLit 1));
      echo = DReturn (DVar 0); read = λtrace state (v:num). v
  in
    dfs_support H (DBind zero forks) [] s read =
    dfs_support H (DBind forks echo) [] s read /\
    ~(?t w v. drun H forks [] s t w (Returned v) /\
        dfs_suffix H forks [] read [] s 0 SUBSET dfs_suffix H echo [] read t w v)
Proof
  simp[LET_THM,EXTENSION,SUBSET_DEF,dfs_bind_member,dfs_suffix_def,dfs_support_def,
       run_alt,drun_def,dexec_def,dprefix_def,dprefixes_def,dget_def] >>
  metis_tac[DECIDE ``0n <> 1``]
QED

(* Adding the hidden start F changes no pooled answer of this same program.
   It does add a fiber where the call and the literal branch both return 0. *)
Theorem dfs_growing_start_fiber:
  let H = (λ(s:bool) c n. (s, Granted (if s then 1 else 0) 0));
      p = DAlt (DReturn (DLit 0)) (DCall DAsk (DLit 0));
      eqv = (λn t (w:bool) v. v = n) in
    (!n. ddia H p [] T (eqv n) <=> ?s. ddia H p [] s (eqv n)) /\
    ddia H p [] T (eqv 1) /\ ~(!s. ddia H p [] s (eqv 1)) /\
    ~dbox H p [] T (eqv 0) /\ (?s. dbox H p [] s (eqv 0))
Proof
  `!P. (?b:bool. P b) <=> P T \/ P F` by
    (gen_tac >> eq_tac >> strip_tac >> TRY (Cases_on `b` >> gvs[]) >> metis_tac[]) >>
  simp[LET_THM,FORALL_BOOL,EXISTS_OR_THM,ddia_def,dbox_def,
       run_alt,drun_def,dexec_def,dget_def,outcome_of_def,
       dprefix_def,dprefixes_def] >> metis_tac[DECIDE ``0n <> 1``]
QED
