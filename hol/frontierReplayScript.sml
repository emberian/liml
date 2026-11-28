Theory frontierReplay
Ancestors
  arithmetic list option pair pred_set sum

(* A control state either finishes or requests a key and supplies a continuation
   for each possible response. A key may include its vat, scope and historical
   cut. An answer may contain the returned value and its proof identity.
   NONE means that this cut cannot answer; SOME NONE is a witnessed absence
   when the answer type itself is an option. Cyclic controls are allowed. *)
Definition af_next_def:
  af_next (step:'s -> 'r + ('q # ('a -> 's))) s q a =
    case step s of INL done => NONE
    | INR (key,k) => if key = q then SOME (k a) else NONE
End

Definition af_control_def:
  af_control step s [] = SOME s /\
  af_control step s ((q,a)::rest) =
    case af_next step s q a of NONE => NONE | SOME v => af_control step v rest
End

Definition af_valid_def:
  af_valid db tape <=> EVERY (λ(q,a). db q = SOME a) tape
End

Definition af_run_def:
  af_run step db s tape u <=> af_control step s tape = SOME u /\ af_valid db tape
End

Definition af_reads_def:
  af_reads tape = IMAGE FST (set tape)
End

Theorem af_valid_mem:
  af_valid db t <=> !q a. MEM (q,a) t ==> db q = SOME a
Proof
  simp[af_valid_def,EVERY_MEM,FORALL_PROD]
QED

Theorem af_read_mem:
  q IN af_reads t <=> ?a. MEM (q,a) t
Proof
  simp[af_reads_def,IN_IMAGE,EXISTS_PROD,EQ_SYM_EQ]
QED

Theorem af_control_append:
  !t s u. af_control step s (t ++ u) =
    case af_control step s t of NONE => NONE | SOME v => af_control step v u
Proof
  Induct >> simp[af_control_def] >> Cases_on `h` >>
  rpt gen_tac >> simp[af_control_def] >> BasicProvers.every_case_tac >> simp[]
QED

Theorem af_run_append:
  af_run step db s (t ++ u) v <=>
  ?m. af_run step db s t m /\ af_run step db m u v
Proof
  simp[af_run_def,af_control_append,af_valid_def] >>
  Cases_on `af_control step s t` >> simp[] >> metis_tac[]
QED

Theorem af_run_cons:
  af_run step db s ((q,a)::t) u <=>
    ?v. af_next step s q a = SOME v /\ db q = SOME a /\ af_run step db v t u
Proof
  simp[af_run_def,af_valid_def,af_control_def] >>
  Cases_on `af_next step s q a` >> simp[] >> metis_tac[]
QED

(* The normal operational entry point runs until its query budget or available
   evidence runs out. A parked result keeps precisely the residual control. *)
Definition af_transition_def:
  af_transition step db s =
    case step s of INL r => NONE
    | INR (q,k) =>
      case db q of NONE => NONE | SOME a => SOME ((q,a),k a)
End

Definition af_walk_def:
  af_walk step db 0 s = ([],s) /\
  af_walk step db (SUC n) s =
    case af_transition step db s of NONE => ([],s)
    | SOME (e,m) => let (t,u) = af_walk step db n m in (e::t,u)
End

Theorem af_transition_iff:
  af_transition step db s = SOME ((q,a),v) <=>
    db q = SOME a /\ af_next step s q a = SOME v
Proof
  simp[af_transition_def,af_next_def] >>
  Cases_on `step s` >> simp[] >> PairCases_on `y` >> simp[] >>
  Cases_on `y0=q` >> gvs[] >> BasicProvers.every_case_tac >> gvs[] >> metis_tac[]
QED

Theorem af_walk_sound:
  !n s t u. af_walk step db n s = (t,u) ==> af_run step db s t u
Proof
  Induct >- simp[af_walk_def,af_run_def,af_control_def,af_valid_def] >>
  rpt gen_tac >> Cases_on `af_transition step db s`
  >- simp[af_walk_def,af_run_def,af_control_def,af_valid_def] >>
  PairCases_on `x` >> Cases_on `af_walk step db n x2` >>
  rw[af_walk_def,af_run_cons] >>
  simp[af_run_cons] >> qexists_tac `x2` >> fs[af_transition_iff]
QED

Theorem af_walk_exact:
  !t s u. af_run step db s t u <=> af_walk step db (LENGTH t) s = (t,u)
Proof
  Induct_on `t` >- simp[af_run_def,af_valid_def,af_control_def,af_walk_def] >>
  gen_tac >> PairCases_on `h` >> rpt gen_tac >> eq_tac
  >- (rw[af_run_cons] >>
      `af_transition step db s = SOME ((h0,h1),v)` by simp[af_transition_iff] >>
      `af_walk step db (LENGTH t) v = (t,u)` by metis_tac[] >>
      simp[af_walk_def]) >>
  metis_tac[af_walk_sound]
QED

(* A carried prefix can be followed by arbitrary behavior at the new cut.
   This characterizes the result including the entire residual state. *)
Theorem af_regraft:
  af_run step db s t u ==>
   (af_run step db' s t u <=> !q. q IN af_reads t ==> db' q = db q)
Proof
  simp[af_run_def,af_valid_mem,af_read_mem] >> metis_tac[SOME_11]
QED

Theorem af_regraft_continue:
  af_run step db s t u ==>
    (af_run step db' s (t ++ tail) v <=>
      (!q. q IN af_reads t ==> db' q = db q) /\ af_run step db' u tail v)
Proof
  strip_tac >> simp[af_run_append] >>
  metis_tac[af_regraft,af_run_def,SOME_11]
QED

Definition af_sufficient_def:
  af_sufficient legal step db s t u kept <=>
    !other. legal other /\ (!q. q IN kept ==> other q = db q) ==>
            af_run step other s t u
End

(* Some databases enforce constraints among observations. A proposed support
   works exactly when every legal change that modifies a demand also changes
   something in that support. A different coordinate may witness the change. *)
Theorem af_correlated_support:
  af_run step db s t u ==>
   (af_sufficient legal step db s t u kept <=>
     !other. legal other /\ (?k. k IN af_reads t /\ other k <> db k) ==>
             ?k. k IN kept /\ other k <> db k)
Proof
  simp[af_sufficient_def] >> metis_tac[af_regraft]
QED

Definition af_remove_def:
  af_remove q db k = if k = q then NONE else db k
End

Theorem af_read_present:
  af_run step db s t u /\ q IN af_reads t ==> ?a. db q = SOME a
Proof
  simp[af_run_def,af_valid_mem,af_read_mem] >> metis_tac[]
QED

(* When any one observed statement can independently be withheld, the
   observed keys are the least support of exact replay of this prefix. *)
Theorem af_least_support:
  af_run step db s t u /\ (!q. q IN af_reads t ==> legal (af_remove q db)) ==>
    (af_sufficient legal step db s t u kept <=> af_reads t SUBSET kept)
Proof
  strip_tac >> eq_tac
  >- (rw[SUBSET_DEF] >> CCONTR_TAC >>
      `?a. db x = SOME a` by metis_tac[af_read_present] >>
      `!k. k IN kept ==> af_remove x db k = db k` by (rw[af_remove_def] >> metis_tac[]) >>
      `af_run step (af_remove x db) s t u` by metis_tac[af_sufficient_def] >>
      `af_remove x db x = db x` by metis_tac[af_regraft] >>
      fs[af_remove_def]) >>
  rw[af_sufficient_def,SUBSET_DEF] >> metis_tac[af_regraft]
QED
