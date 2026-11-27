Theory dynamicBranching
Ancestors
  dynamicMachine residentDynamics list pair

(* A photographed cut may include arbitrarily many internal steps, including
   a branch selection. An observer can see performed effects and their proof
   receipts. The resident can also discover the alternatives that remain in
   the continuation captured in this single cut. *)
Definition visible_mark_def:
  visible_mark (Arm side) = F /\ visible_mark (Performed cmd arg reply) = T
End

Definition may_return_def:
  may_return H state ctl stack v <=> ?suffix finish.
    mrun H ctl stack state suffix finish (Returned v)
End

Definition branching_cut_def:
  branching_cut H p env start observed x y <=>
    ?raw state ctl stack.
      FILTER visible_mark raw = observed /\
      mpath H start (MRun p env) [] raw state ctl stack /\
      may_return H state ctl stack x /\ may_return H state ctl stack y
End

Theorem completed_suffix_composes:
  mpath H start (MRun p env) [] raw w c k /\ mrun H c k w tail z r ==>
  drun H p env start (raw ++ tail) z r
Proof
  simp[mrun_def,operational_adequacy] >> strip_tac >>
  map_every qexists_tac [`last`,`stack`] >> simp[] >>
  irule checkpoint_path_append >> metis_tac[]
QED

Theorem cut_has_common_raw_prefix:
  branching_cut H p env start observed x y ==>
  ?raw a b wa wb.
    FILTER visible_mark raw = observed /\
    drun H p env start (raw ++ a) wa (Returned x) /\
    drun H p env start (raw ++ b) wb (Returned y)
Proof
  rw[branching_cut_def,may_return_def] >>
  map_every qexists_tac [`raw`,`suffix`,`suffix'`,`finish`,`finish'`] >> simp[] >>
  metis_tac[completed_suffix_composes]
QED

(* Each request returns its payload with a receipt. The early resident
   commits to its continuation before asking. The late one makes its choice
   after the answer. Both issue exactly the same externally visible traces. *)
Definition branching_handler_def:
  branching_handler (s:unit) cmd arg = (s,Granted arg arg)
End
Definition request_def:
  request n = DCall DAsk (DLit n)
End
Definition visible_request_def:
  visible_request n = Performed DAsk n (Granted n n)
End
Definition early_resident_def:
  early_resident = DAlt (DBind (request 0) (request 1)) (DBind (request 0) (request 2))
End
Definition late_resident_def:
  late_resident = DBind (request 0) (DAlt (request 1) (request 2))
End
Definition observed_runs_def:
  observed_runs H p env state =
    MAP (λ(raw,w,r). (FILTER visible_mark raw,w,r)) (dexec H p env state)
End

Theorem terminal_receipts_agree:
  observed_runs branching_handler early_resident [] () =
  observed_runs branching_handler late_resident [] () /\
  observed_runs branching_handler late_resident [] () =
    [([visible_request 0;visible_request 1],(),Returned 1);
     ([visible_request 0;visible_request 2],(),Returned 2)]
Proof
  EVAL_TAC
QED

Theorem early_cut_commits:
  ~branching_cut branching_handler early_resident [] () [visible_request 0] 1 2
Proof
  strip_tac >> drule cut_has_common_raw_prefix >>
  simp[early_resident_def,request_def,drun_def,dexec_def,dprefix_def,
       dprefixes_def,dnext_def,branching_handler_def,dget_def,outcome_of_def] >>
  rpt strip_tac >> Cases_on `raw` >> gvs[]
QED

Theorem late_cut_retains_both:
  branching_cut branching_handler late_resident [] () [visible_request 0] 1 2
Proof
  simp[branching_cut_def,late_resident_def] >>
  map_every qexists_tac
    [`[visible_request 0]`,`MEnd (Returned 0)`,`[(DAlt (request 1) (request 2),[])]`] >>
  simp[visible_request_def,visible_mark_def] >> conj_tac
  >- (
    `mpath branching_handler () (MRun (DBind (request 0) (DAlt (request 1) (request 2))) []) [] []
       () (MRun (request 0) []) [(DAlt (request 1) (request 2),[])]`
      by (irule machine_one_step >> simp[mnext_def]) >>
    `mpath branching_handler () (MRun (request 0) []) [(DAlt (request 1) (request 2),[])]
       [Performed DAsk 0 (Granted 0 0)] () (MEnd (Returned 0)) [(DAlt (request 1) (request 2),[])]`
      by (irule machine_one_step >> simp[request_def,mnext_def,dget_def,branching_handler_def,after_call_def]) >>
    metis_tac[checkpoint_path_append,APPEND]) >>
  simp[may_return_def,machine_meaning,mmeaning_def,mframes_def,run_alt,drun_def,dexec_def,
       request_def,dget_def,branching_handler_def,outcome_of_def] >> metis_tac[]
QED

Theorem completed_observations_lose_branching_time:
  observed_runs branching_handler early_resident [] () =
  observed_runs branching_handler late_resident [] () /\
  branching_cut branching_handler late_resident [] () [visible_request 0] 1 2 /\
  ~branching_cut branching_handler early_resident [] () [visible_request 0] 1 2
Proof
  simp[terminal_receipts_agree,late_cut_retains_both,early_cut_commits]
QED

(* Enumerate actual intermediate cuts, including the initial cut. Stack
   frames are kept with each cut so that its futures can be decided without
   rerunning the prefix. Control tags are erased only at the observer. *)
Definition cut_nodes_def:
  cut_nodes H 0 state ctl stack = [([],state,ctl,stack)] /\
  cut_nodes H (SUC n) state ctl stack = ([],state,ctl,stack) ::
    FLAT (MAP (λ(piece,u,d,k).
      MAP (λ(t,z,b,gs). (piece ++ t,z,b,gs)) (cut_nodes H n u d k))
      (mnext H ctl stack state))
End

Theorem cut_nodes_suc:
  MEM (raw,z,b,gs) (cut_nodes H (SUC n) state ctl stack) <=>
  (raw = [] /\ z = state /\ b = ctl /\ gs = stack) \/
  ?piece u d k t. MEM (piece,u,d,k) (mnext H ctl stack state) /\
      MEM (t,z,b,gs) (cut_nodes H n u d k) /\ raw = piece ++ t
Proof
  simp[cut_nodes_def,MEM_FLAT,MEM_MAP,EXISTS_PROD,PULL_EXISTS] >> metis_tac[]
QED

Theorem cut_nodes_sound:
  !n state ctl stack raw z b gs.
    MEM (raw,z,b,gs) (cut_nodes H n state ctl stack) ==>
    mpath H state ctl stack raw z b gs
Proof
  Induct >> rw[cut_nodes_def,cut_nodes_suc] >> gvs[] >>
  metis_tac[mpath_rules]
QED

Theorem subcut_budget:
  MEM (piece,u,d,k) (mnext H ctl stack state) /\
  cweight ctl + fweight stack <= SUC n ==>
  cweight d + fweight k <= n
Proof
  strip_tac >> drule mnext_decreases >> decide_tac
QED

Theorem first_cut_member:
  MEM ([],state,ctl,stack) (cut_nodes H n state ctl stack)
Proof
  Cases_on `n` >> simp[cut_nodes_def]
QED

Theorem cut_nodes_complete:
  !n state ctl stack raw z b gs.
  cweight ctl + fweight stack <= n /\ mpath H state ctl stack raw z b gs ==>
  MEM (raw,z,b,gs) (cut_nodes H n state ctl stack)
Proof
  Induct >> rpt gen_tac >> strip_tac >>
  qpat_x_assum `mpath _ _ _ _ _ _ _ _` (strip_assume_tac o ONCE_REWRITE_RULE[mpath_cases]) >>
  gvs[first_cut_member]
  >- (drule mnext_decreases >> decide_tac)
  >> simp[cut_nodes_suc] >> disj2_tac >>
  map_every qexists_tac [`x`,`w`,`a`,`fs`,`t`] >> simp[] >>
  metis_tac[subcut_budget]
QED

Theorem cut_nodes_exact:
  MEM (raw,z,b,gs) (cut_nodes H (cweight ctl + fweight stack) state ctl stack) <=>
  mpath H state ctl stack raw z b gs
Proof
  metis_tac[cut_nodes_sound,cut_nodes_complete,arithmeticTheory.LESS_EQ_REFL]
QED

Definition returns_at_def:
  returns_at H state ctl stack v =
    EXISTS (λ(t,z,b,k). mterminal b k = SOME (Returned v))
      (cut_nodes H (cweight ctl + fweight stack) state ctl stack)
End

Theorem returns_at_exact:
  returns_at H state ctl stack v <=> may_return H state ctl stack v
Proof
  simp[returns_at_def,EXISTS_MEM,EXISTS_PROD,cut_nodes_exact,may_return_def,mrun_def] >>
  metis_tac[]
QED

Definition observes_branch_def:
  observes_branch H p env state observed x y =
   EXISTS (λ(raw,z,b,k). FILTER visible_mark raw = observed /\
       returns_at H z b k x /\ returns_at H z b k y)
    (cut_nodes H (cweight (MRun p env) + fweight []) state (MRun p env) [])
End

Theorem observes_branch_exact:
  observes_branch H p env state observed x y <=>
  branching_cut H p env state observed x y
Proof
  simp[observes_branch_def,EXISTS_MEM,EXISTS_PROD,cut_nodes_exact,returns_at_exact,branching_cut_def] >>
  metis_tac[]
QED

Theorem branch_observer_computes:
  observes_branch branching_handler late_resident [] () [visible_request 0] 1 2 /\
  ~observes_branch branching_handler early_resident [] () [visible_request 0] 1 2
Proof
  EVAL_TAC
QED

val _ = List.app (fn (name,th) => if null (hyp th) then () else raise Fail name)
  (DB.thms "dynamicBranching");
