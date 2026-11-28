Theory chartSafetyGame
Ancestors chartSafetyArena chartSafetyFixpoint chartSafetyRank chartSafetyOrbit list rich_list option pair arithmetic alist

(* A candidate must survive composition and loops of the allowed chart changes.
   The hash/name of an authorized proof can be observed after commitment. *)
Definition cg_stable_def:
  cg_stable states charts s a <=>
    cso_coherent (λv. v DIV cg_width states) (cg_edges states charts)
      (s * cg_width states + a)
End
Definition cg_available_def:
  cg_available moves =
    MAP (λa. (a,cg_targets (cg_nth (CGMove F []) moves a)))
      (FILTER (λa. let m = cg_nth (CGMove F []) moves a in
                    cg_consent m /\ cg_targets m <> []) (COUNT_LIST (LENGTH moves)))
End
Definition cg_reduce_at_def:
  cg_reduce_at states charts s =
    case oEL s states of NONE => CSLoss | SOME (CGNode kind safe moves) =>
      if ~safe \/ kind = 0 then CSLoss
      else if kind = 1 then CSGoal
      else if kind = 2 then CSEnv (FLAT (MAP SND (cg_available moves)))
      else CSAct (FILTER (λ(a,ys). cg_stable states charts s a) (cg_available moves))
End
Definition cg_reduce_def:
  cg_reduce states charts = GENLIST (cg_reduce_at states charts) (LENGTH states)
End
Theorem cg_reduce_length[simp]:
  LENGTH (cg_reduce states charts) = LENGTH states
Proof simp[cg_reduce_def]
QED
Theorem cg_reduce_el:
  s < LENGTH states ==> EL s (cg_reduce states charts) = cg_reduce_at states charts s
Proof simp[cg_reduce_def,EL_GENLIST]
QED
Theorem cg_available_mem:
  MEM (a,ys) (cg_available moves) <=>
  a < LENGTH moves /\ cg_consent (EL a moves) /\ cg_targets (EL a moves) = ys /\ ys <> []
Proof
  simp[cg_available_def,MEM_MAP,MEM_FILTER,cg_nth_el,MEM_COUNT_LIST,EQ_IMP_THM] >>
  metis_tac[cg_nth_el]
QED

Definition cg_root_def:
  cg_root states charts s =
    case FIND (λt. MEM t (cso_orbit (cg_states charts) s)) (COUNT_LIST (LENGTH states)) of
      NONE => s | SOME r => r
End
(* Pick in one chart, then transport that particular name to every fiber;
   choosing each local minimum independently can break equivariance. *)
Definition cg_lift_def:
  cg_lift states charts r b s =
    let w = cg_width states;
        orbit = cso_orbit (cg_edges states charts) (r*w+b);
        count = LENGTH (cg_moves (cg_nth (CGNode 0 F []) states s))
    in FIND (λa. MEM (s*w+a) orbit) (COUNT_LIST count)
End
Definition cg_choose_in_def:
  cg_choose_in states charts arena win s =
    if MEM s win then
      let r = cg_root states charts s in
      OPTION_BIND (cs_pick arena win r) (λ(b,xs). cg_lift states charts r b s)
    else NONE
End
Definition cg_choose_def:
  cg_choose states charts win = cg_choose_in states charts (cg_reduce states charts) win
End
Definition cg_assign_def:
  cg_assign (f:num -> num option) [] = [] /\
  cg_assign f (k::ks) =
    case f k of NONE => cg_assign f ks | SOME a => (k,a)::cg_assign f ks
End
Definition cg_policy_def:
  cg_policy states charts win =
    cg_assign (cg_choose states charts win) (COUNT_LIST (LENGTH states))
End

Theorem cg_assign_mem:
  !ks. MEM (k,a) (cg_assign f ks) <=> MEM k ks /\ f k = SOME a
Proof Induct >> simp[cg_assign_def] >> gen_tac >> Cases_on `f h` >>
  simp[cg_assign_def] >> metis_tac[optionTheory.NOT_NONE_SOME,optionTheory.SOME_11]
QED
Definition cg_solution_def:
  cg_solution states charts =
    if cg_wellformed states charts then
      let arena = cg_reduce states charts;
          win = cs_solve arena;
          ids = COUNT_LIST (LENGTH states)
      in SOME (win,cg_assign (cg_choose_in states charts arena win) ids,cg_assign (cs_rank arena) ids)
    else NONE
End

(* Canonical certificates fix both the root tie break and least loss round. *)
Definition cg_check_def:
  cg_check states charts win policy ranks <=>
    cg_solution states charts = SOME (win,policy,ranks)
End
Theorem cg_solution_exact:
  cg_solution states charts = SOME (win,policy,ranks) <=>
    cg_wellformed states charts /\ win = cs_solve (cg_reduce states charts) /\
    policy = cg_policy states charts win /\
    ranks = cg_assign (cs_rank (cg_reduce states charts)) (COUNT_LIST (LENGTH states))
Proof simp[cg_solution_def,cg_policy_def,cg_choose_def] >> rw[] >> metis_tac[]
QED
