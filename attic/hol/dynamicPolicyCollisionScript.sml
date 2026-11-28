Theory dynamicPolicyCollision
Ancestors dynamicGame residentDynamics list pair pred_set

(* The opponent sets two independent bits, then the resident answers once.
   The current history [second;first] is in dg_play's most-recent-first order. *)
Definition dpc_game_def:
  dpc_game = GOpponent dg_late dg_late
End

Theorem dpc_late_prefix[local]:
  dg_play v p e H dg_late hist env s tr w r <=>
  tr = [Arm (e hist); Arm (p (v (e hist::hist)))] /\ w = s /\ r = Returned 7
Proof
  Cases_on `e hist` >> Cases_on `p (v (F::hist))` >> Cases_on `p (v (T::hist))` >>
  simp[dg_late_def,dg_play_def,dg_leaf_def,drun_def,dexec_def,dget_def]
QED

Theorem dpc_play:
  dg_play v p e H dpc_game [] env s tr w r <=>
  tr = [Arm (e []); Arm (e [e []]); Arm (p (v [e [e []]; e []]))] /\
  w = s /\ r = Returned 7
Proof
  Cases_on `e []` >> simp[dpc_game_def,dg_play_def,dpc_late_prefix]
QED

Definition dpc_enemy_def:
  dpc_enemy (x:bool) y (hist:bool list) = if hist = [] then x else y
End

(* Moving the existential over the resident inside the trace question is
   precisely what loses the uniformity that a strategy must satisfy. *)
Theorem dpc_trace_support:
  (?p e. dg_play v p e H dpc_game [] env s tr w r) <=>
  (?x y z. tr = [Arm x; Arm y; Arm z]) /\ w = s /\ r = Returned 7
Proof
  eq_tac >> strip_tac
  >- (gvs[dpc_play] >> metis_tac[]) >>
  qexistsl_tac [`λ_. z`, `dpc_enemy x y`] >> simp[dpc_play,dpc_enemy_def]
QED

Definition dpc_pay_def:
  dpc_pay target tr w r <=>
    (?x y. tr = [Arm x; Arm y; Arm (target x y)]) /\ r = Returned 7
End

Theorem dpc_policy_exact:
  (!e tr w r. dg_play v p e H dpc_game [] env s tr w r ==> dpc_pay target tr w r) <=>
  !x y. p (v [y;x]) = target x y
Proof
  simp[dpc_play,dpc_pay_def] >> eq_tac >> strip_tac
  >- (rpt gen_tac >> first_x_assum (qspec_then `dpc_enemy x y` mp_tac) >>
      simp[dpc_enemy_def]) >> simp[]
QED

(* Uniform realizability of any Boolean payoff is exactly constancy on the
   fibers of the observation on reachable resident histories. The recovered
   policy tests whether its observation occurs in the target's true fiber. *)
Theorem dpc_win_iff_kernel:
  dg_win v H dpc_game [] env s (dpc_pay target) <=>
  !x y x' y'. v [y;x] = v [y';x'] ==> target x y = target x' y'
Proof
  simp[dg_win_def,dpc_policy_exact] >> eq_tac >> strip_tac
  >- metis_tac[] >>
  qexists_tac `λobs. ?x y. obs = v [y;x] /\ target x y` >> simp[] >> metis_tac[]
QED

(* Preservation of every trace-target winning judgement detects exactly
   kernel refinement. A single Boolean target distinguishes any lost pair. *)
Theorem dpc_all_targets_refinement:
  (!target. dg_win v H dpc_game [] env s (dpc_pay target) ==>
            dg_win u H dpc_game [] env s (dpc_pay target)) <=>
  !x y a b. u [y;x] = u [b;a] ==> v [y;x] = v [b;a]
Proof
  simp[dpc_win_iff_kernel] >> eq_tac >> strip_tac >-
   (rpt gen_tac >> strip_tac >>
    first_x_assum (qspec_then `λc d. v [d;c] = v [y;x]` mp_tac) >>
    simp[] >> metis_tac[]) >> metis_tac[]
QED

Definition dpc_first_def:
  dpc_first (h:bool list) = case h of y::x::rest => x | _ => F
End
Definition dpc_second_def:
  dpc_second (h:bool list) = case h of y::x::rest => y | _ => F
End

(* Enumerate only reachable resident histories. Both views take both Boolean
   values; each identifies a different pair of histories inside that image. *)
Theorem dpc_equal_image:
  IMAGE dpc_first {h | ?x y. h = [y;x]} = UNIV /\
  IMAGE dpc_second {h | ?x y. h = [y;x]} = UNIV
Proof
  simp[EXTENSION,IN_IMAGE] >> conj_tac >> gen_tac >> qexists_tac `[x;x]` >>
  simp[dpc_first_def,dpc_second_def]
QED

Theorem dpc_crossed_kernels:
  dpc_first [F;F] = dpc_first [T;F] /\ dpc_second [F;F] <> dpc_second [T;F] /\
  dpc_second [F;F] = dpc_second [F;T] /\ dpc_first [F;F] <> dpc_first [F;T]
Proof simp[dpc_first_def,dpc_second_def]
QED

Theorem dpc_first_game:
  dg_win dpc_first H dpc_game [] env s (dpc_pay (λx y. x)) /\
  ~dg_win dpc_second H dpc_game [] env s (dpc_pay (λx y. x))
Proof
  simp[dpc_win_iff_kernel,dpc_first_def,dpc_second_def] >> metis_tac[]
QED

Theorem dpc_second_game:
  dg_win dpc_second H dpc_game [] env s (dpc_pay (λx y. y)) /\
  ~dg_win dpc_first H dpc_game [] env s (dpc_pay (λx y. y))
Proof
  simp[dpc_win_iff_kernel,dpc_first_def,dpc_second_def] >> metis_tac[]
QED

Theorem dpc_late_trace_support:
  (?p e. dg_play v p e H dg_late [] env s tr w r) <=>
  (?x y. tr = [Arm x; Arm y]) /\ w = s /\ r = Returned 7
Proof
  eq_tac >> strip_tac
  >- (gvs[dg_late_plays] >> metis_tac[]) >>
  qexistsl_tac [`λ_. y`, `λ_. x`] >> simp[dg_late_plays]
QED
