Theory dynamicGame
Ancestors
  residentDynamics list pair

(* The observation map reads past moves, most recent first. Within an
   information set (one observation) the resident has one fixed decision.
   An opponent may inspect the entire past. A leaf runs a resident program. *)
Datatype:
  dgame = GStop dprog | GResident dgame dgame | GOpponent dgame dgame
End
Definition dg_erase_def:
  dg_erase (GStop p) = p /\
  dg_erase (GResident p q) = DAlt (dg_erase p) (dg_erase q) /\
  dg_erase (GOpponent p q) = DAlt (dg_erase p) (dg_erase q)
End
Definition dg_play_def:
  dg_play view policy enemy H (GStop p) hist env s tr w r = drun H p env s tr w r /\
  dg_play view policy enemy H (GResident p q) hist env s tr w r =
    (if policy (view hist)
     then ?u. tr = Arm T::u /\ dg_play view policy enemy H q (T::hist) env s u w r
     else ?u. tr = Arm F::u /\ dg_play view policy enemy H p (F::hist) env s u w r) /\
  dg_play view policy enemy H (GOpponent p q) hist env s tr w r =
    (if enemy hist
     then ?u. tr = Arm T::u /\ dg_play view policy enemy H q (T::hist) env s u w r
     else ?u. tr = Arm F::u /\ dg_play view policy enemy H p (F::hist) env s u w r)
End
Definition dg_win_def:
  dg_win view H game hist env s payoff <=>
    ?policy. !enemy tr w r. dg_play view policy enemy H game hist env s tr w r ==>
                             payoff tr w r
End
Theorem dg_play_is_execution:
  !game hist tr. dg_play view policy enemy H game hist env s tr w r ==>
                 drun H (dg_erase game) env s tr w r
Proof
  Induct >> rw[dg_play_def,dg_erase_def,run_alt] >> metis_tac[]
QED

(* Every fixed policy/opponent pair has at least one actual play, including
   when its resident leaf returns a refusal, a suspension, or a scope error. *)
Theorem dg_run_total:
  !p env s. ?tr w r. drun H p env s tr w r
Proof
  Induct
  >- simp[drun_def,dexec_def]
  >- (rpt gen_tac >> Cases_on `dget env d0` >> simp[drun_def,dexec_def] >>
      Cases_on `H s d x` >> simp[])
  >- simp[drun_def,dexec_def]
  >- (simp[run_alt] >> metis_tac[])
  >> rpt gen_tac >>
  `?t m r. drun H p env s t m r` by metis_tac[] >>
  Cases_on `r` >> simp[run_bind] >> metis_tac[]
QED
Theorem dg_fixed_play_total:
  !game hist. ?tr w r. dg_play view policy enemy H game hist env s tr w r
Proof
  Induct >> rw[dg_play_def] >> metis_tac[dg_run_total]
QED

(* A more informative observation can simulate any coarser observation,
   including at future nodes of an adaptive opponent's play. *)
Theorem dg_policy_reindexes:
  !game hist tr. dg_play (coarse o fine) policy enemy H game hist env s tr w r <=>
                 dg_play fine (policy o coarse) enemy H game hist env s tr w r
Proof
  Induct >> rw[dg_play_def,combinTheory.o_DEF] >> metis_tac[]
QED
Theorem dg_information_refinement:
  dg_win (coarse o fine) H game hist env s payoff ==> dg_win fine H game hist env s payoff
Proof
  rw[dg_win_def] >> qexists_tac `policy o coarse` >> metis_tac[dg_policy_reindexes]
QED

Definition dg_leaf_def:
  dg_leaf = GStop (DReturn (DLit 7))
End
Definition dg_late_def:
  dg_late = GOpponent (GResident dg_leaf dg_leaf) (GResident dg_leaf dg_leaf)
End
Definition dg_early_def:
  dg_early = GResident (GOpponent dg_leaf dg_leaf) (GOpponent dg_leaf dg_leaf)
End
Definition dg_match_def:
  dg_match tr w r <=> (?b. tr = [Arm b;Arm b]) /\ r = Returned 7
End
Theorem dg_identical_erasure:
  dg_erase dg_early = dg_erase dg_late
Proof
  simp[dg_late_def,dg_early_def,dg_erase_def]
QED
Theorem dg_late_plays:
  dg_play view pol enemy H dg_late [] env s tr w r <=>
    tr = [Arm (enemy []); Arm (pol (view [enemy []]))] /\ w = s /\ r = Returned 7
Proof
  Cases_on `enemy []` >> Cases_on `pol (view [F])` >> Cases_on `pol (view [T])` >>
  simp[dg_late_def,dg_leaf_def,dg_play_def,drun_def,dexec_def,dget_def] >> metis_tac[]
QED
Theorem dg_early_plays:
  dg_play view pol enemy H dg_early [] env s tr w r <=>
    tr = [Arm (pol (view [])); Arm (enemy [pol (view [])])] /\ w = s /\ r = Returned 7
Proof
  Cases_on `pol (view [])` >> Cases_on `enemy [F]` >> Cases_on `enemy [T]` >>
  simp[dg_early_def,dg_leaf_def,dg_play_def,drun_def,dexec_def,dget_def] >> metis_tac[]
QED

Theorem dg_late_uniform_policy:
  dg_win view H dg_late [] env s dg_match <=> view [F] <> view [T]
Proof
  simp[dg_win_def,dg_late_plays,dg_match_def] >>
  eq_tac >> strip_tac
  >- (qpat_x_assum `!enemy. _` (fn th => mp_tac (Q.SPEC `λh:bool list. F` th) >>
                                        mp_tac (Q.SPEC `λh:bool list. T` th)) >>
      simp[] >> metis_tac[])
  >> qexists_tac `λobs. obs = view [T]` >>
  gen_tac >> Cases_on `enemy []` >> simp[]
QED

Theorem dg_no_early_commitment:
  ~dg_win view H dg_early [] env s dg_match
Proof
  simp[dg_win_def,dg_early_plays,dg_match_def] >>
  gen_tac >> qexists_tac `λhist:bool list. ~(policy (view []))` >> Cases_on `policy (view [])` >> simp[]
QED

val _ = List.app (fn (n,th) => if null (hyp th) then () else raise Fail n)
  (DB.thms "dynamicGame");
