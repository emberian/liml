Theory traceView
Ancestors vatProgram vatComposition liveVat list option arithmetic

(* The trace in a checked receipt is newest first. A root exposes chronological
   cuts numbered from its captured home, including that home on an empty run. *)
Definition at_cut_def:
  at_cut (home:addr) tr n = oEL n (home :: REVERSE tr)
End

Theorem at_cut_defined:
  IS_SOME (at_cut home tr n) <=> n <= LENGTH tr
Proof
  simp[at_cut_def, oEL_THM] >> rw[]
QED

Theorem checked_cut_domain:
  checks run home tr ==>
  (IS_SOME (at_cut home tr n) <=> n <= LENGTH run)
Proof
  metis_tac[checks_length, at_cut_defined]
QED

Theorem chronological_cut_index:
  at_cut home tr 0 = SOME home /\
  (!i. i < LENGTH tr ==>
       at_cut home tr (SUC i) = SOME (EL (PRE (LENGTH tr - i)) tr))
Proof
  simp[at_cut_def, oEL_def, oEL_THM, EL_REVERSE]
QED

(* These definitions retain the actual histories, so a successful issue below
   names every edge preceding its cut. Both runs end at the same Arrival. *)
Definition direct_run_def:
  direct_run = [Grow; Idle; Idle; Idle]
End

Definition detour_run_def:
  detour_run = [Grow; Swap; Swap; Idle]
End

Definition direct_trail_def:
  direct_trail = [Arrival; Old Lhs; Old Lhs; Old Lhs]
End

Definition detour_trail_def:
  detour_trail = [Arrival; Old Lhs; Old Rhs; Old Lhs]
End

Theorem both_traces_issued:
  issue direct_run (Saved Echo Lhs) Arrival = SOME (Receipt direct_run direct_trail) /\
  issue detour_run (Saved Echo Lhs) Arrival = SOME (Receipt detour_run detour_trail)
Proof
  EVAL_TAC
QED

Theorem same_composite_and_candidates:
  pull_run direct_run = pull_run detour_run /\
  candidates direct_run (Saved Echo Lhs) = candidates detour_run (Saved Echo Lhs)
Proof
  conj_tac
  >- simp[direct_run_def, detour_run_def, FUN_EQ_THM, pull_run_def, pull_def,
          opposite_involution]
  >> EVAL_TAC
QED

Theorem original_programs_agree:
  !code. program_valid code ==>
    run_program code (Old Lhs) direct_trail = run_program code (Old Lhs) detour_trail
Proof
  rewrite_tac[program_observations_exact] >> EVAL_TAC
QED

Theorem second_cut_separates:
  at_cut (Old Lhs) direct_trail 2 = SOME (Old Lhs) /\
  at_cut (Old Lhs) detour_trail 2 = SOME (Old Rhs)
Proof
  EVAL_TAC
QED

(* Publishing every cut reveals the full address trace, including its length. *)
Theorem indexed_reads_determine_list[local]:
  !xs ys. (!n. oEL n xs = oEL n ys) ==> xs = ys
Proof
  Induct
  >- (Cases >> simp[] >> qexists_tac `0` >> simp[oEL_def])
  >> gen_tac >> Cases
  >- (strip_tac >> first_x_assum (qspec_then `0` mp_tac) >> simp[oEL_def])
  >> strip_tac >>
  `h = h'` by (qpat_x_assum `!n. _` (qspec_then `0` mp_tac) >> simp[oEL_def]) >>
  simp[] >> first_x_assum irule >> gen_tac >>
  qpat_x_assum `!n. _` (qspec_then `SUC n` mp_tac) >> simp[oEL_def]
QED

Theorem all_cuts_determine_trail:
  (!n. at_cut h tr n = at_cut k sr n) <=> h = k /\ tr = sr
Proof
  eq_tac >- (rw[at_cut_def] >>
             `h :: REVERSE tr = k :: REVERSE sr` by metis_tac[indexed_reads_determine_list] >>
             fs[]) >> simp[at_cut_def]
QED

(* The receiver of a projected view sees the answers at the declared cuts in
   their declared order. Equal slices entail nothing about an unselected cut. *)
Definition cut_slice_def:
  cut_slice home tr cuts = MAP (at_cut home tr) cuts
End

Theorem selected_cuts_determine_slice:
  cut_slice h tr cuts = cut_slice k sr cuts <=>
  !n. MEM n cuts ==> at_cut h tr n = at_cut k sr n
Proof
  simp[cut_slice_def, MAP_EQ_f]
QED

Theorem checked_slice_domain:
  checks run home tr ==>
  (EVERY IS_SOME (cut_slice home tr cuts) <=> EVERY (\n. n <= LENGTH run) cuts)
Proof
  simp[EVERY_MEM, cut_slice_def, MEM_MAP, PULL_EXISTS] >>
  metis_tac[checked_cut_domain]
QED

Theorem disclosed_cuts_choose_whether_detour_is_visible:
  cut_slice (Old Lhs) direct_trail [0;1;4] =
    cut_slice (Old Lhs) detour_trail [0;1;4] /\
  cut_slice (Old Lhs) direct_trail [0;1;2;4] <>
    cut_slice (Old Lhs) detour_trail [0;1;2;4]
Proof
  EVAL_TAC
QED
