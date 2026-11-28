Theory dependentCoordinateStrategy
Ancestors
  dependentCoordinateObservability dependentCoordinateFiber list rich_list alist pair option arithmetic

(* Branches are indexed by actual numeric replies. Failure to produce a
   number is never an answer. A dead leaf denotes an empty initial fiber. *)
Datatype:
  dcs_tree = DCSDead | DCSLeaf num | DCSAsk num ((num # dcs_tree) list)
End

Definition dcs_terminal_def:
  dcs_terminal [] = SOME DCSDead /\
  dcs_terminal (h::t) = if EVERY ($= h) t then SOME (DCSLeaf h) else NONE
End

Definition dcs_part_def:
  dcs_part read live n v = FILTER (\x. read n x = SOME v) live
End

Definition dcs_values_def:
  dcs_values read live n = nub (MAP SND (dco_capture (read n) live))
End

Definition dcs_useful_def:
  dcs_useful read [] n = F /\
  dcs_useful read (h::t) n =
    (IS_SOME (read n h) /\ EVERY (\x. IS_SOME (read n x)) t /\
     EXISTS (\x. read n x <> read n h) t)
End

(* Compute each subtree once and stop at the first uncovered numeric answer. *)
Definition dcs_table_def:
  dcs_table f [] = SOME [] /\
  dcs_table f (v::vs) = case f v of NONE => NONE | SOME t =>
    OPTION_MAP (\arms. (v,t)::arms) (dcs_table f vs)
End

Definition dcs_first_def:
  dcs_first f [] = NONE /\
  dcs_first f (n::ns) = case f n of NONE => dcs_first f ns | SOME t => SOME t
End

Definition dcs_offer_def:
  dcs_offer solve read live n =
    if dcs_useful read live n then
      OPTION_MAP (DCSAsk n) (dcs_table (\v. solve (dcs_part read live n v)) (dcs_values read live n))
    else NONE
End

Definition dcs_solve_def:
  dcs_solve 0 read live names = dcs_terminal live /\
  dcs_solve (SUC k) read live names =
    case dcs_terminal live of SOME t => SOME t | NONE =>
      dcs_first (dcs_offer (\ys. dcs_solve k read ys names) read live) names
End

(* Execution checks the query vocabulary and reads a single target's true
   answer. The semantics permits redundant tests and unreachable arms. *)
Definition dcs_drive_def:
  (dcs_drive 0 read names x tree = case tree of
     DCSDead => NONE | DCSLeaf y => SOME y | DCSAsk n arms => NONE) /\
  (dcs_drive (SUC k) read names x tree = case tree of
     DCSDead => NONE | DCSLeaf y => SOME y | DCSAsk n arms =>
       if MEM n names then
         OPTION_BIND (read n x) (\v. OPTION_BIND (ALOOKUP arms v) (dcs_drive k read names x))
       else NONE)
End

Definition dcs_wins_def:
  dcs_wins k read live names tree <=> !x. MEM x live ==> dcs_drive k read names x tree = SOME x
End

Theorem dcs_part_mem:
  MEM x (dcs_part read live n v) <=> MEM x live /\ read n x = SOME v
Proof simp[dcs_part_def,MEM_FILTER] >> metis_tac[]
QED

Theorem dcs_part_chart:
  dcs_part (\n x. dc_read ctx x channels n) live n v = dc_candidates ctx live channels [(n,v)]
Proof simp[dcs_part_def,dc_candidates_def]
QED

Theorem dcs_values_mem:
  MEM v (dcs_values read live n) <=> ?x. MEM x live /\ read n x = SOME v
Proof simp[dcs_values_def,MEM_nub,MEM_MAP,EXISTS_PROD,dco_capture_mem] >> metis_tac[]
QED

Theorem dcs_useful_exact:
  dcs_useful read live n <=>
  (!x. MEM x live ==> IS_SOME (read n x)) /\ ?x y. MEM x live /\ MEM y live /\ read n x <> read n y
Proof Cases_on `live` >> simp[dcs_useful_def,EVERY_MEM,EXISTS_MEM] >> metis_tac[]
QED

Theorem dcs_strict_reply:
  dcs_useful read live n /\ MEM v (dcs_values read live n) ==>
  dcs_part read live n v <> [] /\ LENGTH (dcs_part read live n v) < LENGTH live
Proof
  simp[dcs_useful_exact,dcs_values_mem] >> strip_tac >> conj_tac
  >- metis_tac[dcs_part_mem,MEM] >> simp[dcs_part_def] >> irule LENGTH_FILTER_LESS >>
  simp[EXISTS_MEM] >> metis_tac[]
QED

Theorem dcs_table_possible:
  !vs. dcs_table f vs <> NONE <=> !v. MEM v vs ==> f v <> NONE
Proof
  Induct >> simp[dcs_table_def] >> gen_tac >> Cases_on `f h` >>
  Cases_on `dcs_table f vs` >> fs[] >> metis_tac[NOT_SOME_NONE]
QED

Theorem dcs_table_lookup:
  !vs arms. dcs_table f vs = SOME arms ==>
    MAP FST arms = vs /\ !v. MEM v vs ==> ALOOKUP arms v = f v
Proof
  Induct >> simp[dcs_table_def] >> gen_tac >> Cases_on `f h` >>
  Cases_on `dcs_table f vs` >> simp[] >> rw[] >> fs[ALOOKUP_def] >> metis_tac[]
QED

Theorem dcs_first_some:
  !xs. dcs_first f xs = SOME t ==> ?n. MEM n xs /\ f n = SOME t
Proof Induct >> simp[dcs_first_def] >> gen_tac >> Cases_on `f h` >> simp[] >> metis_tac[NOT_SOME_NONE]
QED

Theorem dcs_first_possible:
  !xs. dcs_first f xs <> NONE <=> ?n. MEM n xs /\ f n <> NONE
Proof Induct >> simp[dcs_first_def] >> gen_tac >> Cases_on `f h` >> simp[] >> metis_tac[NOT_SOME_NONE]
QED

Theorem dcs_offer_possible:
  dcs_offer solve read live n <> NONE <=>
  dcs_useful read live n /\ !v. MEM v (dcs_values read live n) ==> solve (dcs_part read live n v) <> NONE
Proof
  simp[dcs_offer_def] >> Cases_on `dcs_useful read live n` >> simp[GSYM dcs_table_possible] >>
  Cases_on `dcs_table (\v. solve (dcs_part read live n v)) (dcs_values read live n)` >> simp[]
QED

Theorem dcs_solve_step:
  dcs_solve (SUC k) read live names <> NONE <=>
  dcs_terminal live <> NONE \/ ?n. MEM n names /\ dcs_useful read live n /\
     !v. MEM v (dcs_values read live n) ==> dcs_solve k read (dcs_part read live n v) names <> NONE
Proof Cases_on `dcs_terminal live` >> simp[dcs_solve_def,dcs_first_possible,dcs_offer_possible]
QED

Theorem dcs_solve_monotone:
  !k live. dcs_solve k read live names <> NONE ==> dcs_solve (SUC k) read live names <> NONE
Proof
  Induct >- simp[dcs_solve_step,CONJUNCT1 dcs_solve_def] >>
  once_rewrite_tac[dcs_solve_step] >> metis_tac[]
QED

Theorem dcs_drive_leaf[simp]:
  (dcs_drive k read names x DCSDead = NONE) /\ (dcs_drive k read names x (DCSLeaf y) = SOME y)
Proof Cases_on `k` >> simp[dcs_drive_def]
QED

Theorem dcs_drive_ask:
  dcs_drive (SUC k) read names x (DCSAsk n arms) = SOME y <=>
  MEM n names /\ ?v t. read n x = SOME v /\ ALOOKUP arms v = SOME t /\ dcs_drive k read names x t = SOME y
Proof
  Cases_on `MEM n names` >> simp[dcs_drive_def] >> Cases_on `read n x` >> simp[] >>
  Cases_on `ALOOKUP arms x'` >> simp[]
QED

Triviality dcs_terminal_sound:
  dcs_terminal live = SOME t ==> dcs_wins k read live names t
Proof
  Cases_on `live` >> rw[dcs_terminal_def,dcs_wins_def] >> gvs[EVERY_MEM]
QED

Theorem dcs_solve_sound:
  !k live t. dcs_solve k read live names = SOME t ==> dcs_wins k read live names t
Proof
  Induct >- simp[dcs_solve_def,dcs_terminal_sound] >> rpt gen_tac >>
  Cases_on `dcs_terminal live` >> simp[dcs_solve_def,dcs_terminal_sound] >> strip_tac >>
  drule dcs_first_some >> strip_tac >> fs[dcs_offer_def] >>
  Cases_on `dcs_useful read live n` >> fs[] >>
  Cases_on `dcs_table (\v. dcs_solve k read (dcs_part read live n v) names) (dcs_values read live n)` >> fs[] >>
  rename1 `dcs_table _ _ = SOME arms` >> gvs[] >>
  simp[dcs_wins_def,dcs_drive_ask] >> rpt strip_tac >>
  `?v. read n x = SOME v` by metis_tac[dcs_useful_exact,IS_SOME_EXISTS] >>
  `MEM v (dcs_values read live n)` by metis_tac[dcs_values_mem] >>
  drule dcs_table_lookup >> simp[] >> strip_tac >>
  Cases_on `ALOOKUP arms v` >- metis_tac[ALOOKUP_NONE] >>
  rename1 `ALOOKUP arms v = SOME child` >> qexists_tac `child` >>
  `dcs_solve k read (dcs_part read live n v) names = SOME child` by metis_tac[] >>
  simp[] >> metis_tac[dcs_wins_def,dcs_part_mem]
QED

Triviality dcs_not_terminal:
  dcs_terminal live = NONE <=> ?x y. MEM x live /\ MEM y live /\ x <> y
Proof Cases_on `live` >> simp[dcs_terminal_def,EVERY_MEM] >> rw[] >> metis_tac[]
QED

Triviality dcs_nontrivial_leaf:
  dcs_terminal live = NONE ==>
  ~dcs_wins k read live names DCSDead /\ ~dcs_wins k read live names (DCSLeaf y)
Proof simp[dcs_not_terminal,dcs_wins_def] >> metis_tac[]
QED

Triviality dcs_ask_inversion:
  live <> [] /\ dcs_wins (SUC k) read live names (DCSAsk n arms) ==>
  MEM n names /\ (!x. MEM x live ==> IS_SOME (read n x)) /\
  !v. MEM v (dcs_values read live n) ==>
       ?child. ALOOKUP arms v = SOME child /\ dcs_wins k read (dcs_part read live n v) names child
Proof
  strip_tac >> `?x. MEM x live` by (Cases_on `live` >> fs[] >> metis_tac[]) >>
  fs[dcs_wins_def,dcs_drive_ask] >>
  conj_tac >- metis_tac[] >> conj_tac >- metis_tac[IS_SOME_EXISTS] >>
  simp[dcs_values_mem,dcs_part_mem] >> rpt strip_tac >>
  `?child. ALOOKUP arms v = SOME child` by metis_tac[SOME_11] >>
  qexists_tac `child` >> simp[] >> metis_tac[SOME_11]
QED

Triviality dcs_constant_arm:
  live <> [] /\ (!x. MEM x live ==> IS_SOME (read n x)) /\ ~dcs_useful read live n ==>
  ?v. MEM v (dcs_values read live n) /\ dcs_part read live n v = live
Proof
  strip_tac >> `?x. MEM x live` by (Cases_on `live` >> fs[] >> metis_tac[]) >>
  `?v. read n x = SOME v` by metis_tac[IS_SOME_EXISTS] >>
  qexists_tac `v` >> fs[dcs_useful_exact,dcs_values_mem,dcs_part_def,FILTER_EQ_ID,EVERY_MEM] >>
  metis_tac[IS_SOME_DEF]
QED

(* Completeness compares against arbitrary trees that identify every target
   in the execution semantics, including redundant same-answer questions.
   Such a question has just one live arm; discarding it only saves fuel. *)
Theorem dcs_solve_complete:
  !k live tree. dcs_wins k read live names tree ==> dcs_solve k read live names <> NONE
Proof
  Induct
  >- (rpt gen_tac >> Cases_on `tree` >> simp[dcs_wins_def,dcs_drive_def,dcs_solve_def,dcs_not_terminal] >>
      metis_tac[]) >>
  rpt gen_tac >> strip_tac >> Cases_on `dcs_terminal live = NONE` >> simp[dcs_solve_step] >>
  Cases_on `tree` >> fs[dcs_nontrivial_leaf] >>
  rename1 `dcs_wins (SUC k) read live names (DCSAsk n arms)` >>
  `live <> []` by metis_tac[dcs_terminal_def,NOT_SOME_NONE] >>
  drule_all dcs_ask_inversion >> strip_tac >> Cases_on `dcs_useful read live n`
  >- metis_tac[] >>
  `?v. MEM v (dcs_values read live n) /\ dcs_part read live n v = live` by metis_tac[dcs_constant_arm] >>
  `dcs_solve k read live names <> NONE` by metis_tac[] >>
  metis_tac[dcs_solve_monotone,dcs_solve_step]
QED

Theorem dcs_synthesis_exact:
  dcs_solve k read live names <> NONE <=> ?t. dcs_wins k read live names t
Proof metis_tac[dcs_solve_sound,dcs_solve_complete,option_CASES]
QED

(* A serial number (the first field) determines a deck and a local berth.
   Each deck's berth reader is partial outside that deck. A uniform static
   schedule therefore has access only to the deck coordinate on all rows. *)
Definition dcs_berth_read_def:
  dcs_berth_read n x = dc_read (\x. [[x]]) x
    [(0n, DCPLookup [(0,0);(1,0);(2,1);(3,1)] (DCPField 0 0));
     (1, DCPLookup [(0,0);(1,1)] (DCPField 0 0));
     (2, DCPLookup [(2,0);(3,1)] (DCPField 0 0))] n
End

Theorem dcs_berth_synthesis:
  dcs_solve 2 dcs_berth_read [0;1;2;3] [0;1;2] =
  SOME (DCSAsk 0 [(0,DCSAsk 1 [(0,DCSLeaf 0);(1,DCSLeaf 1)]);
                  (1,DCSAsk 2 [(0,DCSLeaf 2);(1,DCSLeaf 3)])]) /\
  dcs_solve 1 dcs_berth_read [0;1;2;3] [0;1;2] = NONE
Proof EVAL_TAC
QED

Triviality dcs_berth_partial:
  dcs_berth_read 1 2 = NONE /\ dcs_berth_read 2 0 = NONE /\ dcs_berth_read 0 0 = dcs_berth_read 0 1
Proof EVAL_TAC
QED

Theorem dcs_berth_static_obstruction:
  EVERY (\n. MEM n [0n;1;2] /\ EVERY (\x. IS_SOME (dcs_berth_read n x)) [0;1;2;3]) qs ==>
  MAP (\n. dcs_berth_read n 0) qs = MAP (\n. dcs_berth_read n 1) qs
Proof
  Induct_on `qs` >> simp[] >> gen_tac >> strip_tac >> simp[] >>
  fs[dcs_berth_partial] >> metis_tac[dcs_berth_partial,IS_SOME_DEF]
QED

Theorem dcs_fuel_weaken:
  k <= h /\ dcs_solve k read live names <> NONE ==> dcs_solve h read live names <> NONE
Proof
  rw[LESS_EQ_EXISTS] >> Induct_on `p` >> simp[ADD_CLAUSES,dcs_solve_monotone]
QED

Triviality dcs_nontrivial_size:
  dcs_terminal live = NONE ==> ?b. LENGTH live = SUC (SUC b)
Proof Cases_on `live` >> simp[dcs_terminal_def] >> Cases_on `t` >> simp[]
QED

(* A successful adaptive question loses at least one old target. This gives
   a complete, roster-derived search budget even if no budget was supplied. *)
Theorem dcs_archive_bound:
  !k live. dcs_solve k read live names <> NONE ==>
    dcs_solve (PRE (LENGTH live)) read live names <> NONE
Proof
  Induct
  >- (rpt strip_tac >> metis_tac[dcs_fuel_weaken,ZERO_LESS_EQ]) >>
  gen_tac >> disch_tac >> Cases_on `dcs_terminal live = NONE`
  >- (fs[dcs_solve_step] >> `?b. LENGTH live = SUC (SUC b)` by metis_tac[dcs_nontrivial_size] >>
      simp[dcs_solve_step] >> qexists_tac `n` >> simp[] >> gen_tac >> disch_tac >>
      `LENGTH (dcs_part read live n v) < LENGTH live` by metis_tac[dcs_strict_reply] >>
      `PRE (LENGTH (dcs_part read live n v)) <= b` by decide_tac >>
      metis_tac[dcs_fuel_weaken]) >>
  `dcs_solve 0 read live names <> NONE` by simp[dcs_solve_def] >>
  metis_tac[dcs_fuel_weaken,ZERO_LESS_EQ]
QED

Theorem dcs_finite_decision:
  dcs_solve (PRE (LENGTH live)) read live names <> NONE <=>
    ?k t. dcs_wins k read live names t
Proof metis_tac[dcs_synthesis_exact,dcs_archive_bound]
QED
