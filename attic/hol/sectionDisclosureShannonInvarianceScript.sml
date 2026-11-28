Theory sectionDisclosureShannonInvariance
Ancestors sectionRouteStrategy dependentCoordinateStrategy list rich_list pair option arithmetic

(* A bit test that is constant in the current fiber costs nothing to
   resolve there. A single other bit test may distinguish exactly the
   same cases with either orientation. Nothing is assumed outside ws. *)
Definition ssi_covers_def:
  ssi_covers ws read names read' names' <=>
    !k. MEM k names ==>
      (?b. !w. MEM w ws ==> read k w = b) \/
      ?k' pol. MEM k' names' /\
        !w. MEM w ws ==> read k w = (if pol then read' k' w else ~read' k' w)
End

Theorem ssi_covers_subset:
  ssi_covers ws read names read' names' /\ (!w. MEM w vs ==> MEM w ws) ==>
  ssi_covers vs read names read' names'
Proof simp[ssi_covers_def] >> metis_tac[]
QED

Definition ssi_consistent_def:
  ssi_consistent read past ws =
    FILTER (λw. EVERY (λ(k,b). read k w = b) past) ws
End

Theorem ssi_paid:
  MEM (k,b) past /\ MEM w (ssi_consistent read past ws) ==> read k w = b
Proof simp[ssi_consistent_def,MEM_FILTER,EVERY_MEM,FORALL_PROD] >> metis_tac[]
QED

Theorem ssi_forget_cached:
  ssi_covers (ssi_consistent read past ws) read names read
    (FILTER (λk. ~MEM k (MAP FST past)) names)
Proof
  simp[ssi_covers_def,MEM_FILTER,MEM_MAP,EXISTS_PROD] >> rpt strip_tac >>
  Cases_on `?b. MEM (k,b) past` >- metis_tac[ssi_paid] >>
  disj2_tac >> qexistsl_tac [`k`,`T`] >> simp[] >> metis_tac[]
QED

Theorem ssi_menu_inclusion:
  (!k. MEM k names ==> MEM k names') ==> ssi_covers ws read names read names'
Proof rw[ssi_covers_def] >> disj2_tac >> qexistsl_tac [`k`,`T`] >> simp[]
QED

(* A class is allowed precisely the common answers of all its physical
   incarnations in this candidate list. Rows may overlap in their legal
   answers without being equal or having a unique canonical answer. *)
Definition ssi_meet_def:
  ssi_meet rep ws legal c a <=> !w. MEM w ws /\ rep w = c ==> legal w a
End

Theorem ssi_meet_terminal:
  EVERY (λc. ssi_meet rep ws legal c a) (MAP rep ws) <=> EVERY (λw. legal w a) ws
Proof simp[ssi_meet_def,EVERY_MEM,MEM_MAP] >> metis_tac[]
QED

Theorem ssi_meet_read:
  (!w. MEM w ws ==> read k w = view k (rep w)) ==>
  MAP rep (FILTER (λw. read k w = b) ws) =
    FILTER (λc. view k c = b) (MAP rep ws)
Proof Induct_on `ws` >> simp[] >> rpt strip_tac >> Cases_on `view k (rep h) = b` >> fs[]
QED

Theorem ssi_leaf_fold:
  (!w. MEM w ws ==> legal w (choose (rep w))) <=>
  (!c. MEM c (MAP rep ws) ==> ssi_meet rep ws legal c (choose c))
Proof simp[ssi_meet_def,MEM_MAP] >> metis_tac[]
QED

(* Physical states consistent with the current public answers comprise
   whole classes of the original pool. Classes may be represented once
   even when physical positions or submitted records were duplicated. *)
Definition ssi_closed_def:
  ssi_closed rep pool live classes <=>
     (!w. MEM w live <=> MEM w pool /\ MEM (rep w) classes) /\
     (!c. MEM c classes ==> ?w. MEM w live /\ rep w = c)
End

Theorem ssi_closed_initial:
  (!c. MEM c classes <=> MEM c (MAP rep pool)) ==>
  ssi_closed rep pool pool classes
Proof simp[ssi_closed_def,MEM_MAP] >> metis_tac[]
QED

Theorem ssi_closed_nil:
  ssi_closed rep pool live classes ==> (live = [] <=> classes = [])
Proof Cases_on `live` >> Cases_on `classes` >> simp[ssi_closed_def] >> metis_tac[]
QED

Theorem ssi_closed_legal:
  ssi_closed rep pool live classes ==>
  (EVERY (λw. legal w a) live <=> EVERY (λc. ssi_meet rep pool legal c a) classes)
Proof simp[ssi_closed_def,ssi_meet_def,EVERY_MEM] >> metis_tac[]
QED

Theorem ssi_closed_filter:
  ssi_closed rep pool live classes /\ (!w. MEM w pool ==> p w = q (rep w)) ==>
  ssi_closed rep pool (FILTER p live) (FILTER q classes)
Proof simp[ssi_closed_def,MEM_FILTER] >> metis_tac[]
QED

Triviality ssi_part_equal:
  (!w. MEM w ws ==> p w = q w) ==> FILTER p ws = FILTER q ws
Proof Induct_on `ws` >> simp[] >> rpt strip_tac >> Cases_on `q h` >> fs[]
QED

Triviality ssi_split_not_constant:
  srs_split read k ws ==> ~(?b. !w. MEM w ws ==> read k w = b)
Proof simp[srs_split_def,srs_part_def,FILTER_EQ_NIL,EVERY_MEM] >> metis_tac[]
QED

Theorem ssi_split_match:
  ssi_covers ws read names read' names' /\ MEM k names /\ srs_split read k ws ==>
  ?j. MEM j names' /\ srs_split read' j ws /\
   ((srs_part read k F ws = srs_part read' j F ws /\
     srs_part read k T ws = srs_part read' j T ws) \/
    (srs_part read k F ws = srs_part read' j T ws /\
     srs_part read k T ws = srs_part read' j F ws))
Proof
  strip_tac >>
  `~(?b. !w. MEM w ws ==> read k w = b)` by (irule ssi_split_not_constant >> asm_rewrite_tac[]) >>
  fs[ssi_covers_def] >>
  qpat_x_assum `!k. MEM k names ==> _` (qspec_then `k` mp_tac) >> simp[] >>
  disch_then (DISJ_CASES_THEN2 (qx_choose_then `b` strip_assume_tac)
    (qx_choosel_then [`j`,`pol`] strip_assume_tac)) >- metis_tac[] >>
  `!b. srs_part read k b ws = srs_part read' j (if pol then b else ~b) ws`
    by (gen_tac >> simp[srs_part_def] >> irule ssi_part_equal >>
        Cases_on `pol` >> Cases_on `b` >> fs[]) >>
  qexists_tac `j` >> Cases_on `pol` >> fs[srs_split_def]
QED

Theorem ssi_budget_simulation:
  !d ws. ssi_covers ws read names read' names' /\
    srs_solve d read legal names answers ws <> NONE ==>
    srs_solve d read' legal names' answers ws <> NONE
Proof
  Induct >- simp[srs_solve_def] >> gen_tac >>
  once_rewrite_tac[srs_solve_step] >> rpt strip_tac >> simp[] >>
  drule_all ssi_split_match >> strip_tac >>
  `!b. ssi_covers (srs_part read k b ws) read names read' names'`
      by (gen_tac >> irule ssi_covers_subset >> qexists_tac `ws` >> simp[]) >>
  metis_tac[]
QED

Theorem ssi_cached_budget:
  srs_solve d read legal names answers (ssi_consistent read hist ws) <> NONE <=>
  srs_solve d read legal (FILTER (λk. ~MEM k (MAP FST hist)) names)
    answers (ssi_consistent read hist ws) <> NONE
Proof eq_tac >> metis_tac[ssi_budget_simulation,ssi_forget_cached,ssi_menu_inclusion,MEM_FILTER]
QED

(* The complete original pool, held fixed during every recursive call,
   determines a class's acceptable answers. Restricting by a legal read
   only admits or removes whole classes, so every recursive leaf pays
   exactly the same obligation in either presentation. *)
Triviality ssi_terminal_same:
  ssi_closed rep pool live classes ==>
  srs_terminal legal answers live = srs_terminal (ssi_meet rep pool legal) answers classes
Proof
  strip_tac >>
  `live = [] <=> classes = []` by metis_tac[ssi_closed_nil] >>
  `(λa. EVERY (λw. legal w a) live) = (λa. EVERY (λc. ssi_meet rep pool legal c a) classes)`
    by (simp[FUN_EQ_THM] >> gen_tac >> irule ssi_closed_legal >> simp[]) >>
  simp[srs_terminal_def,NULL_EQ]
QED

Triviality ssi_first_same:
  !xs. (!k. MEM k xs ==> f k = g k) ==> dcs_first f xs = dcs_first g xs
Proof Induct >> simp[dcs_first_def] >> rpt strip_tac >> Cases_on `g h` >> fs[]
QED

Theorem ssi_tree_quotient:
  (!k w. MEM k names /\ MEM w pool ==> read k w = view k (rep w)) ==>
  !d live classes. ssi_closed rep pool live classes ==>
    srs_solve d read legal names answers live =
    srs_solve d view (ssi_meet rep pool legal) names answers classes
Proof
  strip_tac >> Induct
  >- (simp[srs_solve_def] >> metis_tac[ssi_terminal_same]) >>
  rpt gen_tac >> strip_tac >>
  `srs_terminal legal answers live = srs_terminal (ssi_meet rep pool legal) answers classes`
    by (irule ssi_terminal_same >> simp[]) >>
  Cases_on `srs_terminal (ssi_meet rep pool legal) answers classes` >> fs[srs_solve_def] >>
  irule ssi_first_same >> rpt strip_tac >>
  `!b. ssi_closed rep pool (srs_part read k b live) (srs_part view k b classes)`
    by (simp[srs_part_def] >> rpt strip_tac >> irule ssi_closed_filter >> simp[]) >>
  `srs_split read k live <=> srs_split view k classes`
    by (simp[srs_split_def] >> metis_tac[ssi_closed_nil]) >>
  `!b. srs_solve d read legal names answers (srs_part read k b live) =
        srs_solve d view (ssi_meet rep pool legal) names answers (srs_part view k b classes)`
    by (gen_tac >> first_x_assum irule >> simp[]) >>
  simp[srs_try_def]
QED

Theorem ssi_fold_worlds:
  (!k w. MEM k names /\ MEM w ws ==> read k w = view k (rep w)) ==>
  srs_solve d read legal names answers ws =
    srs_solve d view (ssi_meet rep ws legal) names answers (nub (MAP rep ws))
Proof
  strip_tac >> irule ssi_tree_quotient >> simp[ssi_closed_def,MEM_nub,MEM_MAP] >> metis_tac[]
QED

(* A finite resident can ask again. Charge zero when all worlds still
   consistent with the transcript agree on that answer. These determined
   questions include exact repeats, aliases and logically implied facts. *)
Definition ssi_meter_def:
  (ssi_meter SRSEmpty d read legal names answers ws <=> ws = []) /\
  (ssi_meter (SRSStop a) d read legal names answers ws <=>
     ws = [] \/ (MEM a answers /\ EVERY (λw. legal w a) ws)) /\
  (ssi_meter (SRSAsk k l r) d read legal names answers ws <=>
     ws = [] \/ MEM k names /\
       if srs_split read k ws then
         0 < d /\ ssi_meter l (d - 1) read legal names answers (srs_part read k F ws) /\
                  ssi_meter r (d - 1) read legal names answers (srs_part read k T ws)
       else ssi_meter l d read legal names answers (srs_part read k F ws) /\
            ssi_meter r d read legal names answers (srs_part read k T ws))
End

Triviality ssi_stop_solve:
  srs_terminal legal answers ws <> NONE ==> srs_solve d read legal names answers ws <> NONE
Proof Cases_on `d` >> Cases_on `srs_terminal legal answers ws` >> simp[srs_solve_def]
QED

Triviality ssi_constant_case:
  ~srs_split read k ws ==> srs_part read k F ws = ws \/ srs_part read k T ws = ws
Proof simp[srs_split_def,srs_part_def,FILTER_EQ_NIL,FILTER_EQ_ID,EVERY_MEM] >> metis_tac[]
QED

Theorem ssi_meter_sound:
  !t d ws. ssi_meter t d read legal names answers ws ==> srs_solve d read legal names answers ws <> NONE
Proof
  Induct
  >- (simp[ssi_meter_def] >> metis_tac[ssi_stop_solve,srs_terminal_iff])
  >- (simp[ssi_meter_def] >> metis_tac[ssi_stop_solve,srs_terminal_iff]) >>
  simp[ssi_meter_def] >> rpt gen_tac >> strip_tac
  >- metis_tac[ssi_stop_solve,srs_terminal_iff] >>
  Cases_on `srs_split read b ws` >> fs[]
  >- (Cases_on `d` >> fs[] >> metis_tac[srs_solve_step])
  >> metis_tac[ssi_constant_case]
QED

Theorem ssi_meter_complete:
  !d ws. srs_solve d read legal names answers ws <> NONE ==> ?t. ssi_meter t d read legal names answers ws
Proof
  `!ws d. srs_terminal legal answers ws <> NONE ==> ?t. ssi_meter t d read legal names answers ws`
    by (pure_rewrite_tac[srs_terminal_iff] >> rpt strip_tac
        >- (qexists_tac `SRSEmpty` >> simp[ssi_meter_def])
        >> qexists_tac `SRSStop a` >> simp[ssi_meter_def]) >>
  Induct >- (simp[srs_solve_def] >> metis_tac[]) >>
  gen_tac >> pure_rewrite_tac[srs_solve_step] >> strip_tac >- metis_tac[] >>
  `?l. ssi_meter l d read legal names answers (srs_part read k F ws)` by metis_tac[] >>
  `?r. ssi_meter r d read legal names answers (srs_part read k T ws)` by metis_tac[] >>
  qexists_tac `SRSAsk k l r` >> simp[ssi_meter_def]
QED

Theorem ssi_free_reads_exact:
  (?t. ssi_meter t d read legal names answers ws) <=>
  srs_solve d read legal names answers ws <> NONE
Proof metis_tac[ssi_meter_complete,ssi_meter_sound]
QED

Theorem ssi_alias_budget:
  ssi_covers ws read names read' names' /\ ssi_covers ws read' names' read names ==>
  (srs_solve d read legal names answers ws <> NONE <=>
   srs_solve d read' legal names' answers ws <> NONE)
Proof metis_tac[ssi_budget_simulation]
QED

(* Reissuing the actual paid question consumes a second call in the
   ordinary execution of this same tree. The optimizing compiler issues
   it once; the zero-charge interpreter accepts the redundant version. *)
Theorem ssi_reread_example:
  let t = SRSAsk () (SRSAsk () (SRSStop F) SRSEmpty)
                    (SRSAsk () SRSEmpty (SRSStop T));
      r = (λ(k:unit) (w:bool). w)
  in ssi_meter t 1 r $= [()] [F;T] [F;T] /\
     ~srs_wins 1 r $= [()] [F;T] [F;T] t /\
     srs_solve 1 r $= [()] [F;T] [F;T] = SOME (SRSAsk () (SRSStop F) (SRSStop T))
Proof simp[LET_THM,srs_wins_def,FORALL_BOOL] >> EVAL_TAC
QED

(* If outputs overlap, replacing the intersection by the union would
   buy an answer at rank 0 which the second indistinguishable world refuses. *)
Theorem ssi_meet_example:
  let ok = (λ(w:bool) (a:num). a = 1 \/ a = (if w then 2 else 0));
      rep = (λ(w:bool). ())
  in ssi_meet rep [F;T] ok () 1 /\ ~ssi_meet rep [F;T] ok () 0 /\
     (∃w. MEM w [F;T] /\ rep w = () /\ ok w 0) /\
     srs_solve 0 (λ(k:unit) w. F) ok [] [0;1;2] [F;T] = SOME (SRSStop 1)
Proof simp[LET_THM,ssi_meet_def,FORALL_BOOL] >> EVAL_TAC >> qexists_tac `F` >> simp[]
QED

Theorem ssi_minimum:
  (∃t. srs_best read legal keys answers ws = SOME (d,t)) <=>
  srs_solve d read legal keys answers ws <> NONE /\
  !j. j < d ==> srs_solve j read legal keys answers ws = NONE
Proof pure_rewrite_tac[srs_best_exact,GSYM srs_bounded_exact] >> metis_tac[option_CASES,NOT_SOME_NONE]
QED

Theorem ssi_alias_minimum:
  ssi_covers ws read keys view names /\ ssi_covers ws view names read keys ==>
  ((∃t. srs_best read legal keys answers ws = SOME (d,t)) <=>
   (∃t. srs_best view legal names answers ws = SOME (d,t)))
Proof pure_rewrite_tac[ssi_minimum] >> metis_tac[ssi_alias_budget]
QED

Theorem ssi_fold_best:
  (!k w. MEM k names /\ MEM w ws ==> read k w = view k (rep w)) ==>
  srs_best read legal names answers ws =
    srs_best view (ssi_meet rep ws legal) names answers (nub (MAP rep ws))
Proof
  strip_tac >>
  `!d. srs_solve d read legal names answers ws =
    srs_solve d view (ssi_meet rep ws legal) names answers (nub (MAP rep ws))`
    by (gen_tac >> irule ssi_fold_worlds >> simp[]) >>
  `!d t. (srs_best read legal names answers ws = SOME (d,t)) <=>
    (srs_best view (ssi_meet rep ws legal) names answers (nub (MAP rep ws)) = SOME (d,t))`
    by (pure_rewrite_tac[srs_best_exact,GSYM srs_bounded_exact] >> asm_rewrite_tac[]) >>
  metis_tac[option_CASES,pair_CASES,NOT_SOME_NONE]
QED

val _ = List.app (fn (name,th) => if null (hyp th) then () else raise Fail name)
  (DB.thms "sectionDisclosureShannonInvariance");
