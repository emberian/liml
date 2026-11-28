Theory fieldRegraftSegments
Ancestors
  fieldRegraftWalk replyProtocol list pair option arithmetic

Theorem frw_prefix_nil[simp]:
  frw_prefix [] [] r = r
Proof Cases_on `r` >> simp[frw_prefix_def]
QED

Theorem frw_prefix_append:
  frw_prefix ys ds (frw_prefix zs es r) = frw_prefix (ys ++ zs) (ds ++ es) r
Proof Cases_on `r` >> simp[frw_prefix_def]
QED

(* Resuming from the two real derivative states after a successful prefix
   computes the same answer (or the same absolute stop) as a single pass. *)
Theorem frw_walk_append:
  !pre idx oldSt newSt ys ds om od nm. frw_walk prog idx oldR newR oldSt newSt pre = FRWMoved ys ds /\
    rp_walk oldSt pre = SOME (om,od) /\ rp_walk newSt ys = SOME (nm,ds) ==>
    !rest. frw_walk prog idx oldR newR oldSt newSt (pre ++ rest) =
           frw_prefix ys ds (frw_walk prog (idx + LENGTH pre) oldR newR om nm rest)
Proof
  Induct >- (simp[frw_walk_def,rp_walk_def] >> rpt strip_tac >> gvs[rp_walk_def]) >>
  rpt gen_tac >> simp[frw_cons_moved,PULL_EXISTS] >> rpt strip_tac >> gvs[] >>
  imp_res_tac frw_one_step >> fs[rp_walk_def,AllCaseEqs()] >> gvs[] >>
  simp[frw_walk_def,ADD_CLAUSES] >>
  first_x_assum (qspecl_then [`SUC idx`,`om'`,`nm'`,`t`,`es`,`om`,`es'`,`nm`] mp_tac) >>
  simp[frw_prefix_append,ADD_CLAUSES]
QED

Theorem frw_cons_stop:
  frw_walk prog idx oldR newR oldSt newSt (x::xs) = FRWStop k why <=>
    (frw_one prog idx oldR newR oldSt newSt x = FRWBreak why /\ k = idx) \/
    ?y om nm ds. frw_one prog idx oldR newR oldSt newSt x = FRWField y om nm ds /\
                 frw_walk prog (SUC idx) oldR newR om nm xs = FRWStop k why
Proof
  Cases_on `frw_one prog idx oldR newR oldSt newSt x` >> simp[frw_walk_def] >>
  rename1 `frw_prefix [y] ds (frw_walk prog (SUC idx) oldR newR om nm xs)` >>
  Cases_on `frw_walk prog (SUC idx) oldR newR om nm xs` >> simp[frw_prefix_def] >> metis_tac[]
QED

Definition frw_failure_at_def:
  frw_failure_at prog idx oldR newR oldSt newSt past k why <=>
  ?pre x rest ys ds om od nm. past = pre ++ x::rest /\ k = idx + LENGTH pre /\
    frw_walk prog idx oldR newR oldSt newSt pre = FRWMoved ys ds /\
    rp_walk oldSt pre = SOME (om,od) /\ rp_walk newSt ys = SOME (nm,ds) /\
    frw_one prog k oldR newR om nm x = FRWBreak why
End

Triviality frws_failure_sound:
  frw_failure_at prog idx oldR newR oldSt newSt past k why ==>
  frw_walk prog idx oldR newR oldSt newSt past = FRWStop k why
Proof
  simp[frw_failure_at_def] >> strip_tac >> gvs[] >>
  drule_all frw_walk_append >> disch_then (qspec_then `x::rest` mp_tac) >>
  simp[frw_walk_def,frw_prefix_def] >> pure_rewrite_tac[GSYM APPEND_ASSOC,APPEND] >> simp[]
QED

Triviality frws_here:
  frw_one prog idx oldR newR oldSt newSt x = FRWBreak why ==>
  frw_failure_at prog idx oldR newR oldSt newSt (x::xs) idx why
Proof
  strip_tac >> simp[frw_failure_at_def] >> qexists_tac `[]` >> simp[frw_walk_def,rp_walk_def]
QED

Triviality frws_later:
  frw_one prog idx oldR newR oldSt newSt h = FRWField y oldMid newMid hd /\
  frw_failure_at prog (SUC idx) oldR newR oldMid newMid xs k why ==>
  frw_failure_at prog idx oldR newR oldSt newSt (h::xs) k why
Proof
  simp[frw_failure_at_def] >> strip_tac >> gvs[] >>
  imp_res_tac frw_one_step >> qexistsl_tac [`h::pre`,`x`,`rest`,`y::ys`,`hd++ds`,`om`,`os++od`,`nm`] >>
  simp[frw_walk_def,rp_walk_def,frw_prefix_def,ADD_CLAUSES]
QED

Theorem frw_stop_exact:
  !past idx oldSt newSt. frw_walk prog idx oldR newR oldSt newSt past = FRWStop k why <=>
  frw_failure_at prog idx oldR newR oldSt newSt past k why
Proof
  Induct >- simp[frw_walk_def,frw_failure_at_def] >>
  rpt gen_tac >> eq_tac >- (simp[frw_cons_stop] >> metis_tac[frws_here,frws_later]) >>
  metis_tac[frws_failure_sound]
QED

Theorem frw_stop_bounds:
  frw_walk prog idx oldR newR oldSt newSt past = FRWStop k why ==>
    idx <= k /\ k < idx + LENGTH past /\ why <= 2
Proof
  simp[frw_stop_exact,frw_failure_at_def] >> strip_tac >> gvs[] >> fs[frw_one_stop] >> decide_tac
QED
