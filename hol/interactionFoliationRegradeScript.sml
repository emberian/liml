Theory interactionFoliationRegrade
Ancestors interactionFoliationProbe list sum pair option

(* A change is a function on the current grade and the actual armed set.
   Its owner may create ports, retire ports, or regroup them. *)
Datatype:
  ifg_turn = IFGProbe 'a | IFGChange 'p
End

Definition ifg_futures_def:
  ifg_futures inputs visible (g,l) (h,m) <=> ifp_agree inputs visible g l h m
End

Definition ifg_step_def:
  (ifg_step inputs visible change (g,l) (IFGProbe a) =
     if inputs a then SOME (g,ifp_fire g l a) else NONE) /\
  (ifg_step inputs visible change (g,l) (IFGChange program) =
     let landing = change program (g,l) in
       if ifg_futures inputs visible (g,l) landing then SOME landing else NONE)
End

Definition ifg_drive_def:
  (ifg_drive inputs visible change s [] = SOME s) /\
  (ifg_drive inputs visible change s (t::ts) =
     OPTION_BIND (ifg_step inputs visible change s t) (λnext. ifg_drive inputs visible change next ts))
End

Definition ifg_probes_def:
  (ifg_probes [] = []) /\
  (ifg_probes (IFGProbe a :: ts) = a :: ifg_probes ts) /\
  (ifg_probes (IFGChange p :: ts) = ifg_probes ts)
End

Theorem ifg_probe_congruence:
  ifp_agree inputs visible g l h m /\ inputs a ==>
    ifp_agree inputs visible g (ifp_fire g l a) h (ifp_fire h m a)
Proof
  rw[ifp_agree_def] >>
  first_x_assum (qspecl_then [`a::word`,`v`] mp_tac) >> simp[ifp_run_def]
QED

Theorem ifg_legal_change:
  ifg_step inputs visible change (g,l) (IFGChange p) = SOME (h,m) <=>
    change p (g,l) = (h,m) /\
    (!v. visible v ==> (l v <=> m v)) /\
    (!v. visible v /\ l v ==> ifp_footprint inputs g l v = ifp_footprint inputs h m v)
Proof
  Cases_on `change p (g,l)` >>
  Cases_on `q = h` >> Cases_on `r = m` >> gvs[ifg_step_def,ifg_futures_def,ifp_regrade_exact]
QED

(* The reference can start in any experimentally equivalent state, even one
   with a different grade representation. Check each change where it occurs. *)
Triviality ifg_agree_trans:
  ifp_agree inputs visible g l h m /\ ifp_agree inputs visible h m k n ==>
    ifp_agree inputs visible g l k n
Proof rw[ifp_agree_def] >> metis_tac[]
QED

Theorem ifg_interleaved_futures:
  !ts g l h m endg endl.
    ifp_agree inputs visible g l h m /\
    ifg_drive inputs visible change (h,m) ts = SOME (endg,endl) ==>
    ifp_agree inputs visible g (ifp_run g l (ifg_probes ts)) endg endl
Proof
  Induct >- simp[ifg_drive_def,ifg_probes_def,ifp_run_def] >>
  gen_tac >> Cases_on `h` >> rpt gen_tac
  >- (Cases_on `inputs a` >> simp[ifg_step_def,ifg_drive_def,ifg_probes_def,ifp_run_def] >>
      strip_tac >> first_x_assum (qspecl_then
        [`g`,`ifp_fire g l a`,`h`,`ifp_fire h m a`,`endg`,`endl`] irule) >>
      metis_tac[ifg_probe_congruence]) >>
  Cases_on `change p (h,m)` >>
  Cases_on `ifp_agree inputs visible h m q r` >>
  simp[ifg_step_def,ifg_drive_def,ifg_probes_def,ifg_futures_def] >>
  strip_tac >> first_x_assum (qspecl_then [`g`,`l`,`q`,`r`,`endg`,`endl`] irule) >>
  metis_tac[ifg_agree_trans]
QED
