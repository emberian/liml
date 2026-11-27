Theory dynamicReindex
Ancestors
  residentDynamics list pair option arithmetic combin

(* Rename values and receipt tokens separately. A world map can change
   representation freely provided each handler call commutes with it. *)
Definition dmap_expr_def:
  dmap_expr f (DLit n) = DLit (f n) /\ dmap_expr f (DVar i) = DVar i
End
Definition dmap_prog_def:
  dmap_prog f (DReturn t) = DReturn (dmap_expr f t) /\
  dmap_prog f (DCall c t) = DCall c (dmap_expr f t) /\
  dmap_prog f (DTest a b) = DTest (dmap_expr f a) (dmap_expr f b) /\
  dmap_prog f (DAlt p q) = DAlt (dmap_prog f p) (dmap_prog f q) /\
  dmap_prog f (DBind p q) = DBind (dmap_prog f p) (dmap_prog f q)
End
Definition dmap_response_def:
  dmap_response f e (Granted x p) = Granted (f x) (e p) /\
  dmap_response f e (Deferred ticket) = Deferred (e ticket) /\
  dmap_response f e (Denied reason) = Denied (e reason)
End
Definition dmap_result_def:
  dmap_result f e (Returned x) = Returned (f x) /\
  dmap_result f e (Parked ticket) = Parked (e ticket) /\
  dmap_result f e (Refused reason) = Refused (e reason) /\
  dmap_result f e BadScope = BadScope
End
Definition dmap_mark_def:
  dmap_mark f e (Arm b) = Arm b /\
  dmap_mark f e (Performed c x a) = Performed c (f x) (dmap_response f e a)
End
Definition dmap_run_def:
  dmap_run w f e (trace,s,r) =
    (MAP (dmap_mark f e) trace,w s,dmap_result f e r)
End
Definition handler_map_def:
  handler_map w f e H G <=>
    f 0 = 0 /\ e 0 = 0 /\ (!x y. f x = f y ==> x = y) /\
    !s c a. G (w s) c (f a) = (let (v,r) = H s c a in (w v,dmap_response f e r))
End

Theorem dget_natural:
  dget (MAP f env) (dmap_expr f t) = OPTION_MAP f (dget env t)
Proof
  Cases_on `t` >> rw[dmap_expr_def,dget_def,EL_MAP]
QED
Theorem outcome_natural:
  outcome_of (dmap_response f e a) = dmap_result f e (outcome_of a)
Proof
  Cases_on `a` >> simp[dmap_response_def,dmap_result_def,outcome_of_def]
QED
Theorem prefix_natural:
  !runs. MAP (dmap_run w f e) (dprefixes t runs) =
    dprefixes (MAP (dmap_mark f e) t) (MAP (dmap_run w f e) runs)
Proof
  Induct >> simp[dprefixes_def] >> Cases_on `h` >> Cases_on `r` >>
  fs[dmap_run_def,MAP_APPEND,dprefixes_def]
QED
Theorem dnext_natural:
  (!s v. l (w s) (f v) = MAP (dmap_run w f e) (k s v)) ==>
    !entry. dnext l (dmap_run w f e entry) = MAP (dmap_run w f e) (dnext k entry)
Proof
  strip_tac >> PairCases >> Cases_on `entry2` >>
  simp[dmap_run_def,dmap_result_def,dnext_def,prefix_natural]
QED

Theorem exec_reindexed:
  handler_map w f e H G ==> !p env s.
    dexec G (dmap_prog f p) (MAP f env) (w s) =
    MAP (dmap_run w f e) (dexec H p env s)
Proof
  strip_tac >> Induct
  >- (rpt gen_tac >> simp[dmap_prog_def,dexec_def,dget_natural] >>
      Cases_on `dget env d` >> simp[dmap_run_def,dmap_result_def])
  >- (rpt gen_tac >> simp[dmap_prog_def,dexec_def,dget_natural] >>
      Cases_on `dget env d0` >> simp[dmap_run_def,dmap_result_def] >>
      Cases_on `H s d x` >> fs[handler_map_def] >>
      simp[dmap_run_def,dmap_mark_def,outcome_natural])
  >- (rpt gen_tac >> simp[dmap_prog_def,dexec_def,dget_natural] >>
      Cases_on `dget env d` >> Cases_on `dget env d0` >>
      fs[dmap_run_def,dmap_result_def,handler_map_def] >> rw[] >> fs[dmap_result_def] >> metis_tac[])
  >- simp[dmap_prog_def,dexec_def,dprefix_def,prefix_natural,dmap_mark_def] >>
  rpt gen_tac >> simp[dmap_prog_def,dexec_def,MAP_FLAT,MAP_MAP_o] >>
  AP_TERM_TAC >> irule MAP_CONG >> simp[FORALL_PROD] >>
  rpt strip_tac >> irule dnext_natural >> rpt gen_tac >>
  qpat_x_assum `!env s. dexec G (dmap_prog f p') _ _ = _`
    (qspecl_then [`v::env`,`s'`] mp_tac) >> simp[]
QED

Theorem returning_image:
  (dmap_result f e r = Returned a <=> ?x. r = Returned x /\ f x = a) /\
  (Returned a = dmap_result f e r <=> ?x. r = Returned x /\ f x = a)
Proof
  Cases_on `r` >> simp[dmap_result_def]
QED

Theorem transported_diamond:
  handler_map w f e H G ==>
   (ddia G (dmap_prog f p) (MAP f env) (w s) Q <=>
    ddia H p env s (λt v y. Q (MAP (dmap_mark f e) t) (w v) (f y)))
Proof
  strip_tac >> drule exec_reindexed >> strip_tac >> simp[ddia_def,drun_def,MEM_MAP,EXISTS_PROD,dmap_run_def,returning_image] >>
  metis_tac[]
QED

Theorem transported_box:
  handler_map w f e H G ==>
   (dbox G (dmap_prog f p) (MAP f env) (w s) Q <=>
    dbox H p env s (λt v y. Q (MAP (dmap_mark f e) t) (w v) (f y)))
Proof
  strip_tac >> drule exec_reindexed >> strip_tac >> simp[dbox_def,drun_def,MEM_MAP,EXISTS_PROD,dmap_run_def,returning_image] >>
  metis_tac[]
QED

Theorem compose_handler_maps:
  handler_map w f e H G /\ handler_map w' f' e' G J ==>
    handler_map (w' o w) (f' o f) (e' o e) H J
Proof
  rw[handler_map_def] >> TRY (metis_tac[]) >>
  Cases_on `H s c a` >> fs[] >> Cases_on `r` >> simp[dmap_response_def]
QED

Theorem dmap_expr_comp:
  dmap_expr f' (dmap_expr f t) = dmap_expr (f' o f) t
Proof
  Cases_on `t` >> simp[dmap_expr_def]
QED
Theorem dmap_prog_comp:
  !p. dmap_prog f' (dmap_prog f p) = dmap_prog (f' o f) p
Proof
  Induct >> simp[dmap_prog_def,dmap_expr_comp]
QED

val _ = List.app (fn (n,th) => if null (hyp th) then () else raise Fail n)
  (DB.thms "dynamicReindex");
