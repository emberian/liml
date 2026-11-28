Theory interactionFoliationProjection
Ancestors interactionFoliationProbe list pair

(* The projected resident stores its display and the active input-to-display
   incidence relation. Neither projection contains an internal grade name. *)
Definition ifq_capture_def:
  ifq_capture inputs visible grade live =
    ((λv. visible v /\ live v),
     (λa v. visible v /\ live v /\ ifp_footprint inputs grade live v a))
End

Definition ifq_fire_def:
  ifq_fire (display,closes) a =
    ((λv. display v /\ ~closes a v),
     (λj v. closes j v /\ ~closes a v))
End

Definition ifq_run_def:
  (ifq_run cut [] = cut) /\
  (ifq_run cut (a::rest) = ifq_run (ifq_fire cut a) rest)
End

Theorem ifq_complete:
  ifq_capture inputs visible g l = ifq_capture inputs visible h m <=>
    ifp_agree inputs visible g l h m
Proof
  simp[ifq_capture_def,ifp_regrade_exact,FUN_EQ_THM,ifp_footprint_def] >>
  metis_tac[]
QED

Theorem ifq_derivative:
  inputs a ==>
    ifq_fire (ifq_capture inputs visible g live) a =
    ifq_capture inputs visible g (ifp_fire g live a)
Proof
  simp[ifq_fire_def,ifq_capture_def,ifp_fire_def,ifp_footprint_def,FUN_EQ_THM] >>
  metis_tac[]
QED

Theorem ifq_reopen:
  !word live. EVERY inputs word ==>
    ifq_run (ifq_capture inputs visible g live) word =
    ifq_capture inputs visible g (ifp_run g live word)
Proof Induct >> simp[ifq_run_def,ifp_run_def,ifq_derivative]
QED

(* Any archive that recovers every tested bit has a unique value of the
   projected resident at each represented image. This gives an explicit
   decoder from experiments of length at most one. *)
Definition ifq_readback_def:
  ifq_readback inputs visible read r =
    ((λv. visible v /\ read r [] v),
     (λa v. inputs a /\ visible v /\ read r [] v /\ ~read r [a] v))
End

Theorem ifq_factor:
  (!w v. EVERY inputs w /\ visible v ==>
     (read r w v <=> ifp_run g live w v)) ==>
  ifq_readback inputs visible read r = ifq_capture inputs visible g live
Proof
  strip_tac >>
  first_assum (qspec_then `[]` assume_tac) >>
  first_x_assum (fn th => assume_tac (GEN ``a:'a`` (Q.SPEC `[a]` th))) >>
  fs[ifp_run_def,ifp_fire_def] >>
  simp[ifq_readback_def,ifq_capture_def,ifp_footprint_def,FUN_EQ_THM] >>
  metis_tac[]
QED
