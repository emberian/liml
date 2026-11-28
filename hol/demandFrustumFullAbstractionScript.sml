Theory demandFrustumFullAbstraction
Ancestors demandFrustumHandoff demandFrustum generativeDemandWire generativeDemand list pair

Triviality gdh_stopped_exact:
  ~gdw_pending s /\ ~gdw_pending t /\ gd_observe s = gd_observe t ==> s = t
Proof Cases_on `s` >> Cases_on `t` >> simp[gdw_pending_def,gd_observe_def]
QED

(* A resident with its current installation fixed can still force any
   finite word of independently supplied next events, until the protocol
   stops. Observations after stopping are determined by that final state. *)
Theorem gdh_fixed_adequate:
  !es l r.
    (!tail. gdh_hops (MAP (λe. (fs,e)) tail) (gdh_open fs l) =
            gdh_hops (MAP (λe. (fs,e)) tail) (gdh_open fs r)) ==>
    gdv_visible fs l es = gdv_visible fs r es
Proof
  Induct >> rpt gen_tac >> strip_tac >>
  `TAKE 5 (gdh_open fs l) = TAKE 5 (gdh_open fs r)`
    by (qpat_x_assum `!tail. _` (qspec_then `[]` mp_tac) >> simp[gdh_hops_def])
  >- fs[gdh_head] >>
  `gdh_held (gdh_open fs l) = gdh_held (gdh_open fs r)` by metis_tac[gdh_held_head] >>
  Cases_on `gdh_held (gdh_open fs l)`
  >- (PURE_REWRITE_TAC [GSYM gdh_extension] >> first_x_assum irule >>
      gen_tac >> qpat_x_assum `!tail. _` (qspec_then `h::tail` mp_tac) >>
      fs[gdh_hops_def,gdh_cold_delivery]) >>
  `gdw_run fs l = gdw_run fs r`
    by (irule gdh_stopped_exact >> fs[gdh_held_open,gdh_head,gdv_visible_def,gd_replay_def]) >>
  simp[gdv_visible_def]
QED

Theorem gdh_full_abstraction:
  gdv_same NONE l r <=>
  !schedule old. gdh_hops schedule (gdh_open old l) = gdh_hops schedule (gdh_open old r)
Proof
  eq_tac >- metis_tac[gdh_every_cut_route] >>
  simp[gdv_exact,gdv_allowed_def] >> metis_tac[gdh_fixed_adequate]
QED
