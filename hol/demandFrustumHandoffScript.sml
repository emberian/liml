Theory demandFrustumHandoff
Ancestors demandFrustum generativeDemandTransfer generativeDemandWire generativeDemandCut
          generativeDemand generativeFrameWire list pair option

Definition gdh_open_def:
  gdh_open fs im = gdw_wire (4::(gfw_put_rows fs ++ gdw_put_image im))
End
Definition gdh_send_def:
  gdh_send fs (tag,raw,w) offered = gdw_wire (5::tag::raw::w::(gfw_put_rows fs ++ offered))
End
Definition gdh_held_def:
  (gdh_held (n::xs) <=> n = 6 \/ n = 7) /\
  (gdh_held [] <=> F)
End
Definition gdh_hops_def:
  gdh_hops [] frame = [TAKE 5 frame] /\
  gdh_hops ((fs,e)::more) frame = TAKE 5 frame ::
    (if gdh_held frame then gdh_hops more (gdh_send fs e frame) else [])
End

Theorem gdh_head:
  TAKE 5 (gdh_open fs im) = gdv_visible fs im []
Proof
  simp[gdh_open_def,gdw_open_words,gdv_visible_def,gd_replay_def] >>
  Cases_on `gdw_run fs im` >> simp[gdw_emit_def,gdw_pending_def,gd_observe_def]
QED
Theorem gdh_held_open:
  gdh_held (gdh_open fs im) <=> gdw_pending (gdw_run fs im)
Proof
  simp[gdh_open_def,gdw_open_words] >> Cases_on `gdw_run fs im` >>
  simp[gdw_emit_def,gdw_pending_def,gd_observe_def,gdh_held_def]
QED
Theorem gdh_held_head:
  gdh_held frame <=> gdh_held (TAKE 5 frame)
Proof Cases_on `frame` >> simp[gdh_held_def]
QED

(* Fresh process receives only the old issued bytes, a different table, and
   an external event. A revoked prefix is the absorbing [2] observation. *)
Theorem gdh_cold_delivery:
  gdh_held (gdh_open old im) ==>
  gdh_send fs e (gdh_open old im) = gdh_open fs (gdw_append im e)
Proof
  simp[gdh_held_open] >> strip_tac >> PairCases_on `e` >>
  drule_then (qspec_then `fs` mp_tac) gdt_restore >>
  Cases_on `gdt_missing fs im = []` >> simp[] >> strip_tac
  >- (qsuff_tac `gdh_send fs (e0,e1,e2) (gdh_open old im) =
         gdw_emit (gdw_append im (e0,e1,e2)) (gdw_run fs (gdw_append im (e0,e1,e2)))`
      >- simp[gdh_open_def,gdw_open_words] >>
      PURE_REWRITE_TAC [gdh_send_def,gdh_open_def] >> irule gdw_resume_cut >> simp[]) >>
  qsuff_tac `gdh_send fs (e0,e1,e2) (gdh_open old im) = [2]`
  >- simp[gdh_open_def,gdw_open_words,gdw_run_append,gd_step_def,gdw_emit_def,gdw_pending_def,gd_observe_def] >>
  PURE_REWRITE_TAC [gdh_send_def,gdh_open_def] >> irule gdw_revoke_cut >> simp[]
QED

Theorem gdh_extension:
  gdv_visible fs (gdw_append im e) es = gdv_visible fs im (e::es)
Proof simp[gdv_visible_def,gdw_run_append,gd_replay_def]
QED

Theorem gdh_congruence:
  gdv_same mode l r ==> gdv_same mode (gdw_append l e) (gdw_append r e)
Proof simp[gdv_exact,gdh_extension]
QED

(* No fixed installation is assumed across handoffs. Each receiver sees
   an immutable, independently chosen grant table for its one command. *)
Theorem gdh_every_cut_route:
  !schedule old l r. gdv_same NONE l r ==>
    gdh_hops schedule (gdh_open old l) = gdh_hops schedule (gdh_open old r)
Proof
  Induct >> rpt gen_tac >> strip_tac
  >- (simp[gdh_hops_def,gdh_head] >> fs[gdv_exact,gdv_allowed_def]) >>
  PairCases_on `h` >>
  `TAKE 5 (gdh_open old l) = TAKE 5 (gdh_open old r)`
    by (simp[gdh_head] >> fs[gdv_exact,gdv_allowed_def]) >>
  `gdh_held (gdh_open old l) = gdh_held (gdh_open old r)` by metis_tac[gdh_held_head] >>
  Cases_on `gdh_held (gdh_open old l)` >> fs[gdh_hops_def] >>
  simp[gdh_cold_delivery] >> metis_tac[gdh_congruence]
QED
