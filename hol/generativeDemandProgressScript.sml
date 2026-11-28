Theory generativeDemandProgress
Ancestors generativeDemandTyping generativeDemandCut generativeDemand
          generativeDemandSyntax list pair arithmetic

(* Demand and inspect each consume exactly one external event. Choosing a
   result and entering its follow block do not consume an extra event. *)
Definition gd_event_bound_def:
  gd_event_bound (GDDemand k p r) = SUC (gd_event_bound r) /\
  gd_event_bound (GDFinish k p) = 0 /\
  gd_event_bound (GDFollow k p t) = gd_event_bound t /\
  gd_event_bound (GDInspect k p y n) = SUC (MAX (gd_event_bound y) (gd_event_bound n))
End
Definition gd_remaining_def:
  gd_remaining (GDAsk c env i a w r) = SUC (gd_event_bound r) /\
  gd_remaining (GDRead c parent env a w y n) = SUC (MAX (gd_event_bound y) (gd_event_bound n)) /\
  gd_remaining (GDDone c a w) = 0 /\ gd_remaining GDBad = 0 /\ gd_remaining GDRevoked = 0
End
Theorem gd_issue_bound:
  gd_remaining (gd_issue c env t) <= gd_event_bound t
Proof Cases_on `t` >> rw[gd_event_bound_def,gd_issue_def] >>
  BasicProvers.every_case_tac >> simp[gd_remaining_def]
QED
Theorem gd_route_bound:
  gd_remaining (gd_route c parent env t) <= gd_event_bound t
Proof Cases_on `t` >> rw[gd_event_bound_def,gd_route_def] >>
  BasicProvers.every_case_tac >> simp[gd_remaining_def,gd_issue_bound]
QED
Theorem gd_start_bound:
  gd_remaining (gd_start rows home tree) <= gd_event_bound tree
Proof rw[gd_start_def] >> BasicProvers.every_case_tac >> simp[gd_remaining_def,gd_issue_bound]
QED
Theorem gd_step_decreases:
  gd_active (gd_step g s e) ==> gd_remaining (gd_step g s e) < gd_remaining s
Proof
  Cases_on `s` >> PairCases_on `e` >> rw[gd_step_def,gd_active_def,gd_remaining_def] >>
  gvs[gd_route_bound,LT_SUC_LE,MAX_LE]
QED
Theorem gd_replay_active_origin:
  gd_active (gd_replay g s es) ==> gd_active s
Proof Cases_on `s` >> simp[gd_active_def]
QED
Theorem gd_prefix_bound:
  !events s. gd_active (gd_replay g s events) ==>
    LENGTH events + gd_remaining (gd_replay g s events) <= gd_remaining s
Proof
  Induct >> simp[gd_replay_def] >> rpt strip_tac >>
  imp_res_tac gd_replay_active_origin >> imp_res_tac gd_step_decreases >>
  first_x_assum (qspec_then `gd_step g s h` mp_tac) >> simp[] >> decide_tac
QED
Theorem gd_source_prefix_bound:
  gd_active (gd_replay g (gd_start rows home tree) events) ==>
  LENGTH events + gd_remaining (gd_replay g (gd_start rows home tree) events) <= gd_event_bound tree
Proof metis_tac[gd_prefix_bound,gd_start_bound,LESS_EQ_TRANS]
QED

Theorem gd_start_admitted_when_active:
  gd_active (gd_start rows home tree) ==> gd_admitted (gd_start rows home tree)
Proof rw[gd_start_def] >> BasicProvers.every_case_tac >> gvs[gd_active_def,gd_issue_admitted]
QED
Theorem gd_step_residual:
  gd_admitted s /\ gd_active (gd_step g s e) ==> gd_admitted (gd_step g s e)
Proof
  Cases_on `s` >> PairCases_on `e` >> rw[gd_step_def,gd_active_def] >>
  gvs[gd_admitted_def] >>
  metis_tac[SIMP_RULE (srw_ss()) [gd_step_def,gd_admitted_def] gd_delivery_progress,
            gd_route_admitted]
QED
Theorem gd_replay_residual:
  !es s. gd_admitted s /\ gd_active (gd_replay g s es) ==> gd_admitted (gd_replay g s es)
Proof
  Induct >> simp[gd_replay_def] >>
  metis_tac[gd_step_residual,gd_replay_active_origin]
QED

Definition gd_site_def:
  gd_site (GDAsk c env i a old r) = c /\
  gd_site (GDRead c parent env a w y n) = c /\
  gd_site (GDDone c a w) = c /\ gd_site GDBad = 0 /\ gd_site GDRevoked = 0
End
Theorem gd_issue_site:
  c <= 1 ==> gd_site (gd_issue c env t) <= 1
Proof Cases_on `t` >> rw[gd_issue_def] >> BasicProvers.every_case_tac >> simp[gd_site_def]
QED
Theorem gd_route_site:
  c <= 1 ==> gd_site (gd_route c parent env t) <= 1
Proof Cases_on `t` >> rw[gd_route_def] >> BasicProvers.every_case_tac >>
  simp[gd_site_def,gd_issue_site]
QED
Theorem gd_start_site:
  gd_site (gd_start rows home tree) <= 1
Proof rw[gd_start_def] >> BasicProvers.every_case_tac >> gvs[gd_site_def,gd_issue_site]
QED
Theorem gd_step_site:
  gd_site s <= 1 ==> gd_site (gd_step g s e) <= 1
Proof
  Cases_on `s` >> PairCases_on `e` >> rw[gd_step_def,gd_site_def] >>
  gvs[gd_site_def,gd_route_site,gd_warrant_def]
QED
Theorem gd_replay_site:
  !es s. gd_site s <= 1 ==> gd_site (gd_replay g s es) <= 1
Proof Induct >> simp[gd_replay_def,gd_step_site]
QED

(* Exactly two sites, with two Bool warrants and one Unit warrant per site. *)
Definition gd_complete_grants_def:
  gd_complete_grants = [(0n,0n,0n);(0,0,1);(0,1,0);(1,0,0);(1,0,1);(1,1,0)]
End
Theorem gd_complete_grants_member:
  MEM (c,a,w) gd_complete_grants <=> c <= 1 /\ gd_warrant a w
Proof
  simp[gd_complete_grants_def,gd_warrant_def,DECIDE ``n <= 1 <=> n = 0 \/ n = 1``] >>
  map_every Cases_on [`c = 0`, `c = 1`, `a = 0`, `a = 1`] >> gvs[]
QED

(* The scheduler accepts the peer's reply policy. Installed reads have
   only one legal input, and completed/failed states produce no events. *)
Definition gd_answers_def:
  gd_answers choose <=>
    !c env i a old ways. gd_admitted (GDAsk c env i a old ways) ==>
      gd_warrant a (choose (GDAsk c env i a old ways))
End
Definition gd_next_def:
  gd_next choose (GDAsk c env i a w r) = SOME (0n,0n,choose (GDAsk c env i a w r)) /\
  gd_next choose (GDRead c parent env a w y n) = SOME (1,0,0) /\
  gd_next choose _ = NONE
End
Definition gd_schedule_def:
  gd_schedule choose g 0 s = [] /\
  gd_schedule choose g (SUC fuel) s =
    case gd_next choose s of NONE => [] | SOME e =>
      e :: gd_schedule choose g fuel (gd_step g s e)
End
Theorem gd_zero_answers:
  gd_answers (\s. 0n)
Proof rw[gd_answers_def,gd_admitted_def,gd_warrant_def] >> simp[]
QED
Theorem gd_admitted_active:
  gd_admitted s ==> gd_active s
Proof Cases_on `s` >> simp[gd_active_def,gd_admitted_def]
QED
Theorem gd_no_next:
  gd_admitted s /\ gd_next choose s = NONE ==> ?c a w. s = GDDone c a w
Proof Cases_on `s` >> simp[gd_next_def,gd_admitted_def]
QED
Theorem gd_chosen_admitted:
  gd_answers choose /\ EVERY (\r. MEM r g) gd_complete_grants /\
  gd_admitted s /\ gd_site s <= 1 /\ gd_next choose s = SOME e ==>
  gd_admitted (gd_step g s e)
Proof
  Cases_on `s` >> simp[gd_next_def,gd_site_def] >> rpt strip_tac >> gvs[]
  >- metis_tac[gd_delivery_progress,gd_answers_def] >>
  irule gd_installed_progress >> gvs[EVERY_MEM,gd_complete_grants_member,gd_admitted_def]
QED
Theorem gd_schedule_completes:
  !fuel s. gd_answers choose /\ EVERY (\r. MEM r g) gd_complete_grants /\
    gd_admitted s /\ gd_site s <= 1 /\ gd_remaining s <= fuel ==>
    ?c a w. gd_replay g s (gd_schedule choose g fuel s) = GDDone c a w
Proof
  Induct >- (Cases >> simp[gd_remaining_def,gd_admitted_def,gd_schedule_def,gd_replay_def]) >>
  rpt strip_tac >> Cases_on `gd_next choose s` >>
  simp[gd_schedule_def,gd_replay_def] >- metis_tac[gd_no_next] >>
  `gd_admitted (gd_step g s x)` by metis_tac[gd_chosen_admitted] >>
  `gd_remaining (gd_step g s x) < gd_remaining s`
    by metis_tac[gd_admitted_active,gd_step_decreases] >>
  first_x_assum irule >> simp[gd_step_site] >> decide_tac
QED
Theorem gd_scheduled_source_play:
  gd_start rows home tree = s /\ gd_active s /\ gd_answers choose /\
  EVERY (\r. MEM r g) gd_complete_grants ==>
  let events = gd_schedule choose g (gd_event_bound tree) s in
  ?env c a w. gf_scope rows [] = SOME env /\ gd_plays g T env env home tree events (c,a,w) /\
       gd_replay g s events = GDDone c a w /\ LENGTH events <= gd_event_bound tree
Proof
  simp[LET_THM] >> strip_tac >>
  `?c a w. gd_replay g s (gd_schedule choose g (gd_event_bound tree) s) = GDDone c a w`
    by metis_tac[gd_schedule_completes,gd_start_admitted_when_active,gd_start_bound,gd_start_site] >>
  gvs[] >> drule (iffLR gd_received_play_exact) >> strip_tac >>
  simp[] >>
  mp_tac (Q.INST [`events` |-> `gd_schedule choose g (gd_event_bound tree) (gd_start rows home tree)`]
    gd_source_prefix_bound) >> simp[gd_active_def,gd_remaining_def]
QED
