Theory observationPrivateProbe
Ancestors observationPrivateController observationPrivateMenu observationJointDialogue
          observationJointController continuationShortestProbe list rich_list pair option arithmetic

(* Fixed probe scripts carry no private state. Each machine advances its
   own state with its actual reply, or stops at the first missing name. *)
Definition opp_trace_def:
  opp_trace m x [] = ([],m.opc_finish x) /\
  opp_trace m x (q::qs) =
    if MEM q (m.opc_menu x) then
      ojd_cons (q,m.opc_read x q) (opp_trace m (m.opc_next x q (m.opc_read x q)) qs)
    else ([],m.opc_finish x)
End
Theorem opp_play:
  !qs h. ojd_play (opm_script qs) (m.opc_menu o ojs_pc m.opc_next entry)
                                  (m.opc_read o ojs_pc m.opc_next entry)
                                  (m.opc_finish o ojs_pc m.opc_next entry) h =
         opp_trace m (ojs_pc m.opc_next entry h) qs
Proof
  Induct >> simp[opm_script_def,ojd_play_def,opp_trace_def,combinTheory.o_DEF] >>
  fs[opm_script_def,combinTheory.o_DEF] >> rw[] >> simp[ojs_snoc]
QED
Theorem opp_all_scripts:
  MEM (x,y) states /\ opc_roster states l r ==>
  (opc_check states l r (x,y) <=> !qs. opp_trace l x qs = opp_trace r y qs)
Proof
  strip_tac >> asm_simp_tac bool_ss [opc_all_callers] >> eq_tac
  >- (strip_tac >> gen_tac >> first_x_assum (qspec_then `opm_script qs` mp_tac) >>
      simp[opp_play,ojs_pc_def]) >>
  rpt strip_tac >> CCONTR_TAC >> drule opm_no_adaptive_shortcut >>
  simp[opp_play,ojs_pc_def]
QED

Definition opp_names_def:
  opp_names states l r = FLAT (MAP (λ(x,y). l.opc_menu x ++ r.opc_menu y) states)
End
Triviality opp_member:
  MEM (x,y) states /\ (MEM q (l.opc_menu x) \/ MEM q (r.opc_menu y)) ==> MEM q (opp_names states l r)
Proof simp[opp_names_def,MEM_FLAT,MEM_MAP,EXISTS_PROD,PULL_EXISTS] >> metis_tac[]
QED
Definition opp_trim_def:
  opp_trim names [] = [] /\
  opp_trim names (q::qs) = if MEM q names then q :: opp_trim names qs else []
End
Triviality opp_trim_shape:
  !qs. EVERY (λq. MEM q names) (opp_trim names qs) /\ LENGTH (opp_trim names qs) <= LENGTH qs
Proof Induct >> simp[opp_trim_def] >> rw[] >> simp[]
QED

(* At a common reachable prefix, probing outside the finite vocabulary
   stops both machines. Any earlier discrepancy already appears in the
   retained prefix. *)
Theorem opp_trim_equiv:
  opc_roster states l r ==>
  !qs x y. MEM (x,y) states ==>
    (opp_trace l x (opp_trim (opp_names states l r) qs) =
     opp_trace r y (opp_trim (opp_names states l r) qs) <=>
     opp_trace l x qs = opp_trace r y qs)
Proof
  strip_tac >> Induct >- simp[opp_trim_def] >>
  rpt gen_tac >> strip_tac >>
  Cases_on `MEM h (opp_names states l r)`
  >- (simp[opp_trim_def,opp_trace_def] >>
      Cases_on `MEM h (l.opc_menu x)` >> Cases_on `MEM h (r.opc_menu y)` >> simp[] >>
      Cases_on `l.opc_read x h = r.opc_read y h` >> simp[] >>
      `MEM (opc_step l r (x,y) h) states` by
        (fs[opc_roster_def] >> qpat_x_assum `!p q. MEM p states /\ MEM q _ ==> MEM _ states` (qspecl_then [`(x,y)`,`h`] mp_tac) >>
         simp[opc_shared_def,MEM_FILTER]) >>
      fs[opc_step_def,opp_trim_def] >> metis_tac[]) >>
  `~MEM h (l.opc_menu x) /\ ~MEM h (r.opc_menu y)` by metis_tac[opp_member] >>
  simp[opp_trim_def,opp_trace_def]
QED

(* Saturation decides whether searching can succeed. The existing
   breadth-by-length search then returns a shortest separating script. *)
Definition opp_probe_def:
  opp_probe states l r x y =
    if opc_check states l r (x,y) then NONE
    else csp_choose (opp_names states l r) (λqs. opp_trace l x qs <> opp_trace r y qs)
End
Theorem opp_shortest:
  MEM (x,y) states /\ opc_roster states l r /\ ~opc_check states l r (x,y) ==>
  ?qs. opp_probe states l r x y = SOME qs /\ EVERY (λq. MEM q (opp_names states l r)) qs /\
       opp_trace l x qs <> opp_trace r y qs /\
       !short. LENGTH short < LENGTH qs ==> opp_trace l x short = opp_trace r y short
Proof
  strip_tac >>
  `?w. opp_trace l x w <> opp_trace r y w` by metis_tac[opp_all_scripts] >>
  `?w. EVERY (λq. MEM q (opp_names states l r)) w /\ opp_trace l x w <> opp_trace r y w` by
    (qexists_tac `opp_trim (opp_names states l r) w` >> simp[opp_trim_shape,opp_trim_equiv]) >>
  qspecl_then [`opp_names states l r`,`λw. opp_trace l x w <> opp_trace r y w`]
    mp_tac (Q.GENL [`a`,`d`] csp_choose_shortest) >> BETA_TAC >>
  impl_tac >- metis_tac[] >> strip_tac >>
  qexists_tac `p` >> simp[opp_probe_def] >> rpt strip_tac >>
  qpat_x_assum `!q. _` (qspec_then `opp_trim (opp_names states l r) short` mp_tac) >>
  `LENGTH (opp_trim (opp_names states l r) short) < LENGTH p`
    by metis_tac[opp_trim_shape,LESS_EQ_LESS_TRANS] >>
  simp[opp_trim_shape,opp_trim_equiv]
QED
Theorem opp_none:
  MEM (x,y) states /\ opc_roster states l r ==>
  (opp_probe states l r x y = NONE <=> opc_check states l r (x,y))
Proof
  strip_tac >> Cases_on `opc_check states l r (x,y)` >> simp[opp_probe_def] >>
  metis_tac[opp_shortest,opp_probe_def,NOT_SOME_NONE]
QED

Theorem opp_adaptive_minimum:
  MEM (x,y) states /\ opc_roster states l r /\ opp_probe states l r x y = SOME qs ==>
  opp_trace l x qs <> opp_trace r y qs /\
  !asks. LENGTH asks < LENGTH qs ==>
    ojd_play asks (l.opc_menu o ojs_pc l.opc_next x) (l.opc_read o ojs_pc l.opc_next x)
                  (l.opc_finish o ojs_pc l.opc_next x) [] =
    ojd_play asks (r.opc_menu o ojs_pc r.opc_next y) (r.opc_read o ojs_pc r.opc_next y)
                  (r.opc_finish o ojs_pc r.opc_next y) []
Proof
  strip_tac >>
  `~opc_check states l r (x,y)` by (strip_tac >> fs[opp_probe_def]) >>
  drule_all opp_shortest >> strip_tac >> gvs[] >>
  rpt strip_tac >> CCONTR_TAC >> drule opm_no_adaptive_shortcut >>
  simp[opp_play,ojs_pc_def] >> metis_tac[LESS_EQ_LESS_TRANS]
QED
