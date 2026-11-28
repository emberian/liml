Theory conversionScriptMap
Ancestors
  conversionSource openImage list option pair sum combin

(* A representation change may encode primitive instructions as well as their
   frames. Guards still select a phase and a numeric field, on either side. *)
Definition csm_program_def[simp]:
  csm_program g CSId = CSId /\
  csm_program g (CSDo ph a) = CSDo ph (g a) /\
  csm_program g (CSSeq p q) = CSSeq (csm_program g p) (csm_program g q) /\
  csm_program g (CSIf ph i v p q) =
    CSIf ph i v (csm_program g p) (csm_program g q)
End

Definition csm_program_ok_def[simp]:
  csm_program_ok ok CSId = T /\
  csm_program_ok ok (CSDo ph a) = ok a /\
  csm_program_ok ok (CSSeq p q) = (csm_program_ok ok p /\ csm_program_ok ok q) /\
  csm_program_ok ok (CSIf ph i v p q) = (csm_program_ok ok p /\ csm_program_ok ok q)
End

Definition csm_event_def[simp]:
  csm_event f g (ph,a,origin,next) = (ph,g a,f origin,f next)
End

Definition csm_state_def:
  csm_state f g s =
    <| cs_history := MAP f s.cs_history ; cs_path := MAP (csm_event f g) s.cs_path ;
       cs_fuel := s.cs_fuel |>
End

Definition csm_status_def[simp]:
  csm_status g CSOK = CSOK /\
  csm_status g (CSNoCut ph) = CSNoCut ph /\
  csm_status g (CSPaused ph a) = CSPaused ph (g a) /\
  csm_status g (CSRefused ph a e) = CSRefused ph (g a) e
End

Definition csm_result_def[simp]:
  csm_result f g (status,st) = (csm_status g status,csm_state f g st)
End

(* All archived values must support the representation change. Only the
   current cut carries the active database required by the receiver. *)
Definition csm_state_ok_def:
  csm_state_ok good ready st <=>
    EVERY good st.cs_history /\
    (case st.cs_history of [] => T | h::hs => ready h)
End

Definition csm_workers_def:
  csm_workers good ready ok f g read act read' act' <=>
    (!s i. good s ==> read' (f s) i = read s i) /\
    (!live origin a. good live /\ ready live /\ good origin /\ ok a ==>
      act' (f live) (f origin) (g a) = SUM_MAP I f (act live origin a) /\
      (!next. act live origin a = INR next ==> good next /\ ready next))
End

Triviality csm_fetch_map:
  !hs i. oi_fetch (MAP f hs) i = OPTION_MAP f (oi_fetch hs i)
Proof Induct >> simp[oi_fetch_def] >> Cases_on `i` >> simp[oi_fetch_def]
QED

Triviality csm_at:
  cs_at ph (MAP f hs) = OPTION_MAP f (cs_at ph hs)
Proof Cases_on `ph` >> simp[cs_at_def,csm_fetch_map]
QED

Triviality csm_valid_cut:
  EVERY good hs /\ cs_at ph hs = SOME x ==> good x
Proof Cases_on `ph` >> simp[cs_at_def,EVERY_MEM] >> metis_tac[oi_fetch_member]
QED

Theorem csm_guard:
  csm_workers good ready ok f g read act read' act' /\ csm_state_ok good ready st ==>
  cs_condition read' ph i v (csm_state f g st) = cs_condition read ph i v st
Proof
  rw[cs_condition_def,csm_state_def,csm_at] >>
  Cases_on `cs_at ph st.cs_history` >> simp[] >>
  gvs[csm_workers_def,csm_state_ok_def] >> metis_tac[csm_valid_cut]
QED

Theorem csm_step:
  csm_workers good ready ok f g read act read' act' /\
  csm_state_ok good ready st /\ ok a ==>
  cs_step act' ph (g a) (csm_state f g st) = csm_result f g (cs_step act ph a st) /\
  csm_state_ok good ready (SND (cs_step act ph a st))
Proof
  strip_tac >> simp[cs_step_def,csm_state_def,csm_at] >>
  Cases_on `cs_at ph st.cs_history` >> simp[csm_state_def] >>
  `good x` by (gvs[csm_state_ok_def] >> metis_tac[csm_valid_cut]) >>
  Cases_on `st.cs_history`
  >- (Cases_on `ph` >> gvs[cs_at_def,oi_fetch_def]) >>
  `good h /\ ready h /\ EVERY good t` by gvs[csm_state_ok_def] >>
  Cases_on `st.cs_fuel = 0` >> simp[csm_state_def] >>
  `act' (f h) (f x) (g a) = SUM_MAP I f (act h x a) /\
   (!next. act h x a = INR next ==> good next /\ ready next)`
    by (fs[csm_workers_def] >> first_x_assum (qspecl_then [`h`,`x`,`a`] mp_tac) >> simp[]) >>
  Cases_on `act h x a` >> simp[csm_state_def,csm_state_ok_def,cs_state_component_equality]
QED

Triviality csm_status_ok[simp]:
  (csm_status g x = CSOK) <=> x = CSOK
Proof Cases_on `x` >> simp[]
QED

Theorem csm_eval_invariant:
  csm_workers good ready ok f g read act read' act' ==>
  !p st. csm_program_ok ok p /\ csm_state_ok good ready st ==>
    cs_eval read' act' (csm_program g p) (csm_state f g st) =
      csm_result f g (cs_eval read act p st) /\
    csm_state_ok good ready (SND (cs_eval read act p st))
Proof
  strip_tac >> Induct
  >- simp[cs_eval_def]
  >- (simp[cs_eval_def] >> metis_tac[csm_step])
  >- (rpt gen_tac >> simp[cs_eval_def] >> strip_tac >>
      Cases_on `cs_eval read act p st` >>
      qpat_x_assum `!s. csm_program_ok ok p /\ _ ==> _` (qspec_then `st` mp_tac) >>
      simp[] >> strip_tac >> simp[cs_bind_def] >> rw[] >> simp[])
  >> rpt gen_tac >> simp[cs_eval_def] >> strip_tac >>
  `cs_condition read' c1 n0 n (csm_state f g st) = cs_condition read c1 n0 n st`
    by metis_tac[csm_guard] >> simp[] >>
  Cases_on `cs_condition read c1 n0 n st` >> simp[cs_branch_def] >>
  Cases_on `x` >> simp[]
QED

Theorem csm_eval:
  csm_workers good ready ok f g read act read' act' /\
  csm_program_ok ok p /\ csm_state_ok good ready st ==>
  cs_eval read' act' (csm_program g p) (csm_state f g st) =
    csm_result f g (cs_eval read act p st)
Proof metis_tac[csm_eval_invariant]
QED
