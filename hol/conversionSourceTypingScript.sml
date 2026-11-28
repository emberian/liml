Theory conversionSourceTyping
Ancestors
  conversionSourcePhase conversionSourceAdmission conversionSourceFrame
  conversionSourceFrameErasure conversionSource openImage
  list option pair sum

(* A context records one typestate per archived cut. A primitive has
   several possible successor types because a worker report can itself
   be a terminal value. Check the continuation in every successor
   context. Historical selections keep using the original context. *)
Definition cty_check_def:
  cty_check ctx CSStop = T /\
  cty_check ctx (CSNext ph op body) =
    (case cs_at ph ctx of NONE => F | SOME c =>
       case ctp_next c op of NONE => F | SOME next =>
         EVERY (λd. cty_check (d::ctx) body) next) /\
  cty_check ctx (CSCase ph k v yes no) =
    (case cs_at ph ctx of NONE => F | SOME c =>
       case ctp_tag c k v of
         NONE => cty_check ctx yes /\ cty_check ctx no
       | SOME b => if b then cty_check ctx yes else cty_check ctx no)
End

Definition cty_source_def:
  cty_source ctx p = cty_check ctx (cs_compile p)
End

(* The worker may use a new fact cut on every call. Its contract gives
   the actual successor's type or one of the admitted object-level
   refusals. The source phase obligation is independent of that table. *)
Definition cty_model_def:
  cty_model act bad good <=>
    !origin c op ds live. ctp_matches c origin /\ ctp_next c op = SOME ds ==>
      good live origin op /\
      (case act live origin op of INL err => ~bad err
       | INR f => ?d. MEM d ds /\ ctp_matches d f)
End

Definition cty_out_def:
  cty_out bad CSOK = T /\ cty_out bad (CSPaused ph op) = T /\
  cty_out bad (CSNoCut ph) = F /\ cty_out bad (CSRefused ph op err) = ~bad err
End

(* A run carries the phase obligation at each reached call, even one
   that pauses or refuses and never commits an event to the clock path. *)
Definition cty_walk_def:
  cty_walk act bad good CSStop st = T /\
  cty_walk act bad good (CSNext ph op body) st =
    (case cs_at ph st.cs_history of NONE => F | SOME origin =>
      good (HD st.cs_history) origin op /\
      case cs_step act ph op st of (status,next) =>
        cty_out bad status /\ (status = CSOK ==> cty_walk act bad good body next)) /\
  cty_walk act bad good (CSCase ph k v yes no) st =
    (case cs_condition sdf_read ph k v st of
       NONE => F | SOME b => if b then cty_walk act bad good yes st
                                 else cty_walk act bad good no st)
End

Theorem cty_read:
  !ctx hist k c. LIST_REL ctp_matches ctx hist /\ oi_fetch ctx k = SOME c ==>
    ?f. oi_fetch hist k = SOME f /\ ctp_matches c f
Proof
  Induct >> simp[oi_fetch_def] >> Cases_on `hist` >> simp[] >>
  Cases_on `k` >> simp[oi_fetch_def] >> metis_tac[]
QED

Theorem cty_at:
  LIST_REL ctp_matches ctx hist /\ cs_at ph ctx = SOME c ==>
  ?f. cs_at ph hist = SOME f /\ ctp_matches c f
Proof
  Cases_on `ph` >> simp[cs_at_def] >> metis_tac[cty_read]
QED

Theorem cty_step:
  cty_model act bad good /\ cs_at ph st.cs_history = SOME origin /\
  ctp_matches c origin /\ ctp_next c op = SOME ds ==>
  good (HD st.cs_history) origin op /\ cty_out bad (FST (cs_step act ph op st)) /\
  (FST (cs_step act ph op st) = CSOK ==>
    ?d f. MEM d ds /\ ctp_matches d f /\ (SND (cs_step act ph op st)).cs_history = f::st.cs_history)
Proof
  rewrite_tac[cty_model_def] >> strip_tac >>
  first_x_assum (qspecl_then [`origin`,`c`,`op`,`ds`,`HD st.cs_history`] mp_tac) >>
  simp[cs_step_def] >> Cases_on `act (HD st.cs_history) origin op` >>
  Cases_on `st.cs_fuel = 0` >> simp[cty_out_def]
QED

Theorem cty_sound:
  !p ctx st. cty_model act bad good /\ LIST_REL ctp_matches ctx st.cs_history /\
    cty_check ctx p ==> cty_walk act bad good p st
Proof
  Induct >> simp[cty_check_def,cty_walk_def] >-
    (rpt gen_tac >> Cases_on `cs_at c0 ctx` >> simp[] >>
     Cases_on `ctp_next x a` >> simp[EVERY_MEM] >> strip_tac >>
     drule_all cty_at >> strip_tac >> simp[] >>
     drule_all cty_step >> Cases_on `cs_step act c0 a st` >> simp[] >>
     strip_tac >> simp[] >> strip_tac >> gvs[] >>
     first_x_assum irule >> metis_tac[LIST_REL_def]) >>
  rpt gen_tac >> Cases_on `cs_at c1 ctx` >> simp[] >> strip_tac >>
  drule_all cty_at >> strip_tac >> simp[cs_condition_def] >>
  Cases_on `ctp_tag x n0 n` >> gvs[] >> imp_res_tac ctp_tags >>
  BasicProvers.every_case_tac >> gvs[] >> metis_tac[]
QED

Theorem cty_walk_result:
  !p st. cty_walk act bad good p st ==> cty_out bad (FST (cs_exec sdf_read act p st))
Proof
  Induct >> simp[cty_walk_def,cs_exec_def,cty_out_def] >>
  rpt gen_tac >> BasicProvers.every_case_tac >> gvs[cs_bind_def,cs_branch_def] >>
  BasicProvers.every_case_tac >> gvs[cty_out_def]
QED

(* The authority used for this call can be picked independently of all
   earlier calls, the selected origin, its archived authority and the
   abstract typing derivation. *)
Definition cty_live_def:
  cty_live db live origin op = sdf_act (live with sdf_facts := db live origin op) origin op
End

Definition cty_retry_def:
  cty_retry db live origin op = sdf_retry_act (live with sdf_facts := db live origin op) origin op
End

Definition cty_legal_def:
  cty_legal (live:sdf_frame) origin op <=>
    !fs. sdf_act (live with sdf_facts := fs) origin op <> INL SDFWrongPhase
End

Theorem cty_legal:
  ctp_matches c origin /\ ctp_next c op = SOME ds ==> cty_legal live origin op
Proof
  strip_tac >> simp[cty_legal_def] >> metis_tac[ctp_act,sum_distinct]
QED

Theorem cty_report_model:
  cty_model (cty_live db) (K T) cty_legal
Proof
  rw[cty_model_def] >> drule_all cty_legal >> simp[] >>
  drule_all ctp_act >> disch_then (qspec_then `live with sdf_facts := db live origin op` mp_tac) >>
  strip_tac >> simp[cty_live_def] >> metis_tac[]
QED

Theorem cty_retry_model:
  cty_model (cty_retry db) (K F) cty_legal
Proof
  rw[cty_model_def] >> drule_all cty_legal >> simp[] >>
  Cases_on `cty_retry db live origin op` >> simp[] >>
  fs[cty_retry_def] >> metis_tac[ctp_retry]
QED

Theorem cty_dynamic_report:
  cty_source ctx p /\ LIST_REL ctp_matches ctx st.cs_history ==>
  cty_walk (cty_live db) (K T) cty_legal (cs_compile p) st /\
  (FST (cs_eval sdf_read (cty_live db) p st) = CSOK \/
   ?ph op. FST (cs_eval sdf_read (cty_live db) p st) = CSPaused ph op)
Proof
  rw[cty_source_def] >>
  `cty_walk (cty_live db) (K T) cty_legal (cs_compile p) st`
    by metis_tac[cty_sound,cty_report_model] >>
  simp[] >> drule cty_walk_result >> simp[cs_compile_exact] >>
  Cases_on `FST (cs_eval sdf_read (cty_live db) p st)` >> simp[cty_out_def]
QED

Theorem cty_dynamic_retry:
  cty_source ctx p /\ LIST_REL ctp_matches ctx st.cs_history ==>
  cty_walk (cty_retry db) (K F) cty_legal (cs_compile p) st
Proof
  simp[cty_source_def] >> metis_tac[cty_sound,cty_retry_model]
QED

Theorem cty_report_no_wrong_phase:
  cty_source ctx p /\ LIST_REL ctp_matches ctx st.cs_history ==>
  FST (cs_eval sdf_read sdf_act p st) <> CSRefused ph op SDFWrongPhase
Proof
  strip_tac >>
  drule_all (Q.INST [`db` |-> `λlive origin op. live.sdf_facts`] cty_dynamic_report) >>
  `cty_live (λlive origin op. live.sdf_facts) = sdf_act`
    by simp[cty_live_def,sdf_act_def,FUN_EQ_THM] >>
  simp[] >> metis_tac[cs_status_distinct]
QED

(* In this source the donor cut, rather than the current one, must be
   captured. The report can be terminal; only tag 7 enters the return arm. *)
Theorem cty_clock_program:
  cty_source [here;CTPCaptured] (sdf_clock_program g clock yes no)
Proof
  simp[cty_source_def,cs_compile_def,sdf_clock_program_def,cs_lower_def,cty_check_def,
       cs_at_def,oi_fetch_def,ctp_next_def,ctp_tag_def]
QED

Theorem cty_unguarded_return_rejected:
  ~cty_source [here;CTPCaptured]
    (CSSeq (CSDo (CSPast 0) (SDFIssue g)) (CSDo CSNow (SDFReturn reply)))
Proof
  simp[cty_source_def,cs_compile_def,cs_lower_def,cty_check_def,cs_at_def,oi_fetch_def,ctp_next_def]
QED

(* Admission computes the abstract history from an imported image. *)
Definition cty_admit_def:
  cty_admit hist p =
    case ctp_context hist of NONE => F | SOME ctx => cty_source ctx p
End

Theorem cty_admit_typed:
  cty_admit hist p ==> ?ctx. LIST_REL ctp_matches ctx hist /\ cty_source ctx p
Proof
  Cases_on `ctp_context hist` >> simp[cty_admit_def] >> metis_tac[ctp_context_sound]
QED

Theorem cty_admit_report:
  cty_admit st.cs_history p ==>
  cty_walk (cty_live db) (K T) cty_legal (cs_compile p) st /\
  (FST (cs_eval sdf_read (cty_live db) p st) = CSOK \/
   ?ph op. FST (cs_eval sdf_read (cty_live db) p st) = CSPaused ph op)
Proof metis_tac[cty_admit_typed,cty_dynamic_report]
QED

Theorem cty_admit_retry:
  cty_admit st.cs_history p ==>
  cty_walk (cty_retry db) (K F) cty_legal (cs_compile p) st
Proof metis_tac[cty_admit_typed,cty_dynamic_retry]
QED

Theorem cty_admit_native:
  cty_admit st.cs_history p ==>
  cty_walk sdf_retry_act (K F) cty_legal (cs_compile p) st
Proof
  strip_tac >>
  drule (Q.INST [`db` |-> `λlive origin op. live.sdf_facts`] cty_admit_retry) >>
  `cty_retry (λlive origin op. live.sdf_facts) = sdf_retry_act`
    by simp[cty_retry_def,sdf_retry_act_def,sdf_act_def,FUN_EQ_THM] >> simp[]
QED
