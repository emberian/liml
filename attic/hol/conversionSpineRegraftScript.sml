Theory conversionSpineRegraft
Ancestors
  conversionSpineReplay conversionSpine dependentFrame dependentFrameWarrant
  dependentFrameRunLaws requestTransport residentCalculus residentChecker list pair

(* The archive names the command at each cut. The receiver selects the
   installed edit and evidence database independently at every position. *)
Definition dsa_frame_step_def:
  dsa_frame_step vs start facts edit n s command =
    dsp_step df_run vs start (facts n) s (edit n command)
End

Theorem dsa_frame_next:
  dsa_run (dsa_frame_step vs start facts edit) n s pre = (pre,t,NONE) ==>
  (dsa_run (dsa_frame_step vs start facts edit) n s (pre ++ [(cmd,want)]) =
    (pre ++ [(cmd,want)],u,NONE) <=>
   dsp_step df_run vs start (facts (n + LENGTH pre)) t (edit (n + LENGTH pre) cmd) =
     (want,u))
Proof
  strip_tac >> simp[Once dsa_run_append,dsa_run_def,dsa_frame_step_def] >>
  Cases_on `dsp_step df_run vs start (facts (n + LENGTH pre)) t (edit (n + LENGTH pre) cmd)` >>
  rw[] >> gvs[]
QED

(* An already-sent warrant is a re-entry point. A delivered reply has to
   authenticate the saved offer, its selected case and the old reply if
   this is a later leg of the same conversion. *)
Theorem dsa_frame_receive:
  j = n + LENGTH pre /\ edit j cmd = DSPReturn e a /\
  dsa_run (dsa_frame_step vs start facts edit) n s pre =
    (pre,DSPSent p saved offer,NONE) ==>
  (dsa_run (dsa_frame_step vs start facts edit) n s (pre ++ [(cmd,obs)]) =
    (pre ++ [(cmd,obs)],DSPAt u,NONE) <=>
   ?row. dsp_envelope saved = dsp_envelope e /\ dsp_row e = SOME row /\
     dsp_call df_run vs start (facts j) 3 saved.ds_count (saved.ds_witness ++ offer) p e a =
       df_value vs start p.ds_clock e.ds_post p.ds_key p.ds_warrant a row /\
     dsp_link p (dsp_marks e row) a /\ u = dsp_arrive p e row a /\
     obs = dsp_wire e (df_value vs start p.ds_clock e.ds_post p.ds_key p.ds_warrant a row))
Proof
  rw[] >> drule dsa_frame_next >>
  disch_then (qspecl_then [`obs`,`DSPAt u`,`cmd`] mp_tac) >> simp[dsp_returned]
QED

(* The receiver can ground the particular callback's returned value in its
   edition's dependent telescope and present fact database. The recorded
   source and destination tickets occur under their respective namespaces. *)
Theorem dsa_frame_typed_return:
  j = n + LENGTH pre /\ edit j cmd = DSPReturn e a /\
  (e.ds_mode = 1 \/ e.ds_mode = 2) /\
  obs = dsp_wire e [1;key;src;dst;c;w0;w1;a0;a1;v] /\
  dsa_run (dsa_frame_step vs start facts edit) n s pre =
    (pre,DSPSent p saved offer,NONE) /\
  dsa_run (dsa_frame_step vs start facts edit) n s (pre ++ [(cmd,obs)]) =
    (pre ++ [(cmd,obs)],DSPAt u,NONE) ==>
  rc_sem_env (rc_admits (facts j)) (rq_context p.ds_key vs)
    (rq_env (a0::w0::c::src::vs)) /\
  rc_sem_type (rc_admits (facts j)) (rq_env (a0::w0::c::src::vs)) e.ds_type v /\
  rc_sem_env (rc_admits (facts j)) (rq_context e.ds_target vs)
    (rq_env (a1::w1::c::dst::vs)) /\
  MEM (src,key,w0) (facts j) /\ MEM (2+src,key,a0) (facts j) /\
  MEM (dst,key,w1) (facts j) /\ MEM (2+dst,key,a1) (facts j)
Proof
  strip_tac >>
  `?row. dsp_call df_run vs start (facts j) 3 saved.ds_count (saved.ds_witness ++ offer) p e a =
     df_value vs start p.ds_clock e.ds_post p.ds_key p.ds_warrant a row /\
     obs = dsp_wire e (df_value vs start p.ds_clock e.ds_post p.ds_key p.ds_warrant a row)`
    by metis_tac[dsa_frame_receive] >>
  gvs[dsp_wire_def,dsp_call_def] >>
  FIRST (map (fn mode => first_assum (assume_tac o MATCH_MP
    (SIMP_RULE (srw_ss()) [] (Q.INST [`ph` |-> `3`, `mode` |-> mode]
      df_run_selected_typed)))) [`1`,`2`]) >> gvs[]
QED

(* Inspecting the exact historical report and trying the new future are
   distinct operations. A changed reply at j stops strict replay at j.
   Replacing that single receipt takes the very same command at the same
   reconstructed cursor and captures the receiver's actual next state. *)
Theorem dsa_frame_fork_at_change:
  j = n + LENGTH pre /\ want <> got /\
  dsa_run (dsa_frame_step vs start facts edit) n s pre = (pre,t,NONE) /\
  dsp_step df_run vs start (facts j) t (edit j cmd) = (got,u) ==>
  dsa_run (dsa_frame_step vs start facts edit) n s (pre ++ (cmd,want)::rest) =
    (pre,t,SOME (j,cmd,want,got)) /\
  dsa_run (dsa_frame_step vs start facts edit) n s (pre ++ [(cmd,got)]) =
    (pre ++ [(cmd,got)],u,NONE)
Proof
  strip_tac >> conj_tac
  >- gvs[dsa_failure,dsa_success,dsa_frame_step_def] >>
  drule dsa_frame_next >> disch_then (qspecl_then [`got`,`u`,`cmd`] mp_tac) >>
  gvs[]
QED
