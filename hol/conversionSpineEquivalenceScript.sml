Theory conversionSpineEquivalence
Ancestors conversionSpineFusion conversionSpine requestTransport residentCalculus
          list option pair

(* The logical readout exposes the interpreted request key, current port,
   clock word, warrant and previous reply. An issued request additionally
   exposes its logical envelope and the exact offer that went to its vat. *)
Definition dse_origin_def:
  dse_origin vs start p =
    (rc_eval (rq_env vs) p.ds_key, rq_port start p.ds_clock,
     p.ds_clock, p.ds_warrant, p.ds_prior)
End

Definition dse_cut_def:
  dse_cut vs start (DSPAt p) = (dse_origin vs start p,NONE) /\
  dse_cut vs start (DSPSent p e offer) =
    (dse_origin vs start p,SOME (dsp_envelope e,offer))
End

(* An implementation interprets a public input at its own current cursor.
   The interpretation supplies this attempt's evidence and concrete operation.
   Failed and paused attempts keep exactly the cursor returned by dsp_step. *)
Definition dse_frame_step_def:
  dse_frame_step serve vs start read s i =
    dsp_step serve vs start (FST (read s i)) s (SND (read s i))
End

Definition dse_feed_def:
  dse_feed serve vs start read s i =
    (FST (dse_frame_step serve vs start read s i),
     SOME (SND (dse_frame_step serve vs start read s i)))
End

(* Compare any two code/cut interpretations, including edits that give a
   different concrete operand for the same logical input. Visible events
   include the full wire payload, envelope, wrong-phase/wrong-case reasons
   and the disconnection diagnostic carrying both replies. *)
Theorem dse_exact:
  csf_equivalent (dse_cut vs start) (dse_feed serve vs start read) s
                 (dse_cut vs' start') (dse_feed serve' vs' start' read') t <=>
  !pre x y. csf_reach (dse_feed serve vs start read) s pre = SOME x /\
            csf_reach (dse_feed serve' vs' start' read') t pre = SOME y ==>
    dse_cut vs start x = dse_cut vs' start' y /\
    !i. FST (dse_frame_step serve vs start read x i) =
        FST (dse_frame_step serve' vs' start' read' y i)
Proof
  simp[csf_exact,csf_local_def,csf_reached_def,dse_feed_def] >> metis_tac[]
QED

(* Checking an invariant avoids enumerating all histories. Necessity says
   every sound refactoring admits such a relation, including cyclic retry. *)
Theorem dse_bisimulation:
  csf_equivalent (dse_cut vs start) (dse_feed serve vs start read) s
                 (dse_cut vs' start') (dse_feed serve' vs' start' read') t <=>
  ?R. R s t /\ !x y. R x y ==> dse_cut vs start x = dse_cut vs' start' y /\
     !i. FST (dse_frame_step serve vs start read x i) =
         FST (dse_frame_step serve' vs' start' read' y i) /\
         R (SND (dse_frame_step serve vs start read x i))
           (SND (dse_frame_step serve' vs' start' read' y i))
Proof simp[csf_bisimulation,csf_bisim_def,csf_law_def,dse_feed_def]
QED

Theorem dse_pending_exact:
  dse_cut vs start (DSPSent p e offer) = dse_cut vs' start' (DSPSent p' e' offer') <=>
    dse_origin vs start p = dse_origin vs' start' p' /\
    dsp_envelope e = dsp_envelope e' /\ offer = offer'
Proof simp[dse_cut_def]
QED

Theorem dse_first_difference:
  csf_divergence (dse_cut vs start) (dse_feed serve vs start read) s
                 (dse_cut vs' start') (dse_feed serve' vs' start' read') t pre <=>
  ?x y. csf_reach (dse_feed serve vs start read) s pre = SOME x /\
        csf_reach (dse_feed serve' vs' start' read') t pre = SOME y /\
        (dse_cut vs start x <> dse_cut vs' start' y \/
         ?i. FST (dse_frame_step serve vs start read x i) <>
             FST (dse_frame_step serve' vs' start' read' y i))
Proof simp[csf_divergence_def,dse_feed_def]
QED
