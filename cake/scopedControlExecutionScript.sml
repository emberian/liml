Theory scopedControlExecution
Ancestors scopedControlMenu scopedControlPolicy scopedControlRanking scopedObserverExecution
          scopedInteractionGateExecution scopedInteractionGate scopedReplyFamily
          scopedOperationProgram scopedOperationExecution list option pair

Theorem sce_controls_native:
  LENGTH row = 8 /\ EVERY (λr. LENGTH r = 8) journal ==>
  scr_commands soe_terms policy ed slots missing cat row journal =
  scr_commands so_terms policy ed slots missing cat row journal
Proof
  strip_tac >> simp[scr_commands_def] >>
  qsuff_tac `scp_candidates soe_terms policy ed slots missing cat row journal =
             scp_candidates so_terms policy ed slots missing cat row journal`
  >- simp[] >>
  irule scp_candidates_cong >> simp[soe_grade_native]
QED

Theorem sce_controls_at_reopened_wait:
  sf_gate old ed q row journal = SFWait slots oldHoles ==>
  scr_commands soe_terms policy ed slots (sf_holes now slots) cat row journal =
  scr_commands so_terms policy ed slots (sf_holes now slots) cat row journal
Proof metis_tac[scopedObserverOfferTheory.soo_wait,sce_controls_native]
QED

Theorem sce_authored_controls:
  sf_gate old ed q row journal = SFWait slots oldHoles /\ ALL_DISTINCT (MAP FST catalog) ==>
  scr_commands soe_terms scp_paid_policy ed slots (sf_holes now slots) catalog row journal =
    SOME (if sf_holes now slots = [] then [SIGResume] else []) /\
  scr_commands soe_terms (scp_named_policy name) ed slots (sf_holes now slots) catalog row journal =
    SOME (if ?j target. j < LENGTH catalog /\ EL j catalog = (name,target) /\ sf_extends ed target
          then [SIGAdopt name] else [])
Proof
  strip_tac >> drule_then (fn th => rewrite_tac[th]) sce_controls_at_reopened_wait >>
  simp[scr_paid_resume,scr_named_adoption]
QED

Theorem sce_chosen_subject:
  scr_commands eval policy ed slots missing cat row journal = SOME controls /\
  MEM ch controls ==>
  ?i e. MEM (i,ch,e) (scm_menu ed (SFWait slots missing) cat) /\
        sig_select ed (SFWait slots missing) cat ch = SOME e
Proof
  simp[scr_commands_def,OPTION_MAP_EQ_SOME] >> strip_tac >> gvs[MEM_MAP] >>
  metis_tac[scr_emits_exact]
QED

(* A resident can select the label; the port checks the exact fresh object,
   current ground, routing grant and owner's action-specific vote on arrival. *)
Theorem sce_receiver_grant:
  scr_commands soe_terms policy ed slots missing cat row journal = SOME controls /\
  MEM ch controls ==>
  ?e. sig_select ed (SFWait slots missing) cat ch = SOME e /\
  (sige_reserve bound incoming grant prior cursor published
      (SIGOffer branch payload ed (SFWait slots missing) cat) fresh fs ed q row journal allow ch = SOME e <=>
   bound = SOME incoming /\ grant /\ (case prior of NONE => T | SOME n => n < cursor) /\
   published = SIGOffer branch payload ed (SFWait slots missing) cat /\ fresh = SOME published /\
   sig_live (sf_gate fs ed q row journal) e /\ allow ch e)
Proof
  strip_tac >> drule_all sce_chosen_subject >> strip_tac >> qexists_tac `e` >>
  simp[sige_reserve_exact] >> metis_tac[scm_dispatch_exact]
QED
