Theory presentationWire
Ancestors
  vatWire calculusWire residentChecker residentConvertedReduction
  residentConvertedTyping residentReduction presentationAdmission list pred_set

(* These are the packets in the translated vat worker, with no protocol
   change. For an admitted request all syntax/arity checks already hold.
   The manifest captures exactly which later fact lists admit it again. *)
Theorem pw_conversion_type:
  cv_supported_type (rc_admits facts) A <=>
  set (pa_tyfacts A) SUBSET set facts
Proof
  Cases_on `A` >> simp[pa_supported_list]
QED
Theorem pw_conversion_context:
  !G. EVERY (cv_supported_type (rc_admits facts)) G <=>
       set (pa_ctxfacts G) SUBSET set facts
Proof
  Induct >> simp[pw_conversion_type]
QED

Theorem pw_converted_check:
  cv_decide old G t A ==>
  vat_wire (19::rc_check_packet fresh G t A) =
  rc_answer (set (pa_manifest G t A) SUBSET set fresh)
Proof
  simp[wire_contextual_conversion] >> strip_tac >> AP_TERM_TAC >>
  simp[pa_manifest_def] >>
  metis_tac[cv_cut_recheck,pw_conversion_type,pw_conversion_context,pa_supported_list]
QED

Theorem pw_run_current_cut:
  vat_wire (20::rc_inst_packet old D G args t A B) = [1;v] ==>
  vat_wire (20::rc_inst_packet fresh D G args t A B) =
    if set (pa_manifest G t A ++ pa_ctxfacts D ++ FLAT (MAP rc_facts args)) SUBSET set fresh
    then [1;v] else [0]
Proof
  REWRITE_TAC[wire_contextual_run] >> MATCH_ACCEPT_TAC pa_run_transfer
QED

val _ = List.app (fn (n,th) => if null (hyp th) then () else raise Fail n)
                 (DB.thms "presentationWire");
