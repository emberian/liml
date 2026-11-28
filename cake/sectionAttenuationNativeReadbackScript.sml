Theory sectionAttenuationNativeReadback
Ancestors sectionAttenuationService sectionViewService sectionAttenuationWireHandoff
          sectionAttenuationWire sectionAttenuationReply sectionAttenuationCompose
          sectionAttenuationAuthority sectionAttenuation sectionViewWire
          sectionDisclosureInterface ml_translator
Libs preamble

Triviality saqr_cut:
  saq_service (saw_packet methods rows rules) = saw_service (saw_packet methods rows rules)
Proof simp[saw_packet_def]
QED

Triviality saqr_read:
  saq_service (svw_packet rows q) = svw_service (svw_packet rows q)
Proof simp[saq_service_def,svq_service_def,svw_packet_def]
QED

Theorem saqr_malformed:
  AppReturns (LIST_TYPE NUM (3::ws)) saq_service_v (LIST_TYPE NUM [0]) <=>
  ~?methods parent rules. saw_methods methods /\ svw_wf parent /\
      3::ws = saw_packet methods parent rules
Proof simp[saq_execution,saw_malformed_exact]
QED

(* Classify both semantic refusal and issuance by the exact words read from
   the closure. A decoded trace retains the order and multiplicity of reads. *)
Theorem saqr_receipt:
  (?words. AppReturns (LIST_TYPE NUM (3::ws)) saq_service_v (LIST_TYPE NUM words) /\
           saw_decode_reply words = SOME (child,trace)) <=>
  ?methods parent rules. saw_methods methods /\ svw_wf parent /\
      3::ws = saw_packet methods parent rules /\
      sat_apply methods parent rules = child /\ sat_trace methods parent rules = trace
Proof simp[saq_execution,saw_reply_exact,saw_response_exact]
QED

Theorem saqr_readback:
  saw_methods methods /\ svw_wf parent /\
  AppReturns (LIST_TYPE NUM (saw_packet methods parent rules)) saq_service_v (LIST_TYPE NUM words) /\
  saw_decode_reply words = SOME (SOME child,trace) ==>
  (AppReturns (LIST_TYPE NUM (svw_packet child q)) saq_service_v (LIST_TYPE NUM out) <=>
   svw_answer (sd_read child q) = out)
Proof
  simp[saq_execution,saqr_cut,saqr_read] >> strip_tac >>
  metis_tac[sawh_read_child]
QED

(* Replaying precisely these installed queries suffices to reproduce the
   whole receipt, including a refused grant or repeated queries. *)
Theorem saqr_recheck:
  saw_methods methods /\ svw_wf parent /\
  AppReturns (LIST_TYPE NUM (saw_packet methods parent rules)) saq_service_v (LIST_TYPE NUM words) /\
  saw_decode_reply words = SOME (child,trace) ==>
  EVERY (sdi_installed methods) trace /\
  (!current. svw_wf current /\ EVERY (λq. sd_read parent q = sd_read current q) trace ==>
    AppReturns (LIST_TYPE NUM (saw_packet methods current rules)) saq_service_v (LIST_TYPE NUM words))
Proof
  simp[saq_execution,saqr_cut] >> strip_tac >>
  metis_tac[sawh_observations,saw_reply_exact]
QED

Theorem saqr_two_cuts:
  saw_methods m /\ svw_wf parent /\ saw_methods n /\
  AppReturns (LIST_TYPE NUM (saw_packet m parent rules1)) saq_service_v (LIST_TYPE NUM receipt1) /\
  saw_decode_reply receipt1 = SOME (SOME middle,t) /\
  AppReturns (LIST_TYPE NUM (saw_packet n middle rules2)) saq_service_v (LIST_TYPE NUM receipt2) /\
  saw_decode_reply receipt2 = SOME (SOME child,u) ==>
  let fused = sac_rules rules1 rules2 ; trace = sat_trace m parent fused in
    AppReturns (LIST_TYPE NUM (saw_packet m parent fused)) saq_service_v
      (LIST_TYPE NUM (saw_reply (SOME child) trace)) /\
    EVERY (sdi_installed m) t /\ EVERY (sdi_installed n) u /\ EVERY (sdi_installed m) trace /\
    (!q. AppReturns (LIST_TYPE NUM (svw_packet child q)) saq_service_v
                   (LIST_TYPE NUM (svw_answer (sd_read child q))))
Proof
  simp[LET_THM,saq_execution,saqr_cut,saqr_read] >> strip_tac >> gvs[] >>
  drule_all sawh_two_cuts >> simp[LET_THM] >> strip_tac >> simp[] >>
  `svw_wf middle` by metis_tac[sawh_decode,SOME_11,PAIR_EQ,sat_apply_wf] >>
  metis_tac[sawh_read_child]
QED

(* Restricting the two follow-up reads to the same public query matters.
   Natural and Boolean answers share a wire representation across methods. *)
Theorem saqr_separator:
  saw_methods methods /\ svw_wf left /\ svw_wf right /\
  AppReturns (LIST_TYPE NUM (saw_packet methods left rules)) saq_service_v (LIST_TYPE NUM a) /\
  AppReturns (LIST_TYPE NUM (saw_packet methods right rules)) saq_service_v (LIST_TYPE NUM b) /\
  a <> b ==>
  ?child trace q x y.
    saw_decode_reply a = SOME (child,trace) /\ MEM q trace /\ sdi_installed methods q /\
    AppReturns (LIST_TYPE NUM (svw_packet left q)) saq_service_v (LIST_TYPE NUM x) /\
    AppReturns (LIST_TYPE NUM (svw_packet right q)) saq_service_v (LIST_TYPE NUM y) /\
    x <> y
Proof
  simp[saq_execution,saqr_cut,saqr_read] >> strip_tac >>
  gvs[] >> drule_all sawh_separator >> strip_tac >>
  metis_tac[sawh_decode,svw_execute,svw_answer_faithful]
QED
