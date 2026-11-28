Theory sectionAttenuationWireHandoff
Ancestors sectionAttenuationWire sectionAttenuationReply sectionAttenuationAuthority
          sectionAttenuationCompose sectionAttenuation sectionViewWire
          sectionDisclosureInterface list option pair arithmetic

(* The result decoder, rather than an ambient assertion about the child,
   identifies both the published row table and exactly the queries to recheck. *)
Theorem sawh_decode:
  saw_methods methods /\ svw_wf parent ==>
  saw_decode_reply (saw_service (saw_packet methods parent rules)) =
    SOME (sat_apply methods parent rules,sat_trace methods parent rules)
Proof simp[saw_execute,saw_reply_exact]
QED

Theorem sawh_observations:
  saw_methods methods /\ svw_wf parent /\
  saw_decode_reply (saw_service (saw_packet methods parent rules)) = SOME (child,trace) ==>
  EVERY (sdi_installed methods) trace /\
  (!current. svw_wf current /\ EVERY (λq. sd_read parent q = sd_read current q) trace ==>
     saw_service (saw_packet methods current rules) = saw_reply child trace)
Proof
  strip_tac >>
  `child = sat_apply methods parent rules /\ trace = sat_trace methods parent rules`
    by metis_tac[sawh_decode,SOME_11,PAIR_EQ] >>
  gvs[sat_trace_installed] >> metis_tac[saw_recheck,saw_execute]
QED

Theorem sawh_read_child:
  saw_methods methods /\ svw_wf parent /\
  saw_decode_reply (saw_service (saw_packet methods parent rules)) = SOME (SOME child,trace) ==>
  svw_service (svw_packet child query) = svw_answer (sd_read child query)
Proof metis_tac[sawh_decode,SOME_11,PAIR_EQ,sat_apply_wf,svw_execute]
QED

(* The two-stage trace is in two different namespaces. A fused receiver
   releases the same grandchild and audits the queries of its own policy.
   Succeeding through a fused policy alone need not validate either staged
   issuance (a later filter can discard a formerly unauthorised demand). *)
Theorem sawh_two_cuts:
  saw_methods m /\ svw_wf parent /\ saw_methods n /\
  saw_decode_reply (saw_service (saw_packet m parent first)) = SOME (SOME middle,t) /\
  saw_decode_reply (saw_service (saw_packet n middle second)) = SOME (SOME child,u) ==>
  let fused = sac_rules first second in
    saw_service (saw_packet m parent fused) = saw_reply (SOME child) (sat_trace m parent fused) /\
    EVERY (sdi_installed m) t /\ EVERY (sdi_installed n) u /\
    EVERY (sdi_installed m) (sat_trace m parent fused)
Proof
  strip_tac >>
  `sat_apply m parent first = SOME middle /\ t = sat_trace m parent first`
      by metis_tac[sawh_decode,SOME_11,PAIR_EQ] >>
  `svw_wf middle` by metis_tac[sat_apply_wf] >>
  `sat_apply n middle second = SOME child /\ u = sat_trace n middle second`
      by metis_tac[sawh_decode,SOME_11,PAIR_EQ] >>
  simp[LET_THM,saw_execute,sat_trace_installed] >> metis_tac[sac_apply_fusion]
QED

Theorem sawh_separator:
  saw_methods methods /\ svw_wf left /\ svw_wf right /\
  saw_service (saw_packet methods left rules) <> saw_service (saw_packet methods right rules) ==>
  ?q. MEM q (sat_trace methods left rules) /\ sdi_installed methods q /\
      sd_read left q <> sd_read right q
Proof strip_tac >> irule saa_parent_separator >> metis_tac[saw_execute]
QED
