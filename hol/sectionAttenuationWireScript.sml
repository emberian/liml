Theory sectionAttenuationWire
Ancestors sectionAttenuation sectionAttenuationWireCodec sectionAttenuationReply
          sectionViewWire interactionResidentParts list option pair arithmetic

(* A malformed wire request has no grant semantics. A well-formed program
   may be refused after consulting its parent's public roster. That response
   still contains the exact queries which justified the refusal. *)
Definition saw_methods_def:
  saw_methods methods <=> ALL_DISTINCT methods /\ EVERY (λn:num. n < 5) methods
End
Definition saw_decode_def:
  saw_decode (3::ws) =
    (case saw_get_body ws of
       SOME ((methods,rows,rules),[]) =>
         if saw_methods methods /\ svw_wf rows then SOME (methods,rows,rules) else NONE
     | _ => NONE) /\
  saw_decode _ = NONE
End
Definition saw_packet_def:
  saw_packet methods rows rules = 3n::saw_put_body (methods,rows,rules)
End
Definition saw_service_def:
  saw_service ws = case saw_decode ws of
    NONE => [0n]
  | SOME (methods,rows,rules) => saw_reply (sat_apply methods rows rules) (sat_trace methods rows rules)
End

Theorem saw_decode_exact:
  saw_decode ws = SOME (methods,rows,rules) <=>
    saw_methods methods /\ svw_wf rows /\ ws = saw_packet methods rows rules
Proof
  Cases_on `ws` >> simp[saw_decode_def,saw_packet_def] >>
  Cases_on `h = 3` >> gvs[saw_decode_def,saw_packet_def,AllCaseEqs(),EXISTS_PROD,
                            REWRITE_RULE [ird_exact_def] saw_body_exact] >> metis_tac[]
QED

Theorem saw_execute:
  saw_methods methods /\ svw_wf rows ==>
  saw_service (saw_packet methods rows rules) =
    saw_reply (sat_apply methods rows rules) (sat_trace methods rows rules)
Proof
  strip_tac >>
  `saw_decode (saw_packet methods rows rules) = SOME (methods,rows,rules)` by simp[saw_decode_exact] >>
  simp[saw_service_def]
QED

Theorem saw_malformed_exact:
  saw_service ws = [0] <=>
    ~?methods rows rules. saw_methods methods /\ svw_wf rows /\ ws = saw_packet methods rows rules
Proof
  pure_rewrite_tac[GSYM saw_decode_exact] >>
  Cases_on `saw_decode ws` >> simp[saw_service_def] >>
  PairCases_on `x` >> simp[saw_reply_not_refusal]
QED

(* Applies to successful output and to a semantic refusal. A receiver can
   recover the exact ordered trace, including duplicate queries. *)
Theorem saw_response_exact:
  saw_service ws = saw_reply child trace <=>
    ?methods rows rules. saw_methods methods /\ svw_wf rows /\ ws = saw_packet methods rows rules /\
      sat_apply methods rows rules = child /\ sat_trace methods rows rules = trace
Proof
  Cases_on `saw_decode ws`
  >- (simp[saw_service_def] >> metis_tac[saw_reply_not_refusal,saw_decode_exact,NOT_NONE_SOME]) >>
  PairCases_on `x` >> simp[saw_service_def,saw_reply_injective] >>
  metis_tac[saw_decode_exact,SOME_11,PAIR_EQ]
QED

(* The trace is a sufficient certificate of which parent questions must be
   revalidated even when the original child's program was refused. *)
Theorem saw_recheck:
  saw_methods methods /\ svw_wf old /\ svw_wf current /\
  EVERY (λq. sd_read old q = sd_read current q) (sat_trace methods old rules) ==>
  saw_service (saw_packet methods old rules) = saw_service (saw_packet methods current rules)
Proof strip_tac >> simp[saw_execute] >> metis_tac[sat_replay]
QED
