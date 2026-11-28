Theory holeForecastWireCompatibility
Ancestors holeForecastCompatibility framedFuture fieldRegraftFlight holeFutureWire
  holeFutureWords holeFutureCertificate holeFutureUniform dependentFrameDemand
  replyProtocolWords holeDonation residentCalculus list arithmetic

(* Reconstruct the old positive service from its branch checker. A proof
   that worked at any past cut retains its entire historical wire behavior
   at every receiving cut, including refusal and ordered outstanding debts. *)
Definition hfc_old_verdict_def:
  hfc_old_verdict n G vs p slots now cert =
    if hfc_enter n G vs p slots now /\
       hfc_old_check n G (MAP RLit vs) p slots now cert
    then 1 :: hfw_descriptor (hd_residue now (hfc_view G vs p slots (TAKE n cert)))
    else [0]
End

Theorem hfc_old_service_words:
  hfc_old_check n G (MAP RLit vs) p slots base cert ==>
  hfw_serve 1 n G vs p slots now cert = hfc_old_verdict n G vs p slots now cert
Proof
  strip_tac >> `n <= LENGTH cert` by fs[hfc_old_check_def] >>
  simp[hfc_old_verdict_def,hfw_serve_def,NOT_LESS_EQUAL] >>
  rw[] >> gvs[] >> metis_tac[hfc_old_check_recut]
QED

Theorem hfc_old_wire_words:
  hfc_old_check n G (MAP RLit vs) p slots base cert ==>
  hfw_wire (hfw_packet now (hfw_archive 1 n G vs p slots cert)) =
  hfc_old_verdict n G vs p slots now cert
Proof simp[hfw_packet_decodes] >> metis_tac[hfc_old_service_words]
QED

(* The same packet-level guarantee after the live machine restores the
   captured environment from this particular issued flight and input prefix.
   Loss of flight authority still reports its own ordered missing facts. *)
Theorem hfc_old_framed_words:
  frg_issued flight /\ frg_flight flight a = SOME (G,env,origin,r,need) /\
  hfc_old_check n G (MAP RLit env) p (MAP RLit past ++ slots) base cert ==>
  ff_wire (hfw_packet now (ff_archive 1 n slots cert (rp_archive a past p flight))) =
    if ~NULL (df_missing now need) then 10 :: df_facts_report (df_missing now need) else
      case frg_path env p past of SOME (T,support) =>
        hfc_old_verdict n G env p (MAP RLit past ++ slots) now cert
      | _ => [0]
Proof
  strip_tac >> simp[ff_packet_decodes,ff_serve_def,LET_THM] >>
  `hfw_serve 1 n G env p (MAP RLit past ++ slots) now cert =
   hfc_old_verdict n G env p (MAP RLit past ++ slots) now cert`
   by metis_tac[hfc_old_service_words] >> simp[]
QED
