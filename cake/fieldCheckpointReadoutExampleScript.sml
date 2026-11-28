Theory fieldCheckpointReadoutExample
Ancestors fieldCheckpointObserver fieldCheckpointMergeExample dependentCoordinateProgram
          dependentCoordinateAuthority residentChartWire coordinateReadoutService
          coordinateReadoutWords requestMoveExecution vatTranslation vatWire list

(* Candidate numbers name the two actual archived regrafts. Channel 7
   reports the clock in their new waiting packets. The sealed readout
   flight is a normal issued flight, distinct from either old checkpoint. *)
Definition fcm_input_def:
  fcm_input i = if i=0n then fcm_packet [] 5 41 else fcm_packet [F] 9 73
End

Definition fcm_channels_def:
  fcm_channels = fco_channels [0;1] (\i. fco_rows (fcm_input i)) [(7n,DCPField 2 5)]
End

Definition fcm_image_def:
  fcm_image = dc_image 36 [0;1] fcm_channels [] (fcm_flight [F;F])
End

Definition fcm_measurement_def:
  fcm_measurement = [(7n,4n)]
End

Definition fcm_evidence_def:
  fcm_evidence = dc_observation_facts fcm_image fcm_measurement
End

(* Move a program on the three checkpoint rows into the scope of the
   observer's continuation. Row 0 there holds the physical response. *)
Definition fcm_readout_def:
  fcm_readout p = fco_index 1 [0;1] (\i. dcp_eval p (fco_rows (fcm_input i)))
End

Theorem fcm_compiled_measurement:
  fco_roster [0;1] fcm_input = [0;1] /\
  fcm_channels = [(7,DCPLookup [(0,4);(1,4)] (DCPField 0 0))] /\
  fcm_readout (DCPField 2 5) = DCPLookup [(0,4);(1,4)] (DCPField 1 0) /\
  fcm_readout (DCPField 0 5) = DCPLookup [(0,1);(1,2)] (DCPField 1 0)
Proof EVAL_TAC
QED

Theorem fcm_worker_readout[local]:
  AppReturns (LIST_TYPE NUM (35::ws)) vat_wire_v (LIST_TYPE NUM out) <=> dck_wire ws = out
Proof simp[worker_returns_exact,vat_wire_def]
QED

(* Check the common destination clock and read out the historical clock
   inside precisely the same measured fiber. Both calls use one certificate
   for channel 7 at this image. Removing it reports that exact obligation. *)
Theorem fcm_observer_verdicts:
  AppReturns (LIST_TYPE NUM (35::dck_packet (fcm_readout (DCPField 2 5))
              fcm_measurement fcm_evidence fcm_image)) vat_wire_v
    (LIST_TYPE NUM [14;1;4]) /\
  AppReturns (LIST_TYPE NUM (35::dck_packet (fcm_readout (DCPField 0 5))
              fcm_measurement fcm_evidence fcm_image)) vat_wire_v
    (LIST_TYPE NUM [15;0;1;1;1;1;2]) /\
  AppReturns (LIST_TYPE NUM (35::dck_packet (fcm_readout (DCPField 2 5))
              fcm_measurement [] fcm_image)) vat_wire_v
    (LIST_TYPE NUM (df_facts_report fcm_evidence))
Proof
  simp[fcm_worker_readout,fcm_evidence_def,fcm_image_def,fcm_compiled_measurement] >> EVAL_TAC
QED

(* Now keep even the old run fixed. The extra fact belongs to the
   custodian's cut and changes which next reply succeeds. All three public
   history rows agree, so no program over those rows can distinguish them. *)
Theorem fcm_identical_history_different_evidence:
  fco_rows (fcm_packet [] 5 41) = fco_rows (fcm_packet [] 5 73) /\
  fco_reply (fcm_packet [] 5 41) 41 = 9::(fcm_receipt 4 ++ [1;4;8;41]) /\
  fco_reply (fcm_packet [] 5 73) 41 = df_facts_report [(4,8,41)]
Proof EVAL_TAC
QED

Theorem fcm_history_observer_limit:
  !p. dcp_eval p (fco_rows (fcm_packet [] 5 41)) =
      dcp_eval p (fco_rows (fcm_packet [] 5 73))
Proof simp[fcm_identical_history_different_evidence]
QED
