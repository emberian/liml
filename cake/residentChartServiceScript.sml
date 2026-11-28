Theory residentChartService
Ancestors residentChartWire residentChartCallWords dependentCoordinate dependentCoordinateAuthority
          dependentFrame dependentFrameService dependentFrameWords dependentFlightWords
          dependentFlightWire list pair

Definition dc_wire_def:
  dc_wire ws = dc_wire_with dc_serve ws
End

(* A current observation names this namespace, program, history and exact
   issued bytes together. Changing any field changes the evidence key. *)
Theorem dc_observation_key_binds_source:
  dc_image_key (dc_image scope domain channels history archive) =
  dc_image_key (dc_image scope' domain' channels' history' archive') <=>
  (scope,domain,channels,history,archive) =
  (scope',domain',channels',history',archive')
Proof simp[dc_image_key_injective,dc_image_unique]
QED

Theorem dc_seal_exact:
  m <= 2 /\ LENGTH wit = n + 6 ==>
  let archive = df_frame n wit m sel old fresh ds ss vs s pre post l r w 0 B in
  (dc_wire (dc_seal_packet fs scope domain channels history archive) = 11::sealed <=>
   sealed = dc_image scope domain channels history archive /\ channels <> [] /\
   ALL_DISTINCT domain /\ ALL_DISTINCT (MAP FST channels) /\
   df_prepare 3 n wit m sel old fresh ds ss vs s pre post l r w B = [1] /\
   df_run 2 n (TAKE n wit) m sel old fresh ds ss fs vs s pre post l r w 0 B = 7::DROP n wit)
Proof
  simp[LET_THM,dc_wire_def,SIMP_RULE (srw_ss()) [LET_THM] dc_wire_seal,dc_serve_def,NULL_EQ] >>
  rw[] >> BasicProvers.every_case_tac >> gvs[] >> metis_tac[]
QED

(* The same cut can actually issue the archived flight through the 29
   service. Its entire receipt equals the original suffix of this seal. *)
Theorem dc_seal_reissues_frame:
  m <= 2 /\ LENGTH wit = n + 6 /\
  dc_wire (dc_seal_packet fs scope domain channels history
    (df_frame n wit m sel old fresh ds ss vs s pre post l r w 0 B)) = 11::sealed ==>
  df_flight_with df_serve (df_issue_packet fs
    (df_frame n (TAKE n wit) m sel old fresh ds ss vs s pre post l r w 0 B)) =
    7::df_frame n wit m sel old fresh ds ss vs s pre post l r w 0 B
Proof
  strip_tac >>
  `df_run 2 n (TAKE n wit) m sel old fresh ds ss fs vs s pre post l r w 0 B = 7::DROP n wit`
    by metis_tac[SIMP_RULE (srw_ss()) [LET_THM] dc_seal_exact] >>
  simp[df_flight_issue_packet] >> drule df_service_issue >> simp[TAKE_DROP]
QED
