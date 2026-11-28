Theory residentChartService
Ancestors residentChartWire dependentCoordinate dependentCoordinateAuthority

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
