Theory observationPilotExecution
Ancestors scopedOperationExecution scopedOperationProgram observationLift
          scopedObservationMethods scopedObservationTable scopedObservationImage
          residentExpr residentSource numpair list option pair

(* The two lexical calls of examples/observed_query.py's move-route.
   The input pair occupies cells 0/1; each returned option contributes its
   presence and payload cells. The query runner supplies plain replies. *)
Definition som_option_def:
  som_option = SOPair SOBool SONat
End
Definition som_take_route_def:
  som_take_route = SOReturn som_option (SOExpr 0 [SOCell 4; SOCell 5])
End
Definition som_on_cell_def:
  som_on_cell routeMethod =
    SOBranch (SOExpr 0 [SOCell 2])
      (SOPerform routeMethod SONat som_option (SOExpr 0 [SOCell 3]) som_take_route)
      (SOReturn som_option (SOExpr 0 [SOLit 0; SOLit 0]))
End
Definition som_pilot_def:
  som_pilot liftMethod routeMethod =
    SOPerform liftMethod (SOPair SONat SONat) som_option
      (SOExpr 0 [SOCell 0; SOCell 1]) (som_on_cell routeMethod)
End

val pilot_rewrites = [soe_program_exact,so_run_def,som_pilot_def,som_on_cell_def,
  som_take_route_def,som_option_def,so_run_with_def,so_read_def,so_terms_def,so_env_def,
  so_cell_def,so_lower_def,interpret_def,so_one_def,so_take_def,so_value_def,so_leaves_def,
  so_capture_def,so_bind_expression_def,read_field_def,safe_index_def];

Theorem som_pilot_open:
  so_run_with soe_terms [i;k] [] [] (som_pilot liftMethod routeMethod) =
    SORequest liftMethod (SOPair SONat SONat) som_option (npair i k) [i;k] [] (som_on_cell routeMethod)
Proof simp pilot_rewrites
QED

Theorem som_pilot_demands_route:
  so_run_with soe_terms [i;k] [] [(npair 1 j,[])] (som_pilot liftMethod routeMethod) =
    SORequest routeMethod SONat som_option j [i;k;1;j] [] som_take_route
Proof simp pilot_rewrites
QED

Theorem som_pilot_no_route:
  so_run_with soe_terms [i;k] [] [(npair 0 0,[])] (som_pilot liftMethod routeMethod) =
    SOValue som_option (npair 0 0)
Proof simp pilot_rewrites
QED

Theorem som_pilot_arrives:
  so_run_with soe_terms [i;k] [] [(npair 1 j,[]); (npair 1 x,[])] (som_pilot liftMethod routeMethod) =
    SOValue som_option (npair 1 x)
Proof simp pilot_rewrites
QED

(* Two admitted method answers followed by the pilot's native evaluation.
   A reached zero is an inhabited option. The two runs' actual candidates
   can differ, but they have a common witnessed reading. *)
Theorem som_pilot_selected:
  soi_compare f xs g ys = SOME (l,r,a,b) /\
  som_value l r a b SomLift (SomChoice i k) = SOME (T,j) ==>
  som_value l r a b (SomList SomAfterAlternative) (SomIndex j) = SOME (T,EL j ys) /\
  (?v. f i (EL i xs) = SOME v /\ g j (EL j ys) = SOME v) /\
  so_run_with soe_terms [i;k] [] [(npair 1 j,[]); (npair 1 (EL j ys),[])] (som_pilot liftMethod routeMethod) =
    SOValue som_option (npair 1 (EL j ys))
Proof
  strip_tac >> drule_all (DISCH_ALL (CONJUNCT1 (UNDISCH som_verified_choices))) >>
  simp[som_pilot_arrives]
QED
