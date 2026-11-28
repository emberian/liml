Theory holonomyExecution
Ancestors
  vatWire braidHolonomy holonomyInterpretation transportHolonomy higherTransport
  vatProgram vatTurns liveVat list option

(* Elaborate under the checked HOL model, then run the ordinary command 5
   image worker on a port holding the chosen initial orientation. Three
   separators close the program and the two empty history fields. *)
Definition cell_packet_def:
  cell_packet c x oport =
    if hcell_ok point point left_term right_term turn_ok c then
      5 :: 0 :: addr_code (Old oport) :: (compile_turn (interpret_turn c) x ++ [9;9;9])
    else []
End

Theorem native_cell_action:
  vat_wire (cell_packet c x oport) =
    if hcell_ok point point left_term right_term turn_ok c then
      [1;addr_code (Old (observe_cell (interpret_turn c) x oport))]
    else [2]
Proof
  Cases_on `hcell_ok point point left_term right_term turn_ok c` >>
  Cases_on `phase (interpret_turn c) x` >> Cases_on `oport` >>
  fs[cell_packet_def,compile_turn_def,flip_ops_def,observe_cell_def,port_step_def] >>
  EVAL_TAC
QED

Theorem braid_distinguishing_native_packets:
  cell_packet concrete_left Lhs Lhs = [5;0;0;0;3;9;9;9] /\
  cell_packet concrete_right Lhs Lhs = [5;0;0;0;9;9;9] /\
  vat_wire (cell_packet concrete_left Lhs Lhs) = [1;1] /\
  vat_wire (cell_packet concrete_right Lhs Lhs) = [1;0]
Proof
  EVAL_TAC
QED

val _ = List.app (fn (name,th) => if null (hyp th) then () else raise Fail name)
                 (DB.thms "holonomyExecution");
