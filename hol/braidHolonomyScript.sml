Theory braidHolonomy
Ancestors
  higherTransport higherCoherence holonomyInterpretation transportHolonomy
  vatProgram liveVat portView list

(* The two schedules of three pairwise exchanges can agree on the path
   of values while disagreeing on which port's evidence was adjusted.
   These equations calculate both composite components at any input. *)
Theorem braid_component_left:
  phase (interpret_turn (hbraid_left a b c ab ac bc)) x =
    (phase (interpret_turn ab) x <>
      (phase (interpret_turn ac) (port_walk (linear_word b) x) <> phase (interpret_turn bc) x))
Proof
  simp[hbraid_left_def,interpret_turn_def,phase_def,bounds_def]
QED

Theorem braid_component_right:
  phase (interpret_turn (hbraid_right a b c ab ac bc)) x =
    (phase (interpret_turn bc) (port_walk (linear_word a) x) <>
      (phase (interpret_turn ac) x <> phase (interpret_turn ab) (port_walk (linear_word c) x)))
Proof
  simp[hbraid_right_def,interpret_turn_def,phase_def,bounds_def]
QED

Definition exchange_unit_def:
  exchange_unit a = HV (HRUnit a) (HSym (HLUnit a))
End

Definition annotated_idle_pair_def:
  annotated_idle_pair = HH (HBase (Mark Lhs)) (HRefl (HId ()))
End

(* [a] swaps ports. The attendants at b and c leave physical positions
   fixed, but their chosen exchange can reverse a local orientation.
   All three pairwise interchanges type-check. *)
Theorem three_invertible_exchanges:
  let a = HEdge T and i = HId () in
   hderives point point left_term right_term turn_ok (exchange_unit a) (HSeq a i) (HSeq i a) /\
   hderives point point left_term right_term turn_ok annotated_idle_pair (HSeq i i) (HSeq i i) /\
   hderives point point left_term right_term turn_ok (HSym annotated_idle_pair)
                                                     (HSeq i i) (HSeq i i)
Proof
  EVAL_TAC
QED

Definition concrete_left_def:
  concrete_left =
    hbraid_left (HEdge T) (HId ()) (HId ()) (exchange_unit (HEdge T))
      (exchange_unit (HEdge T)) annotated_idle_pair
End
Definition concrete_right_def:
  concrete_right =
    hbraid_right (HEdge T) (HId ()) (HId ()) (exchange_unit (HEdge T))
      (exchange_unit (HEdge T)) annotated_idle_pair
End

Theorem braid_obstruction:
  hcell_ok point point left_term right_term turn_ok concrete_left /\
  hcell_ok point point left_term right_term turn_ok concrete_right /\
  source_face F concrete_left = source_face F concrete_right /\
  source_face T concrete_left = source_face T concrete_right /\
  run_program (compile_turn (interpret_turn concrete_left) Lhs) (Old Lhs) [] =
    SOME (Old Rhs) /\
  run_program (compile_turn (interpret_turn concrete_right) Lhs) (Old Lhs) [] =
    SOME (Old Lhs)
Proof
  EVAL_TAC
QED

(* A sufficient cube law in this model: every exchange is insensitive to
   moving its input port by the remaining operation. A cube whose faces
   are pure structural rewrites satisfies this condition automatically. *)
Theorem invariant_components_fill_the_cube:
  (!x. phase (interpret_turn ab) (port_walk (linear_word c) x) = phase (interpret_turn ab) x) /\
  (!x. phase (interpret_turn ac) (port_walk (linear_word b) x) = phase (interpret_turn ac) x) /\
  (!x. phase (interpret_turn bc) (port_walk (linear_word a) x) = phase (interpret_turn bc) x) ==>
  !x. phase (interpret_turn (hbraid_left a b c ab ac bc)) x =
      phase (interpret_turn (hbraid_right a b c ab ac bc)) x
Proof
  simp[braid_component_left,braid_component_right] >> metis_tac[]
QED

val _ = List.app (fn (name,th) => if null (hyp th) then () else raise Fail name)
                 (DB.thms "braidHolonomy");
