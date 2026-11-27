Theory holonomyInterpretation
Ancestors
  higherTransport transportHolonomy vatProgram portView liveVat list pair

(* A model of the general hcell syntax. Reversing an hpath reverses the
   entire instruction word; each port generator is its own inverse. *)
Definition linear_word_def:
  linear_word (HId a) = [] /\ linear_word (HEdge b) = [b:bool] /\
  linear_word (HInv p) = REVERSE (linear_word p) /\
  linear_word (HSeq p q) = linear_word p ++ linear_word q
End

Definition point_def:
  point (b:bool) = ()
End

Definition word_path_def:
  word_path [] = HId () /\
  word_path (b::bs) = HSeq (HEdge b) (word_path bs)
End

Definition left_term_def:
  left_term s = word_path (FST (bounds s))
End

Definition right_term_def:
  right_term s = word_path (SND (bounds s))
End

Theorem linear_word_path[simp]:
  !p. linear_word (word_path p) = p
Proof
  Induct >> simp[word_path_def,linear_word_def]
QED

Theorem odd_append:
  !p q. odd_swaps (p ++ q) = (odd_swaps p <> odd_swaps q)
Proof
  Induct >> simp[odd_swaps_def] >> metis_tac[]
QED

Theorem odd_reverse[simp]:
  !p. odd_swaps (REVERSE p) = odd_swaps p
Proof
  Induct >> simp[REVERSE_DEF,odd_append,odd_swaps_def] >> metis_tac[]
QED

Theorem unit_path_endpoint:
  !p. hpath_ok point point p /\ (hdom point point p = ()) /\ (hcod point point p = ())
Proof
  Induct >> simp[hpath_ok_def]
QED

Theorem port_path_action:
  !p b x. hact port_step port_step b p x = port_walk (linear_word p) x
Proof
  Induct >> rw[hact_def,linear_word_def,walk_parity,odd_swaps_def,odd_append,
               port_step_def] >> gvs[] >> metis_tac[flip_back]
QED

Definition source_face_def:
  source_face b c = hface point point left_term right_term b c
End

Definition interpret_turn_def:
  interpret_turn (HBase s) = s /\
  interpret_turn (HRefl p) = Hold (linear_word p) /\
  interpret_turn (HSym a) = Undo (interpret_turn a) /\
  interpret_turn (HV a b) = Paste (interpret_turn a) (interpret_turn b) /\
  interpret_turn (HH a b) = Along (interpret_turn a) (interpret_turn b) /\
  interpret_turn (HAssoc p q r) = Hold (linear_word p ++ linear_word q ++ linear_word r) /\
  interpret_turn (HLUnit p) = Hold (linear_word p) /\
  interpret_turn (HRUnit p) = Hold (linear_word p) /\
  interpret_turn (HCancel p) =
    normal_turn (linear_word p ++ REVERSE (linear_word p)) [] F F
End

Theorem cancel_word_phase:
  proves_turn (normal_turn (w ++ REVERSE w) [] F F) (w ++ REVERSE w) [] /\
  (!x. ~phase (normal_turn (w ++ REVERSE w) [] F F) x)
Proof
  `odd_swaps (w ++ REVERSE w) = odd_swaps []` by simp[odd_append,odd_swaps_def] >>
  drule normal_turn_certifies >> disch_then (qspecl_then [`F`,`F`] strip_assume_tac) >>
  simp[] >> Cases >> simp[]
QED

Theorem interpret_turn_typed:
  !c. hcell_ok point point left_term right_term turn_ok c ==>
     proves_turn (interpret_turn c) (linear_word (source_face F c)) (linear_word (source_face T c))
Proof
  Induct >>
  rw[hcell_ok_def,interpret_turn_def,source_face_def,hface_def,linear_word_def,
     left_term_def,right_term_def,proves_turn_def,turn_ok_def,bounds_def,
     APPEND_ASSOC,cancel_word_phase |> SIMP_RULE std_ss [proves_turn_def]] >>
  gvs[proves_turn_def,source_face_def]
QED

Theorem interpret_turn_agrees_on_values:
  hcell_ok point point left_term right_term turn_ok c ==>
    hact port_step port_step F (source_face F c) x = hact port_step port_step F (source_face T c) x
Proof
  strip_tac >> drule interpret_turn_typed >>
  simp[port_path_action,proves_turn_def] >> metis_tac[turn_sound,FST,SND]
QED

Theorem proof_coordinates_are_executable:
  run_program (compile_turn (interpret_turn c) x) (Old orientation) trail =
    SOME (Old (observe_cell (interpret_turn c) x orientation)) /\
  program_valid (compile_turn (interpret_turn c) x)
Proof
  simp[compile_turn_correct]
QED

Theorem hcell_horizontal_vertical_pasting:
  hcell_ok point point left_term right_term turn_ok (HV a b) /\
  hcell_ok point point left_term right_term turn_ok (HV c d) ==>
  same_turn (interpret_turn (HH (HV a b) (HV c d))) (interpret_turn (HV (HH a c) (HH b d)))
Proof
  simp[hcell_ok_def,interpret_turn_def] >>
  rpt strip_tac >> irule turn_interchange >>
  metis_tac[interpret_turn_typed,source_face_def]
QED

Theorem typed_higher_loop_moves_evidence:
  hcell_ok point point left_term right_term turn_ok (HBase (Mark Lhs)) /\
  hcell_ok point point left_term right_term turn_ok (HBase (Hold [])) /\
  source_face F (HBase (Mark Lhs)) = source_face F (HBase (Hold [])) /\
  source_face T (HBase (Mark Lhs)) = source_face T (HBase (Hold [])) /\
  run_program (compile_turn (interpret_turn (HBase (Mark Lhs))) Lhs) (Old Lhs) [] =
    SOME (Old Rhs) /\
  run_program (compile_turn (interpret_turn (HBase (Hold []))) Lhs) (Old Lhs) [] =
    SOME (Old Lhs)
Proof
  EVAL_TAC
QED

val _ = List.app (fn (name,th) => if null (hyp th) then () else raise Fail name)
                 (DB.thms "holonomyInterpretation");
