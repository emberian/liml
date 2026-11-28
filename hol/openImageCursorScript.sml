Theory openImageCursor
Ancestors
  openImage list

(* Keep the inherited journal and prepend each fresh answer to a separate
   list. Stopping without a new answer returns the inherited list itself. *)
Definition oi_history_def:
  oi_history base [] = base /\
  oi_history base (x::xs) = base ++ REV xs [x]
End

Theorem oi_history_chronological:
  oi_history base xs = base ++ REVERSE xs
Proof Cases_on `xs` >> simp[oi_history_def,REV_REVERSE_LEM]
QED

(* Asking for the next reply depends only on the current instruction and
   the available facts. A terminal instruction can use the complete journal
   when calculating its return value or the value of an authorized write. *)
Triviality oi_move_history:
  oi_step code facts grants pc t = OIMove u q a b <=>
  oi_step code facts grants pc [] = OIMove u q a b
Proof
  simp[oi_step_def] >> Cases_on `oi_fetch code pc` >> simp[] >>
  Cases_on `x` >> BasicProvers.every_case_tac >> simp[]
QED

Definition oi_finish_def:
  oi_finish code facts grants pc t =
    case oi_step code facts grants pc t of
      OIAt out => (out,t)
    | OIMove u q a b => (OIYield pc,t)
End

Definition oi_drive_rev_def:
  oi_drive_rev code facts grants 0 pc base fresh =
    oi_finish code facts grants pc (oi_history base fresh) /\
  oi_drive_rev code facts grants (SUC n) pc base fresh =
    case oi_step code facts grants pc [] of
      OIAt out => oi_finish code facts grants pc (oi_history base fresh)
    | OIMove u q a b => oi_drive_rev code facts grants n u base ((q,a,b)::fresh)
End

Definition oi_drive_fast_def:
  oi_drive_fast code facts grants fuel pc tape =
    oi_drive_rev code facts grants fuel pc tape []
End

Theorem oi_drive_rev_correct:
  !n pc base fresh. oi_drive_rev code facts grants n pc base fresh =
    oi_drive code facts grants n pc (oi_history base fresh)
Proof
  Induct >- simp[oi_drive_rev_def,oi_drive_def,oi_finish_def] >>
  rpt gen_tac >> simp[oi_drive_rev_def,oi_drive_def] >>
  Cases_on `oi_step code facts grants pc []` >> simp[]
  >- (Cases_on `oi_step code facts grants pc (oi_history base fresh)` >> simp[oi_finish_def] >>
      metis_tac[oi_move_history,oi_turn_distinct]) >>
  `oi_step code facts grants pc (oi_history base fresh) = OIMove n' n0 n1 b`
    by metis_tac[oi_move_history] >> simp[oi_history_chronological]
QED

Theorem oi_drive_fast_eq:
  oi_drive code facts grants fuel pc tape = oi_drive_fast code facts grants fuel pc tape
Proof simp[oi_drive_fast_def,oi_drive_rev_correct,oi_history_def]
QED
