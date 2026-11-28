Theory openImageViewport
Ancestors
  openImageEditor imageEditorSearch imageEditor openImage requestTransport

(* Two entries of one archived program take the same two measurements
   in opposite orders. The source joins them at a single constant return.
   A live editor can install a third query and subsequently authorize its
   answer. The plain outcome of each isolated intervention agrees. *)
Definition ov_old_def:
  ov_old = [OIAsk 10 [] 3; OIAsk 20 [] 4; OIStop 7 0 0;
            OIAsk 20 [] 2; OIAsk 10 [] 2]
End

Definition ov_edit_def:
  ov_edit = [OIAsk 10 [] 3; OIAsk 20 [] 4; OIAsk 30 [] 5;
             OIAsk 20 [] 2; OIAsk 10 [] 2; OIStop 0 0 1]
End

Definition ov_left_def:
  ov_left = [(10n,5n,F);(20,5,T)]
End

Definition ov_right_def:
  ov_right = REVERSE ov_left
End

Definition ov_acts_def:
  ov_acts = [(SOME ov_edit,ov_left,[],1n);
             (NONE,ov_left ++ [(30,5,F)],[],1)]
End

Theorem ov_one_move_agrees:
  oie_compare ov_acts 1 FST 0 1 (oie_begin ov_old ov_left)
    (oie_begin ov_old ov_right) = NONE
Proof EVAL_TAC
QED

Theorem ov_edit_then_fill:
  oie_compare ov_acts 2 FST 0 1 (oie_begin ov_old ov_left)
    (oie_begin ov_old ov_right) = SOME ov_acts
Proof EVAL_TAC
QED

Theorem ov_observable_clock:
  ie_view (oie_move 0) (oie_frame FST) (oie_begin ov_old ov_left) ov_acts =
    SOME (SOME (OIValue 5 10)) /\
  ie_view (oie_move 1) (oie_frame FST) (oie_begin ov_old ov_right) ov_acts =
    SOME (SOME (OIValue 5 9))
Proof EVAL_TAC
QED
