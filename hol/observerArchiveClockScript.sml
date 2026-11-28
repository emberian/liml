Theory observerArchiveClock
Ancestors observerRefoliationArchive observerRefoliation observerRepair residentSource
          list option arithmetic pred_set

(* Admit a real catalog fiber first; a resident field expression must be
   defined at every selected event. A bad clock and a bad field both park
   the computation before it can claim an image. *)
Definition oac_read_def:
  oac_read group ranks edges rows reader =
    OPTION_BIND (view_members T 0 group ranks edges rows)
      (OPT_MMAP (λrow. interpret [row] reader))
End

Definition oac_rows_def:
  oac_rows = [[11n;9;2;5;0;3;3]; [12;9;2;5;7;7;0]; [13;9;2;5;13;0;11]]
End

Theorem oac_checked_readings:
  oac_read 9 [(11,0);(12,0);(13,1)] [(11,13)] oac_rows (Field 0 5) = SOME [3;7] /\
  oac_read 9 [(11,0);(12,1);(13,0)] [(11,12)] oac_rows (Field 0 6) = SOME [3;11] /\
  oac_read 9 [(11,1);(12,0);(13,0)] [(12,11)] oac_rows (Field 0 4) = SOME [7;13] /\
  oac_read 9 [(11,1);(12,0);(13,0)] [(12,11)] oac_rows (Field 0 7) = NONE
Proof EVAL_TAC
QED

(* The same catalog supplied all three cuts. Eleven is a genuine payment
   for the intermediate rendering. Seven was already checked at the old
   clock and disappears in the middle, then re-enters via a new program. *)
Theorem oac_requests:
  let first = set [3n;7]; middle = set [3n;11]; last = set [7n;13] in
    ora_adjacent first [middle;last] = [{11};{7;13}] /\
    ora_held first [middle;last] = [{11};{13}] /\
    oro_new first last = {13} /\ first INTER last = {7} /\
    ~(ora_contiguous first first [middle;last])
Proof simp[LET_THM,ora_adjacent_def,ora_held_def,oro_new_def,ora_contiguous_def,
           EXTENSION,SUBSET_DEF] >> decide_tac
QED
