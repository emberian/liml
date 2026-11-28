Theory generativeFrameRosterReadback
Ancestors generativeFrameRosterWire interactionResidentParts list pair

Definition gfr_get_note_def:
  gfr_get_note = ird_pair (ird_pair ird_word (ird_pair ird_word ird_word))
                          (ird_pair ird_word ird_word)
End

Theorem gfr_note_codec:
  ird_exact gfr_get_note gfr_put_note
Proof
  `gfr_put_note = iwr_pair (iwr_pair iwr_word (iwr_pair iwr_word iwr_word))
                            (iwr_pair iwr_word iwr_word)`
   by simp[FUN_EQ_THM,FORALL_PROD,gfr_put_note_def,iwr_pair_def,iwr_word_def] >>
  simp[gfr_get_note_def,ird_pair_exact,ird_word_exact]
QED

(* A receiving process can name a row of the actual serialized report.
   An arbitrary purported report has exactly one interpretation, including
   its reason and its representative incoming ticket. *)
Definition gfr_read_report_def:
  gfr_read_report (5::words) =
    (case ird_list gfr_get_note words of SOME (notes,[]) => SOME notes | _ => NONE) /\
  gfr_read_report other = NONE
End

Theorem gfr_read_report_exact:
  gfr_read_report words = SOME notes <=> words = 5::iwr_list gfr_put_note notes
Proof
  Cases_on `words` >> simp[gfr_read_report_def] >>
  Cases_on `h = 5` >> gvs[gfr_read_report_def,AllCaseEqs(),
      REWRITE_RULE [ird_exact_def] (MATCH_MP ird_list_exact gfr_note_codec)]
QED
