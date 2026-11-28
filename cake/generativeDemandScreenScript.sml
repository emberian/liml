Theory generativeDemandScreen
Ancestors generativeDemandExecution generativeDemandTranslation generativeDemandTransfer generativeDemandWire
          generativeDemandCodec generativeDemand generativeFrameWire ml_translator
Libs preamble

(* The source, original valuation, installation and next incoming ticket all
   stay fixed. The two ordinary offers differ only in the carried history. *)
Definition gds_open_def:
  gds_open events =
    4::(gfw_put_rows gd_example_grants ++
        gdw_put_image (0,gd_example_rows,events,gd_put_tree gd_example_tree))
End
Definition gds_answer_def:
  gds_answer offer = 5::0::0::1::(gfw_put_rows gd_example_grants ++ offer)
End
Definition gds_later_def:
  gds_later = [(0n,0n,0n);(1n,0n,0n)]
End

(* Each image is a public numeric archive. The same actual display conceals
   different futures: a read is observable before one continuation can finish. *)
Theorem gds_equal_display:
  TAKE 5 (gdw_wire (gds_open [])) = [6;0;0;0;0] /\
  TAKE 5 (gdw_wire (gds_open gds_later)) = [6;0;0;0;0]
Proof EVAL_TAC
QED
Theorem gds_different_next_display:
  TAKE 5 (gdw_wire (gds_answer (gdw_wire (gds_open [])))) = [7;0;0;0;1] /\
  gdw_wire (gds_answer (gdw_wire (gds_open gds_later))) = [8;0;0;0;1]
Proof EVAL_TAC
QED

(* Even granting the would-be predictor the fixed source, grants and next
   reply in advance (they may all be captured by f), a header alone fails. *)
Theorem gdw_native_display_cannot_resume:
  ~?f. !events offer out.
    AppReturns (LIST_TYPE NUM (gds_open events)) gdw_wire_v (LIST_TYPE NUM offer) /\
    AppReturns (LIST_TYPE NUM (gds_answer offer)) gdw_wire_v (LIST_TYPE NUM out) ==>
    TAKE 5 out = f (TAKE 5 offer)
Proof
  PURE_REWRITE_TAC [gdw_returns_exact] >> strip_tac >>
  qpat_x_assum `!events offer out. _` (fn th =>
    mp_tac (Q.SPECL [`[]`, `gdw_wire (gds_open [])`, `gdw_wire (gds_answer (gdw_wire (gds_open [])))`] th) >>
    mp_tac (Q.SPECL [`gds_later`, `gdw_wire (gds_open gds_later)`,
                       `gdw_wire (gds_answer (gdw_wire (gds_open gds_later)))`] th)) >>
  simp[gds_equal_display,gds_different_next_display]
QED
