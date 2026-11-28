Theory generativeFrameRosterWire
Ancestors generativeFrameRoster generativeFrameInquiry generativeFrameAdmission generativeFrameWire
          generativeFrame interactionResidentParts list

Definition gfr_put_note_def:
  gfr_put_note ((port,key,ticket),reply,leg) = [port;key;ticket;reply;leg]
End

Definition gfr_open_def:
  gfr_open roster current (k,p,d,c,h,path,rows) stamp =
    case gf_scope rows [] of NONE => [0] | SOME env =>
    case gf_compile env k p d c of NONE => [0] | SOME plan =>
    if stamp <> gf_stamp h path plan then [0] else
    case plan of GFPlan key w dest action =>
      5::iwr_list gfr_put_note (gfr_report current env h path key w roster)
End

Definition gfr_service_def:
  gfr_service (3::data) =
    (case ird_list ird_word data of NONE => [0] | SOME (roster,rest) =>
      case gfw_get_rows rest of SOME (current,1::code) =>
        (case gfw_get_image code of SOME (im,stamp) => gfr_open roster current im stamp | _ => [0])
      | _ => [0]) /\
  gfr_service other = gfa_service other
End

Theorem gfr_service_old:
  command <> 3 ==> gfr_service (command::words) = gfa_service (command::words)
Proof rw[gfr_service_def]
QED

Triviality gfr_parsed:
  ird_list ird_word data = SOME (roster,rest) /\
  gfw_get_rows rest = SOME (current,1::code) /\
  gfw_get_image code = SOME (im,stamp) ==>
    gfr_service (3::data) = gfr_open roster current im stamp
Proof simp[gfr_service_def]
QED

Theorem gfr_service_roster:
  gfr_service (3::(iwr_list iwr_word roster ++ gfw_put_rows current ++
                    1::(gfw_put_image im ++ stamp))) = gfr_open roster current im stamp
Proof
  `ird_list ird_word (iwr_list iwr_word roster ++ (gfw_put_rows current ++ 1::(gfw_put_image im ++ stamp))) =
       SOME (roster,gfw_put_rows current ++ 1::(gfw_put_image im ++ stamp))`
    by simp[REWRITE_RULE [ird_exact_def] (MATCH_MP ird_list_exact ird_word_exact)] >>
  `gfw_get_rows (gfw_put_rows current ++ 1::(gfw_put_image im ++ stamp)) =
       SOME (current,1::(gfw_put_image im ++ stamp))`
    by simp[REWRITE_RULE [ird_exact_def] gfw_rows_exact] >>
  `gfw_get_image (gfw_put_image im ++ stamp) = SOME (im,stamp)`
    by simp[REWRITE_RULE [ird_exact_def] gfw_image_exact] >>
  PURE_REWRITE_TAC [GSYM APPEND_ASSOC] >>
  irule gfr_parsed >> metis_tac[]
QED

Theorem gfr_service_issued:
  gf_scope rows [] = SOME env /\ gf_compile env k p d c = SOME (GFPlan key w dest act) /\
  gf_run NONE issued env home path (GFPlan key w dest act) = [1] ==>
  gfr_service (3::(iwr_list iwr_word roster ++ gfw_put_rows current ++
    gfr_service (0::(gfw_put_rows issued ++ gfw_put_image (k,p,d,c,home,path,rows))))) =
    5::iwr_list gfr_put_note (gfr_report current env home path key w roster)
Proof
  strip_tac >>
  `gfw_issue issued (k,p,d,c,home,path,rows) =
    1::(gfw_put_image (k,p,d,c,home,path,rows) ++ gf_stamp home path (GFPlan key w dest act))`
    by simp[gfw_issue_def] >>
  PURE_ASM_REWRITE_TAC [SIMP_RULE(srw_ss())[] (Q.INST [`command` |-> `0n`] gfr_service_old),
                         gfa_issue_passthrough,gfw_wire_issue,gfr_service_roster] >>
  simp[gfr_open_def]
QED
