Theory generativeMapWire
Ancestors generativeMap generativeFrameWire generativeFrame
          interactionResidentParts interactionResidentWords list pair option

Definition gms_get_cut_def:
  gms_get_cut = ird_pair (ird_list ird_word) (ird_pair (ird_list ird_bit) gfw_get_rows)
End
Definition gms_put_cut_def:
  gms_put_cut = iwr_pair (iwr_list iwr_word) (iwr_pair (iwr_list iwr_bit) gfw_put_rows)
End
Theorem gms_cut_exact:
  ird_exact gms_get_cut gms_put_cut
Proof simp[gms_get_cut_def,gms_put_cut_def,ird_pair_exact,ird_list_exact,ird_word_exact,ird_bit_exact,gfw_rows_exact]
QED

Definition gms_emit_def:
  gms_emit (m,suffix,rows) im =
    case gms_specialize m suffix rows im of NONE => [0n]
      | SOME fresh => 13 :: gfw_put_image fresh
End

Definition gms_wire_def:
  gms_wire (0::data) =
    (case gfw_get_rows data of NONE => [0] | SOME (fs,more) =>
      case gfw_get_image more of SOME (im,[]) => gms_audit fs im | _ => [0]) /\
  gms_wire (1::data) =
    (case gms_get_cut data of NONE => [0] | SOME (cut,more) =>
      case gfw_get_image more of SOME (im,[]) => gms_emit cut im | _ => [0]) /\
  gms_wire _ = [0]
End

Theorem gms_wire_audit:
  gms_wire (0::(gfw_put_rows fs ++ gfw_put_image im)) = gms_audit fs im
Proof
  `gfw_get_rows (gfw_put_rows fs ++ gfw_put_image im) = SOME (fs,gfw_put_image im)`
    by simp[REWRITE_RULE [ird_exact_def] gfw_rows_exact] >>
  `gfw_get_image (gfw_put_image im) = SOME (im,[])`
    by simp[REWRITE_RULE [ird_exact_def] gfw_image_exact] >> simp[gms_wire_def]
QED

Theorem gms_wire_specialize:
  gms_wire (1::(gms_put_cut cut ++ gfw_put_image im)) = gms_emit cut im
Proof
  `gms_get_cut (gms_put_cut cut ++ gfw_put_image im) = SOME (cut,gfw_put_image im)`
    by simp[REWRITE_RULE [ird_exact_def] gms_cut_exact] >>
  `gfw_get_image (gfw_put_image im) = SOME (im,[])`
    by simp[REWRITE_RULE [ird_exact_def] gfw_image_exact] >> simp[gms_wire_def]
QED

(* The receiver can issue only the ordinary specialization result. Another
   vat then resumes it at any later cut using its own independent arrival. *)
Theorem gms_wire_handoff:
  gms_specialize m ext rows im = SOME (k,p,d,c,h,path,rows') /\
  gf_scope rows' [] = SOME env /\ gf_compile env k p d c = SOME plan /\
  gf_run NONE fs env h path plan = [1] ==>
  ?code.
    gms_wire (1::(gms_put_cut (m,ext,rows) ++ gfw_put_image im)) = 13::code /\
    !a later. gfw_wire (1::a::(gfw_put_rows later ++ gfw_wire (0::(gfw_put_rows fs ++ code)))) =
      gf_run (SOME a) later env h path plan
Proof
  strip_tac >> qexists_tac `gfw_put_image (k,p,d,c,h,path,rows')` >>
  simp[gms_wire_specialize,gms_emit_def] >> metis_tac[gfw_issue_resume]
QED
