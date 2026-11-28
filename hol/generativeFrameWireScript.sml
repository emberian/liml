Theory generativeFrameWire
Ancestors generativeFrame interactionResidentParts interactionResidentWords list pair option

Definition gfw_get_rows_def:
  gfw_get_rows = ird_list (ird_pair ird_word (ird_pair ird_word ird_word))
End
Definition gfw_put_rows_def:
  gfw_put_rows = iwr_list (iwr_pair iwr_word (iwr_pair iwr_word iwr_word))
End
Theorem gfw_rows_exact:
  ird_exact gfw_get_rows gfw_put_rows
Proof simp[gfw_get_rows_def,gfw_put_rows_def,ird_list_exact,ird_pair_exact,ird_word_exact]
QED

Definition gfw_get_image_def:
  gfw_get_image = ird_pair ird_word (ird_pair ird_word (ird_pair ird_word (ird_pair ird_word
    (ird_pair ird_bit (ird_pair (ird_list ird_bit) gfw_get_rows)))))
End
Definition gfw_put_image_def:
  gfw_put_image = iwr_pair iwr_word (iwr_pair iwr_word (iwr_pair iwr_word (iwr_pair iwr_word
    (iwr_pair iwr_bit (iwr_pair (iwr_list iwr_bit) gfw_put_rows)))))
End
Theorem gfw_image_exact:
  ird_exact gfw_get_image gfw_put_image
Proof
  rw[gfw_get_image_def,gfw_put_image_def] >> rpt (irule ird_pair_exact >> conj_tac) >>
  simp[ird_word_exact,ird_bit_exact,ird_list_exact,gfw_rows_exact]
QED

Definition gfw_issue_def:
  gfw_issue fs (k,p,d,c,h,path,rows) =
    case gf_scope rows [] of NONE => [0] | SOME env =>
    case gf_compile env k p d c of NONE => [0] | SOME plan =>
      if gf_run NONE fs env h path plan = [1] then
        1 :: (gfw_put_image (k,p,d,c,h,path,rows) ++ gf_stamp h path plan)
      else [2]
End
Definition gfw_deliver_def:
  gfw_deliver a fs (k,p,d,c,h,path,rows) stamp =
    case gf_scope rows [] of NONE => [0] | SOME env =>
    case gf_compile env k p d c of NONE => [0] | SOME plan =>
      if stamp = gf_stamp h path plan then gf_run (SOME a) fs env h path plan else [0]
End
Definition gfw_wire_def:
  gfw_wire (0::data) =
    (case gfw_get_rows data of NONE => [0] | SOME (fs,code) =>
      case gfw_get_image code of SOME (im,[]) => gfw_issue fs im | _ => [0]) /\
  gfw_wire (1::a::data) =
    (case gfw_get_rows data of SOME (fs,1::code) =>
      (case gfw_get_image code of SOME (im,stamp) => gfw_deliver a fs im stamp | _ => [0])
      | _ => [0]) /\
  gfw_wire _ = [0]
End
Theorem gfw_wire_issue:
  gfw_wire (0::(gfw_put_rows fs ++ gfw_put_image im)) = gfw_issue fs im
Proof
  `gfw_get_rows (gfw_put_rows fs ++ gfw_put_image im) = SOME (fs,gfw_put_image im)`
    by simp[REWRITE_RULE [ird_exact_def] gfw_rows_exact] >>
  `gfw_get_image (gfw_put_image im) = SOME (im,[])`
    by simp[REWRITE_RULE [ird_exact_def] gfw_image_exact] >> simp[gfw_wire_def]
QED
Theorem gfw_wire_deliver:
  gfw_wire (1::a::(gfw_put_rows fs ++ 1::(gfw_put_image im ++ stamp))) = gfw_deliver a fs im stamp
Proof
  `gfw_get_rows (gfw_put_rows fs ++ 1::(gfw_put_image im ++ stamp)) =
       SOME (fs,1::(gfw_put_image im ++ stamp))`
    by simp[REWRITE_RULE [ird_exact_def] gfw_rows_exact] >>
  `gfw_get_image (gfw_put_image im ++ stamp) = SOME (im,stamp)`
    by simp[REWRITE_RULE [ird_exact_def] gfw_image_exact] >>
  PURE_REWRITE_TAC [gfw_wire_def] >> asm_rewrite_tac[] >> simp[]
QED

(* The issue response is the full suspended image, including all four selectors,
   all closed declarations and the exact route. Resuming that response in a new
   fact table rechecks the specific returned reply and every old payment. *)
Theorem gfw_issue_resume:
  gf_scope rows [] = SOME env /\ gf_compile env k p d c = SOME plan /\
  gf_run NONE fs env h path plan = [1] ==>
  gfw_wire (1::a::(gfw_put_rows later ++
    gfw_wire (0::(gfw_put_rows fs ++ gfw_put_image (k,p,d,c,h,path,rows))))) =
    gf_run (SOME a) later env h path plan
Proof rw[gfw_wire_issue,gfw_issue_def,gfw_wire_deliver,gfw_deliver_def]
QED
