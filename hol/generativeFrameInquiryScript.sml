Theory generativeFrameInquiry
Ancestors generativeFrameAdmission generativeFrameWire generativeFrame dependentFrameDemand
          interactionResidentParts list

Definition gfa_quote_def:
  gfa_quote a fs (k,p,d,c,h,path,rows) stamp =
    case gf_scope rows [] of NONE => [0] | SOME env =>
    case gf_compile env k p d c of NONE => [0] | SOME plan =>
    if stamp <> gf_stamp h path plan then [0] else
    case plan of GFPlan key w dest action =>
      4::gfw_put_rows (df_missing fs (gf_debts env h path key w a))
End

Definition gfa_service_def:
  gfa_service (2::a::data) =
    (case gfw_get_rows data of SOME (fs,1::code) =>
      (case gfw_get_image code of SOME (im,stamp) => gfa_quote a fs im stamp | _ => [0])
      | _ => [0]) /\
  gfa_service other = gfw_wire other
End

Theorem gfa_issue_passthrough:
  gfa_service (0::words) = gfw_wire (0::words)
Proof Cases_on `words` >> simp[gfa_service_def]
QED
Theorem gfa_deliver_passthrough:
  gfa_service (1::a::words) = gfw_wire (1::a::words)
Proof simp[gfa_service_def]
QED

Theorem gfa_service_quote:
  gfa_service (2::a::(gfw_put_rows fs ++ 1::(gfw_put_image im ++ stamp))) = gfa_quote a fs im stamp
Proof
  `gfw_get_rows (gfw_put_rows fs ++ 1::(gfw_put_image im ++ stamp)) =
       SOME (fs,1::(gfw_put_image im ++ stamp))`
    by simp[REWRITE_RULE [ird_exact_def] gfw_rows_exact] >>
  `gfw_get_image (gfw_put_image im ++ stamp) = SOME (im,stamp)`
    by simp[REWRITE_RULE [ird_exact_def] gfw_image_exact] >>
  PURE_REWRITE_TAC [gfa_service_def] >> asm_rewrite_tac[] >> simp[]
QED

(* Exactly the current-cut deficits are quoted. The quotation accepts the
   original offered words and an independent returning ticket, like delivery. *)
Theorem gfa_issued_quote:
  gf_scope rows [] = SOME env /\ gf_compile env k p d c = SOME (GFPlan key w dest act) /\
  gf_run NONE issued env home path (GFPlan key w dest act) = [1] ==>
  gfa_service (2::a::(gfw_put_rows current ++
    gfa_service (0::(gfw_put_rows issued ++ gfw_put_image (k,p,d,c,home,path,rows))))) =
    4::gfw_put_rows (df_missing current (gf_debts env home path key w a))
Proof
  strip_tac >>
  `gfw_issue issued (k,p,d,c,home,path,rows) =
     1::(gfw_put_image (k,p,d,c,home,path,rows) ++ gf_stamp home path (GFPlan key w dest act))`
    by simp[gfw_issue_def] >>
  PURE_ASM_REWRITE_TAC [gfa_issue_passthrough,gfw_wire_issue,gfa_service_quote] >>
  simp[gfa_quote_def]
QED
