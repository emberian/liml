Theory demandFrustumWire
Ancestors demandFrustum demandFrustumPartition generativeDemandWire generativeFrameWire interactionResidentParts list pair option

Definition gdv_get_mode_def:
  gdv_get_mode (0::xs) =
    (case gfw_get_rows xs of SOME (fs,rest) => SOME (SOME fs,rest) | NONE => NONE) /\
  gdv_get_mode (1::xs) = SOME (NONE,xs) /\
  gdv_get_mode _ = NONE
End
Definition gdv_put_mode_def:
  gdv_put_mode NONE = [1n] /\ gdv_put_mode (SOME fs) = 0::gfw_put_rows fs
End
Theorem gdv_mode_exact:
  ird_exact gdv_get_mode gdv_put_mode
Proof
  simp[ird_exact_def] >> Cases >> Cases >>
  simp[gdv_get_mode_def,gdv_put_mode_def,AllCaseEqs(),REWRITE_RULE [ird_exact_def] gfw_rows_exact] >>
  Cases_on `h` >> simp[gdv_get_mode_def,AllCaseEqs(),REWRITE_RULE [ird_exact_def] gfw_rows_exact] >>
  Cases_on `n` >> simp[gdv_get_mode_def]
QED

Definition gdv_get_pair_def:
  gdv_get_pair = ird_pair gdv_get_mode (ird_pair gdw_get_image gdw_get_image)
End
Definition gdv_put_pair_def:
  gdv_put_pair = iwr_pair gdv_put_mode (iwr_pair gdw_put_image gdw_put_image)
End
Theorem gdv_pair_exact:
  ird_exact gdv_get_pair gdv_put_pair
Proof simp[gdv_get_pair_def,gdv_put_pair_def,ird_pair_exact,gdv_mode_exact,gdw_image_exact]
QED

Definition gdv_get_batch_def:
  gdv_get_batch = ird_pair gdv_get_mode (ird_list gdw_get_image)
End
Definition gdv_put_batch_def:
  gdv_put_batch = iwr_pair gdv_put_mode (iwr_list gdw_put_image)
End
Theorem gdv_batch_exact:
  ird_exact gdv_get_batch gdv_put_batch
Proof simp[gdv_get_batch_def,gdv_put_batch_def,ird_pair_exact,ird_list_exact,gdv_mode_exact,gdw_image_exact]
QED

Definition gdv_cull_def:
  gdv_cull mode images =
    if EVERY gdv_valid images then
      let (kept,select) = dcp_plan (gdv_same mode) images in
      12::(iwr_list iwr_word kept ++ iwr_list iwr_word select)
    else [0]
End

Definition gdv_wire_def:
  gdv_wire (7::data) =
    (case gdv_get_pair data of SOME ((mode,left,right),[]) => gdv_compare mode left right | _ => [0]) /\
  gdv_wire (8::data) =
    (case gdv_get_batch data of SOME ((mode,images),[]) => gdv_cull mode images | _ => [0]) /\
  gdv_wire other = gdw_wire other
End

Theorem gdv_old:
  m <> 7 /\ m <> 8 ==> gdv_wire (m::words) = gdw_wire (m::words)
Proof rw[gdv_wire_def]
QED
Theorem gdv_dispatch_pair:
  gdv_wire (7::gdv_put_pair (mode,left,right)) = gdv_compare mode left right
Proof
  `gdv_get_pair (gdv_put_pair (mode,left,right)) = SOME ((mode,left,right),[])`
    by simp[REWRITE_RULE [ird_exact_def] gdv_pair_exact] >>
  simp[gdv_wire_def]
QED
Theorem gdv_dispatch_batch:
  gdv_wire (8::gdv_put_batch (mode,images)) = gdv_cull mode images
Proof
  `gdv_get_batch (gdv_put_batch (mode,images)) = SOME ((mode,images),[])`
    by simp[REWRITE_RULE [ird_exact_def] gdv_batch_exact] >>
  simp[gdv_wire_def]
QED
