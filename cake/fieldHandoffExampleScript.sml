Theory fieldHandoffExample
Ancestors
  replyProtocolService replyProtocolCut dependentFrameWire

(* The schema of examples/field_handoff.py. Between its two reads, index
   zero names the sensor reading, one the callback result, and four the
   observed flight clock. The second binder shifts each by one. *)
Definition fh_address_def:
  fh_address n = RGround (RVar (n+1)) (RAdd (RVar n) (RVar (n+4)))
End

Definition fh_receiver_def:
  fh_receiver = RPRead RNat (RPRead (fh_address 0)
                    (RPReturn (fh_address 1) (RVar 0)))
End

Theorem fh_formed:
  rp_check_code (RNat::rq_context key vs) fh_receiver
Proof EVAL_TAC
QED

Theorem fh_address:
  rp_address (reading::result::actual::warrant::clock::port::vs) (fh_address 0) =
    [1;result;reading+clock] /\
  rp_address (witness::reading::result::actual::warrant::clock::port::vs) (fh_address 1) =
    [1;result;reading+clock]
Proof EVAL_TAC
QED

Theorem fh_inspect:
  rp_inspect (RNat::rq_context key vs) (result::actual::warrant::clock::port::vs)
    fh_receiver [reading] fs = RPWait (fh_address 0) /\
  rp_inspect (RNat::rq_context key vs) (result::actual::warrant::clock::port::vs)
    fh_receiver [reading;witness] fs =
    if MEM (result,reading+clock,witness) fs then RPYield (fh_address 1) witness
    else RPGap [(result,reading+clock,witness)]
Proof
  simp[LET_THM,rp_view_def,fh_formed] >>
  Cases_on `MEM (result,reading+clock,witness) fs` >> EVAL_TAC >> gvs[]
QED

(* Reopening this exact captured flight reruns its actual return first.
   Sending only the earlier reading publishes the computed address and a new
   checkpoint. Any later receiving cut can recheck both obligations. *)
Theorem fh_wire:
  (mode = 1 \/ mode = 2) /\ LENGTH tape = n + 6 /\
  df_run 3 n tape mode i old fresh ds ss fs vs s pre post l r w answer RNat =
    [1;k;src;dst;clock;w0;w1;a0;a1;result] ==>
  let flight = df_frame n tape mode i old fresh ds ss vs s pre post l r w 0 RNat;
      receipt = [1;k;src;dst;clock;w0;w1;a0;a1;result];
      live = rp_archive answer [reading] fh_receiver flight;
      addr = [1;result;reading+clock] in
  rp_wire (rp_packet fs [reading] (rp_archive answer [] fh_receiver flight)) =
    8 :: (receipt ++ addr ++ live) /\
  rp_wire (rp_packet fs [witness] live) =
    if MEM (result,reading+clock,witness) fs then 9 :: (receipt ++ addr ++ [witness])
    else df_facts_report [(result,reading+clock,witness)]
Proof
  rpt strip_tac >>
  gvs[rp_packet_decodes,rp_resume_def,df_frame_roundtrip,rp_from_receipt_def,
      rp_present_def,fh_inspect,fh_address,LET_THM] >>
  Cases_on `MEM (result,reading+clock,witness) fs` >>
  gvs[fh_inspect,fh_address,LET_THM]
QED
