Theory holeFutureRecutExample
Ancestors
  holeFutureExecution holeFutureArchiveTransport holeFutureRecut holeFutureWire
  holeFutureWords holeFutureCertificate replyProtocolObservation
  replyProtocol residentCalculus list

Definition hfe_return_def:
  hfe_return = RPOOpen (RPOResult NONE 42)
End

(* The address of the *same* held value depends on the open input. The
   eventual return is constant; observing which proof is missing is enough
   to tell these runs apart while the receiver waits for admission. *)
Definition hfe_wire_source_def:
  hfe_wire_source =
    RPRead RNat (RPRead (RGround (RVar 0) (RLit 7)) (RPReturn RNat (RLit 42)))
End

Definition hfe_claim_def:
  hfe_claim x y = hfw_archive 0 1 [] [] hfe_wire_source [RVar 0;RLit 11]
                    (hfw_negative [0] [1] [] x y)
End

Definition hfe_empty_claim_def:
  hfe_empty_claim = hfe_claim (RPONeeds [(0,7,11)]) (RPONeeds [(1,7,11)])
End

Definition hfe_half_claim_def:
  hfe_half_claim = hfe_claim hfe_return (RPONeeds [(1,7,11)])
End

Theorem hfe_recut_archive:
  hfw_wire (hfw_packet [] hfe_empty_claim) = [1] /\
  hfw_wire (hfw_packet [(0,7,11)] hfe_empty_claim) = [0] /\
  hfr_archive [(0,7,11)] hfe_empty_claim = HFRProof hfe_half_claim /\
  hfw_wire (hfw_packet [(0,7,11)] hfe_half_claim) = [1] /\
  hfr_archive [(0,7,11);(1,7,11)] hfe_half_claim = HFRJoined /\
  hfr_archive [] hfe_half_claim = HFRProof hfe_empty_claim
Proof EVAL_TAC
QED

Theorem hfe_all_future_returns:
  !gift. hfc_screen [] [] hfe_wire_source [RVar 0;RLit 11] [0] (gift ++ [(0,7,11);(1,7,11)]) = hfe_return /\
         hfc_screen [] [] hfe_wire_source [RVar 0;RLit 11] [1] (gift ++ [(0,7,11);(1,7,11)]) = hfe_return
Proof
  `hfc_view [] [] hfe_wire_source [RVar 0;RLit 11] [0] = SOME (RPOResult NONE 42,[(0,7,11)]) /\
   hfc_view [] [] hfe_wire_source [RVar 0;RLit 11] [1] = SOME (RPOResult NONE 42,[(1,7,11)])` by EVAL_TAC >>
  simp[hfc_actual_screen,rpo_at_def,hfe_return_def]
QED

Theorem hfe_translated_recut =
  REWRITE_RULE [GSYM translated_hfw_words] hfe_recut_archive
