Theory holeFutureWire
Ancestors holeFutureWords holeFutureCertificate holeFutureUniform holeDonation
  holeProtocol replyProtocolObservation calculusPacketCanonical calculusWire
  residentCalculus requestTransport replyProtocolWords arithmetic list option pair pred_set

(* The certificate is transportable. The receiving vat prepends its own
   current cut to the archive of source, numerical frame and claim. *)
Definition hfw_serve_def:
  hfw_serve kind n G vs p slots base proof =
    if kind <> 0 /\ kind <> 1 then [2n] else
    if n > LENGTH proof \/ ~hfc_enter n G vs p slots base then [0] else
    if kind = 0 then hfw_neg_check n G vs p slots base proof else
    if hfu_check n G (MAP RLit vs) p slots base proof then
      1 :: hfw_descriptor (hd_residue base (hfc_view G vs p slots (TAKE n proof)))
    else [0]
End

Definition hfw_wire_def:
  hfw_wire [] = [2n] /\
  hfw_wire (nf::rest) =
    case rc_read_facts nf rest of NONE => [2] | SOME (base,archive) =>
      case hfw_decode archive of NONE => [2] | SOME (kind,n,G,vs,p,slots,proof) =>
        hfw_serve kind n G vs p slots base proof
End

Theorem hfw_packet_decodes:
  hfw_wire (hfw_packet base (hfw_archive kind n G vs p slots proof)) =
    hfw_serve kind n G vs p slots base proof
Proof
  `hfw_decode (hfw_archive kind n G vs p slots proof) = SOME (kind,n,G,vs,p,slots,proof)`
    by simp[hfw_decode_exact] >> simp[hfw_packet_def,hfw_wire_def]
QED

Theorem hfw_wire_exact:
  out <> [2] ==>
  (hfw_wire data = out <=>
   ?base kind n G vs p slots proof.
      data = hfw_packet base (hfw_archive kind n G vs p slots proof) /\
      hfw_serve kind n G vs p slots base proof = out)
Proof
  strip_tac >> reverse eq_tac >- (strip_tac >> gvs[hfw_packet_decodes]) >>
  Cases_on `data` >> simp[hfw_wire_def,AllCaseEqs()] >> rpt strip_tac >>
  gvs[hfw_decode_exact,rc_read_facts_exact] >>
  simp[hfw_packet_def] >> metis_tac[]
QED

Triviality hfw_neg_bounded:
  hfw_neg_check n G vs p slots base proof = [1] ==> n <= LENGTH proof
Proof simp[hfw_neg_exact] >> strip_tac >> gvs[hfw_negative_def,hfc_split_def,LET_THM,rp_flat_def]
QED

Theorem hfw_negative_packet:
  hfw_wire (hfw_packet base (hfw_archive 0 n G vs p slots proof)) = [1] <=>
  hfc_enter n G vs p slots base /\ ?left right gift ls rs.
    proof = hfw_negative left right gift ls rs /\
    hfc_split n G vs p slots base left right gift ls rs
Proof
  simp[hfw_packet_decodes,hfw_serve_def] >> Cases_on `n <= LENGTH proof` >>
  Cases_on `hfc_enter n G vs p slots base` >> simp[NOT_LESS_EQUAL] >>
  metis_tac[hfw_neg_bounded,hfw_neg_exact]
QED

Theorem hfw_positive_packet:
  hfw_wire (hfw_packet base (hfw_archive 1 n G vs p slots proof)) =
    1::hfw_descriptor answer <=>
  hfc_enter n G vs p slots base /\ hfu_check n G (MAP RLit vs) p slots base proof /\
  hd_residue base (hfc_view G vs p slots (TAKE n proof)) = answer
Proof
  simp[hfw_packet_decodes,hfw_serve_def,hfw_descriptor_injective] >>
  rw[] >> simp[hfw_descriptor_injective] >> fs[hfu_check_def]
QED

Theorem hfw_uniform_future:
  hfw_wire (hfw_packet base (hfw_archive 1 n G vs p slots proof)) = 1::hfw_descriptor answer ==>
    !gift w. hfc_screen G vs p slots w (gift ++ base) = rpo_at gift answer
Proof
  simp[hfw_positive_packet,hfc_actual_screen] >> strip_tac >> gvs[] >>
  metis_tac[hfu_check_gifts,hfc_view_compiled]
QED

Theorem hfw_negative_evidence:
  hfw_wire (hfw_packet base (hfw_archive 0 n G vs p slots proof)) = [1] ==>
  ?left right gift ls rs. proof = hfw_negative left right gift ls rs /\
    LENGTH left = n /\ LENGTH right = n /\
    hfc_screen G vs p slots left (gift ++ base) = ls /\
    hfc_screen G vs p slots right (gift ++ base) = rs /\ ls <> rs /\
    !other. hfc_screen G vs p slots left (other ++ base) <>
            hfc_screen G vs p slots right (other ++ base) ==> set gift SUBSET set other
Proof
  simp[hfw_negative_packet] >> strip_tac >> gvs[] >>
  drule hfc_split_receipt >> strip_tac >>
  fs[hfc_split_def,LET_THM] >> metis_tac[]
QED
