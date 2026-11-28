Theory nativeWindingOrigin
Ancestors
  nativeWindingDecoder circleTransportExecution circleTransportWireLaws circleTransportWire
  circleTransportCodec circleTransport replyProtocolExecution replyProtocolService
  dependentFrameWords dependentFrameRunLaws ml_translator list integer
Libs Cooper

(* Origin p and origin q are tapes in the same presented circle. The
   circle worker returns q minus p, in the representation of ct_int. *)
Definition nwo_relative_def:
  nwo_relative p q = ct_degree (q ++ ct_reverse p)
End

Definition nwo_request_def:
  nwo_request p q = ctw_encode (CTWDegree (q ++ ct_reverse p))
End

Definition nwo_tag_def:
  nwo_tag (CPos n) = 0n /\ nwo_tag (CNeg n) = 1n
End

(* For a negative degree -(n+1) the word is n, exactly the negsuc
   index consumed by the resident at ground(14,n). *)
Definition nwo_index_def:
  nwo_index (CPos n) = n /\ nwo_index (CNeg n) = n
End

Theorem nwo_coordinate:
  ct_value (nwo_relative p q) = ct_value (ct_degree q) - ct_value (ct_degree p)
Proof simp[nwo_relative_def,ct_degree_append,ct_degree_reverse,ct_add_value,ct_neg_value]
      >> Cooper.COOPER_TAC
QED

Theorem nwo_common_suffix:
  nwo_relative (p ++ more) (q ++ more) = nwo_relative p q
Proof
  PURE_ONCE_REWRITE_TAC [GSYM ct_value_injective] >>
  simp[nwo_coordinate,ct_degree_append,ct_add_value] >> Cooper.COOPER_TAC
QED

Theorem nwo_bytes:
  ct_wire (nwo_request p q) =
    [1;nwo_tag (nwo_relative p q);nwo_index (nwo_relative p q)]
Proof
  simp[nwo_request_def,ctw_run_def,GSYM nwo_relative_def] >>
  Cases_on `nwo_relative p q` >> simp[ct_put_int_def,nwo_tag_def,nwo_index_def]
QED

Theorem nwo_circle_returns:
  AppReturns (LIST_TYPE NUM (nwo_request p q)) ct_wire_v
    (LIST_TYPE NUM (1 :: TL (ct_wire (nwo_request p q))))
Proof
  mp_tac (Q.SPEC `nwo_request p q` (GEN_ALL ct_wire_returns)) >> simp[nwo_bytes]
QED

(* The tail of the *first worker result* becomes the complete field
   sequence of the second worker call and the saved prefix at resume.
   Its single status word is the only word removed between the calls. *)
Theorem nwo_relay:
  (mode = 1 \/ mode = 2) /\ LENGTH tape = n + 6 /\
  df_run 3 n tape mode i old fresh ds ss fs vs s pre post l r w answer RNat =
    [1;k;src;dst;clock;w0;w1;a0;a1;result] ==>
  let request = nwo_request p q;
      fields = TL (ct_wire request);
      degree = nwo_relative p q;
      root = nwd_root (nwo_tag degree);
      index = nwo_index degree;
      flight = df_frame n tape mode i old fresh ds ss vs s pre post l r w 0 RNat;
      receipt = [1;k;src;dst;clock;w0;w1;a0;a1;result];
      saved = rp_archive answer fields nwd_source flight in
    AppReturns (LIST_TYPE NUM request) ct_wire_v (LIST_TYPE NUM (1 :: fields)) /\
    AppReturns (LIST_TYPE NUM (32 :: rp_packet fs fields (rp_archive answer [] nwd_source flight)))
      vat_wire_v (LIST_TYPE NUM (8 :: (receipt ++ [1;root;index] ++ saved))) /\
    AppReturns (LIST_TYPE NUM (32 :: rp_packet fs [v] saved)) vat_wire_v
      (LIST_TYPE NUM (if MEM (root,index,v) fs then 9 :: (receipt ++ [1;root;index;v])
                      else [6;1;root;index;v]))
Proof
  DISCH_TAC >> PURE_REWRITE_TAC [LET_THM] >> BETA_TAC >> conj_tac
  >- irule nwo_circle_returns >>
  pop_assum (fn valid => mp_tac (MATCH_MP
    (Q.INST [`sign` |-> `nwo_tag (nwo_relative p q)`,
             `m` |-> `nwo_index (nwo_relative p q)`,
             `v` |-> `v:num`] nwd_wire) valid)) >>
  simp[LET_THM,nwo_bytes,translated_reply_words]
QED

(* The first request can retain different authored tapes. The reply bytes
   and hence the complete receiving opcode-32 packet agree after one
   common movement. This concerns the relative result of the origin tapes. *)
Theorem nwo_suffix_bytes:
  ct_wire (nwo_request (p ++ more) (q ++ more)) = ct_wire (nwo_request p q)
Proof simp[nwo_bytes,nwo_common_suffix]
QED

Theorem nwo_bytes_exact:
  ct_wire (nwo_request p q) = ct_wire (nwo_request a b) <=>
    ct_value (ct_degree q) - ct_value (ct_degree p) =
    ct_value (ct_degree b) - ct_value (ct_degree a)
Proof
  simp[nwo_bytes,GSYM nwo_coordinate,ct_value_injective] >>
  Cases_on `nwo_relative p q` >> Cases_on `nwo_relative a b` >>
  simp[nwo_tag_def,nwo_index_def]
QED
