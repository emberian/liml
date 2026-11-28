Theory framedFutureExample
Ancestors
  framedFuture holeFutureWire holeFutureWords holeFutureCertificate holeFutureUniform holeDonation
  replyProtocolObservation replyProtocolService dependentFrameWarrant dependentFrameWords
  dependentFrameWire dependentFlightWire dependentFrameService requestTransport
  residentCalculus list

(* The flights share key, endpoint, answer, callback, and warrants. Reversing
   the two observed clock steps distinguishes their archived continuations. *)
Definition ffx_schema_def:
  ffx_schema = RPRead RNat (RPRead RNat
    (RPIf (RVar 5) (RLit 5)
       (RPReturn RNat (RAdd (RVar 1) (RVar 0)))
       (RPReturn RNat (RVar 1))))
End

Definition ffx_rows_def:
  ffx_rows = [(2n,([T;F],RLit 0)); (3n,([F;T],RLit 0))]
End

Definition ffx_flight_def:
  ffx_flight i word =
    let l = RAdd (RVar 0) (RLit 1); r = RAdd (RLit 1) (RVar 0) in
    df_frame 1 (1 :: df_offer [12] F [] [] l 100 (word,RLit 0))
      1 i ffx_rows [] [] [] [12] F [] [] l r 100 0 RNat
End

Definition ffx_revoked_def:
  ffx_revoked = [(0n,13n,100n);(2,13,202);(3,13,203)]
End

Definition ffx_cut_def:
  ffx_cut = (1,13,101)::ffx_revoked
End

Definition ffx_receipt_def:
  ffx_receipt clock = [1n;13;0;1;clock;100;101;202;203;0]
End

Theorem ffx_actual_returns:
  df_flight_with df_serve (df_return_packet 203 ffx_cut (ffx_flight 2 [T;F])) = ffx_receipt 5 /\
  df_flight_with df_serve (df_return_packet 203 ffx_cut (ffx_flight 3 [F;T])) = ffx_receipt 6 /\
  df_flight_with df_serve (df_return_packet 203 ffx_revoked (ffx_flight 2 [T;F])) =
       df_facts_report [(1,13,101)] /\
  df_flight_with df_serve (df_return_packet 203 ffx_revoked (ffx_flight 3 [F;T])) =
       df_facts_report [(1,13,101)]
Proof EVAL_TAC
QED

Definition ffx_proof_def:
  ffx_proof = hfw_negative [0] [9] []
     (RPOOpen (RPOResult NONE 47)) (RPOOpen (RPOResult NONE 56))
End

Definition ffx_packet_def:
  ffx_packet base i word kind proof =
    hfw_packet base (ff_archive kind 1 [RVar 0] proof
      (rp_archive 203 [47] ffx_schema (ffx_flight i word)))
End

(* Each successful certificate fails if it is put on the opposite flight.
   Running the proper certificate after revocation reports the one missing
   warrant before inspecting any proposed future input. *)
Theorem ffx_framed_certificates:
  ff_wire (ffx_packet ffx_cut 2 [T;F] 0 ffx_proof) = [1] /\
  ff_wire (ffx_packet ffx_cut 3 [F;T] 0 ffx_proof) = [0] /\
  ff_wire (ffx_packet ffx_cut 2 [T;F] 1 [0;3]) = [0] /\
  ff_wire (ffx_packet ffx_cut 3 [F;T] 1 [0;3]) = [1;1;0;1;0;47] /\
  ff_wire (ffx_packet ffx_revoked 2 [T;F] 0 ffx_proof) = 10 :: df_facts_report [(1,13,101)] /\
  ff_wire (ffx_packet ffx_revoked 3 [F;T] 1 [0;3]) = 10 :: df_facts_report [(1,13,101)]
Proof EVAL_TAC
QED

(* The claimed screens are actual opcode-32 responses after filling the
   last input. The donated facts and the filling are both unrestricted. *)
Theorem ffx_deliver_choice:
  rp_wire (rp_packet (gift ++ ffx_cut) [x]
    (rp_archive 203 [47] ffx_schema (ffx_flight 2 [T;F]))) =
      9 :: (ffx_receipt 5 ++ [0;47+x]) /\
  rp_wire (rp_packet (gift ++ ffx_cut) [x]
    (rp_archive 203 [47] ffx_schema (ffx_flight 3 [F;T]))) =
      9 :: (ffx_receipt 6 ++ [0;47])
Proof
  rewrite_tac[rp_packet_decodes] >> EVAL_TAC >>
  simp[MEM_APPEND,ffx_cut_def,ffx_revoked_def,rp_address_def]
QED

(* Reading only the visible event identifies exactly one common completion.
   The two actual return packets above still retain their separate clocks. *)
Theorem ffx_same_visible_value:
  let G = RNat :: rq_context (RAdd (RVar 0) (RLit 1)) [12];
      view = λc. hfc_screen G [0;202;100;c;0;12] ffx_schema
           [RLit 47;RVar 0] [x] (gift ++ ffx_cut) in
  view 5 = view 6 <=> x = 0
Proof EVAL_TAC >> decide_tac
QED
