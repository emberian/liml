Theory holeAffineForecastExample
Ancestors
  holeFutureWire holeFutureWords holeFutureUniform holeFutureCertificate holeDonation holeAffineGuard
  replyProtocolObservation replyProtocol residentCalculus list

(* The captured frame contains a bias and a token grounded at (11,4).
   After two reads, the lexical indices 1,0,2 denote x,y,bias. Only the
   x=bias arm owes the separate (6,1,2) fact before it returns 21. *)
Definition haf_context_def:
  haf_context = [RNat;RGround (RLit 11) (RLit 4)]
End

Definition haf_protocol_def:
  haf_protocol =
    let x = RVar 1; y = RVar 0; bias = RVar 2;
        A = RGround (RLit 3) (RLit 9);
        ordinary = RPReturn A (RKnown 3 9 21);
        funded = RPReturn A (RLet (RKnown 6 1 2) (RKnown 3 9 21));
        alternate = RPReturn A (RKnown 3 9 22)
    in RPRead RNat (RPRead RNat (RPIf x bias
         (RPIf (RAdd x (RAdd y y)) (RLit 3) alternate funded)
         (RPIf (RAdd x y) (RAdd (RAdd y x) (RLit 1)) alternate ordinary)))
End

Definition haf_archive_def:
  haf_archive kind bias proof =
    hfw_archive kind 2 haf_context [bias;5] haf_protocol [RVar 1;RVar 0] proof
End

Definition haf_cut_def:
  haf_cut = [(11n,4n,5n);(6,1,2)]
End

(* This is the literal input emitted by calculus/examples/future-affine-context.json.
   The last four certificate words are the seed and the two false-child selectors. *)
Theorem haf_authored_packet:
  37 :: hfw_packet haf_cut (haf_archive 1 2 [0;0;5;7]) =
  [37;2;11;4;5;6;1;2;1;2;9;10;0;1;3;1;9;7;4;3;9;22;15;0;1;3;1;9;7;4;
   6;1;2;4;3;9;21;3;11;2;0;1;0;0;0;0;2;2;1;3;10;0;1;3;1;9;7;4;3;9;22;
   10;0;1;3;1;9;7;4;3;9;21;14;2;0;1;0;0;2;0;0;0;1;2;1;1;2;5;2;0;1;0;
   2;2;1;6;2;1;6;6;1;11;1;4;7;6;2;2;5;4;0;0;0;1;4;0;0;5;7]
Proof EVAL_TAC
QED

(* At bias 2 the true outer arm pins x=2, making x+2y=3 impossible.
   Cancelling x+y against y+x+1 discharges the other unreachable return. *)
Theorem haf_forecast_words:
  hfw_wire (hfw_packet haf_cut (haf_archive 1 2 [0;0;5;7])) =
    [1;1;1;3;9;21;1;1;3;9;21] /\
  hfw_wire (hfw_packet ((3,9,21)::haf_cut) (haf_archive 1 2 [0;0;5;7])) =
    [1;1;0;1;1;3;9;21] /\
  hfw_wire (hfw_packet [(6,1,2)] (haf_archive 1 2 [0;0;5;7])) = [0] /\
  hfw_wire (hfw_packet [(11,4,5)] (haf_archive 1 2 [0;0;5;7])) = [0]
Proof EVAL_TAC
QED

Theorem haf_at_any_receiver:
  hfw_wire (hfw_packet fs (haf_archive 1 2 [0;0;5;7])) =
    if MEM (11,4,5) fs /\ MEM (6,1,2) fs then
      if MEM (3,9,21) fs then [1;1;0;1;1;3;9;21]
      else [1;1;1;3;9;21;1;1;3;9;21]
    else [0]
Proof
  simp[haf_archive_def,hfw_packet_decodes] >> EVAL_TAC >>
  Cases_on `MEM (11,4,5) fs` >> Cases_on `MEM (6,1,2) fs` >>
  Cases_on `MEM (3,9,21) fs` >> simp[] >> EVAL_TAC
QED

Theorem haf_all_completions:
  !gift w. hfc_screen haf_context [2;5] haf_protocol [RVar 1;RVar 0] w (gift ++ haf_cut) =
    if MEM (3,9,21) gift then RPOOpen (RPOResult (SOME (3,9)) 21) else RPONeeds [(3,9,21)]
Proof
  `hfw_wire (hfw_packet haf_cut (hfw_archive 1 2 haf_context [2;5] haf_protocol
               [RVar 1;RVar 0] [0;0;5;7])) =
   1::hfw_descriptor (SOME (RPOResult (SOME (3,9)) 21,[(3,9,21)]))` by EVAL_TAC >>
  drule hfw_uniform_future >> rpt strip_tac >> Cases_on `MEM (3,9,21) gift` >>
  fs[rpo_at_def,LET_THM]
QED

(* Removing the equal-arm fee makes its absence visible on the same two
   reads. Both fillings remain in scope; the empty gift already separates. *)
Theorem haf_unpaid_branch:
  hfw_wire (hfw_packet [(11,4,5)] (haf_archive 0 2
    (hfw_negative [0;2] [0;0] [] (RPONeeds [(6,1,2);(3,9,21)])
                                  (RPONeeds [(3,9,21)])))) = [1]
Proof EVAL_TAC
QED

(* With a different captured bias, x=y=1 follows the supposedly impossible
   branch. Once both result facts are admitted the worker returns distinct
   ground values for that filling and x=y=0. *)
Theorem haf_satisfiable_equality:
  let cut = (3,9,21)::(3,9,22)::haf_cut in
  hfw_wire (hfw_packet cut (haf_archive 1 1 [0;0;5;7])) = [0] /\
  hfw_wire (hfw_packet cut (haf_archive 0 1
    (hfw_negative [1;1] [0;0] [] (RPOOpen (RPOResult (SOME (3,9)) 22))
                                 (RPOOpen (RPOResult (SOME (3,9)) 21))))) = [1]
Proof EVAL_TAC
QED

(* Every contribution is a multiple of two, but neither four nor six fits
   into two. Domination and the gcd test both leave this branch undecided. *)
Definition haf_coin_sum_def:
  haf_coin_sum x y =
    let xx = RAdd x x; yy = RAdd y y
    in RAdd (RAdd xx xx) (RAdd yy (RAdd yy yy))
End
Definition haf_coin_protocol_def:
  haf_coin_protocol =
    RPRead RNat (RPRead RNat (RPIf (haf_coin_sum (RVar 1) (RVar 0)) (RLit 2)
      (RPReturn RNat (RLit 7)) (RPReturn RNat (RLit 0))))
End
Theorem haf_coin_natural_gap:
  (!x y:num. 4*x + 6*y <> 2) /\
  ~hag_impossible (haf_coin_sum (RVar 1) (RVar 0)) (RLit 2)
Proof conj_tac >- (rpt gen_tac >> Cases_on `x` >> Cases_on `y` >> simp[arithmeticTheory.MULT_CLAUSES]) >> EVAL_TAC
QED
Triviality haf_coin_guard_false:
  !x y:num. x+x+(x+x) + (y+y + (y+y + (y+y))) <> 2
Proof rpt gen_tac >> Cases_on `x` >> Cases_on `y` >> simp[arithmeticTheory.ADD_CLAUSES]
QED
Theorem haf_coin_enter:
  !facts. hfc_enter 2 [] [] haf_coin_protocol [RVar 0;RVar 1] facts
Proof gen_tac >> EVAL_TAC
QED
Theorem haf_coin_screen:
  !w facts. hfc_screen [] [] haf_coin_protocol [RVar 0;RVar 1] w facts = RPOOpen (RPOResult NONE 0)
Proof rpt gen_tac >> EVAL_TAC >> simp[haf_coin_guard_false] >> EVAL_TAC
QED
Theorem haf_coin_no_certificate:
  !cert. ~hfu_check 2 [] [] haf_coin_protocol [RVar 0;RVar 1] [] cert
Proof
  gen_tac >> EVAL_TAC >> simp[haf_coin_guard_false] >>
  Cases_on `MEM 3 (DROP 2 cert)` >> simp[] >> EVAL_TAC
QED

Theorem haf_coin_wire_refuses:
  !proof. hfw_wire (hfw_packet [] (hfw_archive 1 2 [] [] haf_coin_protocol
                                     [RVar 0;RVar 1] proof)) = [0]
Proof simp[hfw_packet_decodes,hfw_serve_def,haf_coin_no_certificate]
QED
