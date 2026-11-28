Theory holeFutureUniformExample
Ancestors
  holeFutureUniform holeResidual holeDonation holeProtocol replyProtocol replyProtocolObservation
  residentCalculus requestTransport list

(* The same open coordinate is tested twice. On the negative path, child 7
   is forced. Its unreachable sibling would have returned ground value 22.
   The true arm also inspects a separate literal, already paid at the base.
   In either feasible arm the unresolved ground statement guards value 21. *)
Definition hfe_protocol_def:
  hfe_protocol =
    let A = RGround (RLit 3) (RLit 9);
        v = RKnown 3 9 21;
        ordinary = RPReturn A v;
        alternate = RPReturn A (RKnown 3 9 22)
    in RPRead RNat (RPIf (RVar 0) (RLit 13)
           (RPReturn A (RLet (RKnown 6 1 2) v))
           (RPIf (RVar 0) (RLit 13) alternate ordinary))
End

Theorem hfe_typed_pending:
  hfu_check 1 [] [] hfe_protocol [RVar 0] [(6,1,2)] [0;7] /\
  ~hfu_check 1 [] [] hfe_protocol [RVar 0] [] [0;7] /\
  ~hfu_check 1 [] [] hfe_protocol [RVar 0] [(6,1,2)] [0;6] /\
  hd_residue [(6,1,2)]
    (hp_pack (hp_run (rq_env [0]) (hp_compile [] [] hfe_protocol [RVar 0]))) =
    SOME (RPOResult (SOME (3,9)) 21,[(3,9,21)])
Proof EVAL_TAC
QED

(* A reached guard itself is a portable equality proof. The result literally
   reads x in its true arm, although no finite domain for x is supplied. *)
Theorem hfe_guard_pin:
  hfu_check 1 [] [] (RPRead RNat (RPIf (RVar 0) (RLit 13)
    (RPReturn RNat (RVar 0)) (RPReturn RNat (RLit 13))))
    [RVar 0] [] [0]
Proof EVAL_TAC
QED

(* Filling, sharing or computing a slot after checking the certificate
   restricts the original completion space. The old positive certificate
   still governs the freshly residualized source at every receiving cut. *)
Theorem hfu_refined_projection:
  hfu_check arity G env p slots base cert ==>
  rpo_at (gift ++ base)
    (hp_pack (hp_run e (hr_fill s (hp_compile G env p slots)))) =
  rpo_at gift (hd_residue base
    (hp_pack (hp_run (rq_env (TAKE arity cert)) (hp_compile G env p slots))))
Proof simp[hr_fill_exact] >> metis_tac[hfu_check_gifts]
QED

Theorem hfe_future_screen:
  rpo_at (gift ++ [(6,1,2)]) (hp_pack (hp_run e (hp_compile [] [] hfe_protocol [RVar 0]))) =
  if MEM (3,9,21) gift then RPOOpen (RPOResult (SOME (3,9)) 21)
  else RPONeeds [(3,9,21)]
Proof
  mp_tac (MATCH_MP hfu_check_gifts (CONJUNCT1 hfe_typed_pending)) >>
  simp[hfe_typed_pending,rpo_at_def,LET_THM] >> rw[] >> gvs[]
QED
