Theory replyExperimentSymbolicExample
Ancestors replyExperimentWord replyExperimentSourceSearch replyAdaptiveCuts replyAdaptive
          replyProtocolObservation replyProtocolCut replyProtocol residentCalculus list pair

(* Two free reads determine an address. Sending the third value requires an
   attestation at (5,x+y); until then the result branch cannot be observed. *)
Definition rxe_request_def:
  rxe_request p =
    RPRead RNat (RPRead RNat (RPRead
      (RGround (RLit 5) (RAdd (RVar 1) (RVar 0))) p))
End

Definition rxe_guard_def:
  rxe_guard a = RPIf (RVar 1) a (RPReturn RNat (RLit 7)) (RPReturn RNat (RLit 0))
End

Definition rxe_left_def:
  rxe_left = rxe_request
    (rxe_guard (RAdd (RLit 17) (RAdd (RVar 2) (RVar 2))))
End

Definition rxe_right_def:
  rxe_right = rxe_request (RPReturn RNat (RLit 0))
End

Definition rxe_rearranged_def:
  rxe_rearranged = rxe_request
    (rxe_guard (RAdd (RVar 2) (RAdd (RLit 17) (RVar 2))))
End

Theorem rxe_active_sources:
  rp_check_code [] rxe_left /\ rp_check_code [] rxe_right /\
  rp_check_code [] rxe_rearranged /\
  rpa_pin [] [] rxe_left [] ([],[(6,0,0)]) = RPOOpen (RPOField NONE) /\
  rpa_pin [] [] rxe_right [] ([],[(7,0,0)]) = RPOOpen (RPOField NONE)
Proof EVAL_TAC
QED


Theorem rxe_screens:
  !x y z fs.
    rpa_pin [] [] rxe_left [] ([x;y;z],fs) =
      (if MEM (5,x+y,z) fs then
         RPOOpen (RPOResult NONE (if y=17+(x+x) then 7 else 0))
       else RPONeeds [(5,x+y,z)]) /\
    rpa_pin [] [] rxe_right [] ([x;y;z],fs) =
      (if MEM (5,x+y,z) fs then RPOOpen (RPOResult NONE 0)
       else RPONeeds [(5,x+y,z)])
Proof
  rpt gen_tac >> CONV_TAC (DEPTH_CONV BETA_CONV) >> EVAL_TAC >>
  rw[] >> gvs[rpo_at_def] >> rw[] >> gvs[]
QED

val rx_norm =
  REPEATC (CHANGED_CONV (EVAL THENC
    SIMP_CONV (srw_ss() ++ boolSimps.LIFT_COND_ss ++ boolSimps.COND_elim_ss) []))

Theorem rxe_cross_field_family:
  !x y z. rew_bad (rpo_describe [] [] rxe_left) [] [(6,0,0)]
                  (rpo_describe [] [] rxe_right) [] [(7,0,0)] [x;y;z] <=>
           y=17+(x+x)
Proof rpt gen_tac >> CONV_TAC rx_norm >> decide_tac
QED

Theorem rxe_canonical_funding:
  !x y z. rew_tape (rpo_describe [] [] rxe_left) [] [(6,0,0)]
                   (rpo_describe [] [] rxe_right) [] [(7,0,0)] [x;y;z] =
    (if y=17+(x+x) then SOME [RPASend x; RPASend y;
         RPADonate [(5,x+y,z)]; RPASend z] else NONE)
Proof rpt gen_tac >> CONV_TAC rx_norm >> rw[] >> gvs[]
QED

(* Every value on this finite dial preserves the comparison, even with an
   arbitrary shared donation between any two sends. *)
Theorem rxe_small_menu:
  res_source_shortest [0;1;2] [] [] rxe_left [] [] [(6,0,0)]
                              [] [] rxe_right [] [] [(7,0,0)] = NONE
Proof EVAL_TAC
QED

(* Classify all natural send words on the two independent initial cuts.
   The witness includes the donation needed to execute the grounded read. *)
val _ = case replyExperimentSymbolicLib.COMPARE
    ``rac_same (rpa_pin [] [] rxe_left []) ([],[(6,0,0)])
                (rpa_pin [] [] rxe_right []) ([],[(7,0,0)])`` of
    replyExperimentSymbolicLib.Different {tape_proof,left,right,distinction,proof,...} =>
      (ignore (save_thm ("rxe_counterexample",proof));
       ignore (save_thm ("rxe_tape",tape_proof));
       ignore (save_thm ("rxe_left_trace",left));
       ignore (save_thm ("rxe_right_trace",right));
       ignore (save_thm ("rxe_distinction",distinction)))
  | _ => raise Fail "expected a funded separating reply word";

Theorem rxe_equivalent:
  rac_same (rpa_pin [] [] rxe_left []) ([],[(6,0,0)])
           (rpa_pin [] [] rxe_rearranged []) ([],[(7,0,0)])
Proof replyExperimentSymbolicLib.COMPARE_TAC
QED

(* One custodian already holds a real reply at the computed address. The
   source is identical, so a separation can be observed at admission. *)
Theorem rxe_unequal_admission:
  ~rac_same (rpa_pin [] [] rxe_right []) ([],[(5,17,23)])
            (rpa_pin [] [] rxe_right []) ([],[])
Proof replyExperimentSymbolicLib.COMPARE_TAC
QED
